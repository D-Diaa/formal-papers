/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.SphericalFlagVariety.PopovPencil
public import TauCeti.Algebra.Lie.Orthogonal.TypeD.Basic
public import TauCeti.Algebra.Lie.Orthogonal.TypeD.Root.Generators
import PaperLib.AlgebraicGeometry.SphericalFlagVariety.PopovSkew
import TauCeti.Algebra.Lie.Orthogonal.TypeD.DiagonalCartan
import TauCeti.Algebra.Lie.Orthogonal.TypeD.Serre.Presentation
import TauCeti.LinearAlgebra.Matrix.Cartan.Classical
import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.D.SpinWeight

/-!
# Type $D_l$ Lie Realization, Opposition Involution, and 3-Grading Riccati Reduction

This module builds on `PopovPencil` to establish the general 3-grading Riccati reduction (valid
even when $i^* \ne i$), the split even orthogonal matrix realization $\mathfrak{so}_{2l}(K)$ and
Serre isomorphism for $D_l$, and the exact opposition involution $-w_0$ on Bourbaki nodes of $D_l$.

## Main declarations

- General 3-grading Riccati reduction: `exists_threeGrading_riccati_surjective_avoiding`.
- Type-$D_l$ matrix carrier and Serre isomorphism: `TypeDMat`, `mkTypeDMatrix` (with `@[simp]`
  block-entry lemmas `mkTypeDMatrix_inl_inl`, `mkTypeDMatrix_inl_inr`, `mkTypeDMatrix_inr_inl`,
  `mkTypeDMatrix_inr_inr`), `mkTypeDMatrix_mem`, `mkTypeD`, `mkTypeD_val`,
  `mkTypeDMatrix_one_mem_and_ne_zero_rat`, `one_notMem_typeDMat_four_rat`,
  `typeDLieEquiv` (`typeDLieEquiv_e`, `typeDLieEquiv_f`).
- Type-$D_l$ opposition involution: `typeD_opposition_even` ($-w_0 = 1$ for even $l \ge 4$),
  `typeD_opposition_odd` ($-w_0 = \mathrm{graphPermD}_l$ for odd $l \ge 5$),
  `typeD_hself_of_lt`, `typeD_hself_of_even`, `typeD_hopp_last_of_odd`.
-/

public section

namespace TauCeti.PopovProof

universe u

open TauCeti TauCeti.DynkinType
open PaperLib.AlgebraicGeometry.SphericalFlagVariety.ChevalleyParabolic
open scoped TensorProduct _root_.Matrix

/-! ### General 3-Grading Riccati Reduction -/

section ThreeGradingRiccati

variable {t : DynkinType} {ht : t.Valid}
variable (K : Type u) [Field K] [IsAlgClosed K] [CharZero K]

/-- **Negative 3-Grading Riccati Reduction** (valid even when $i^* \ne i$): generic
$(r + 2)$-transitivity produces tuples avoiding any nonzero polynomial hypersurface at which the
3-grading Riccati differential on
$\mathfrak{q}_i = \mathfrak{p}_i \cap \mathrm{Ad}(w_0)(\mathfrak{p}_i)$ is surjective onto
$(\mathfrak{u}_i^-)^r$. -/
theorem exists_threeGrading_riccati_surjective_avoiding
    (D : DynkinType.ChevalleyDatum t ht) {i : Fin t.rank}
    (h3 : ∀ γ : Fin t.numRoots, |rootCoord t ht γ i| ≤ 1)
    {m r : ℕ} (ord : Fin m ≃ {γ : Fin t.numRoots // γ ∉ parabolicRoots t ht ({i}ᶜ)})
    (hgen : IsGenericallyTransitiveOnFlag D K ({i}ᶜ) (r + 2))
    (W : MvPolynomial (Fin r × Fin m) K) (hW : W ≠ 0) :
    ∃ coords : Fin r → Fin m → K,
      MvPolynomial.eval (fun p : Fin r × Fin m ↦ coords p.1 p.2) W ≠ 0 ∧
      Function.Surjective
        (fun h : parabolicIntersectOpp D K ({i}ᶜ) ↦ fun k : Fin r ↦
          (⟨⁅(gradeProj t ht i 0 K h.1).1, (negUnipotentVec K ord (coords k)).1⁆ +
            (2⁻¹ : K) • ⁅⁅(gradeProj t ht i 1 K h.1).1, (negUnipotentVec K ord (coords k)).1⁆,
              (negUnipotentVec K ord (coords k)).1⁆, by
              have hX : (negUnipotentVec K ord (coords k)).1 ∈ gradeSubmodule t ht i (-1) K := by
                rw [negUnipotentVec_val]
                refine Submodule.sum_mem _ fun s _ ↦ Submodule.smul_mem _ _ ?_
                have hlt : rootCoord t ht (ord s).1 i < 0 := by
                  by_contra hge; push Not at hge
                  apply (ord s).2; rw [mem_parabolicRoots]; intro j hj
                  have hji : j = i := by simpa using hj
                  rwa [hji]
                have hle := h3 (ord s).1; rw [abs_le] at hle
                exact one_tmul_chevalleySystem_mem_gradeSubmodule K (by omega)
              have hm1 := lie_gradeSubmodule_mem K i (gradeProj t ht i 0 K h.1).2 hX
              rw [zero_add] at hm1
              have hm2 := lie_gradeSubmodule_mem K i (gradeProj t ht i 1 K h.1).2 hX
              rw [show (1 : ℤ) + (-1) = 0 by omega] at hm2
              have hm3 := lie_gradeSubmodule_mem K i hm2 hX
              rw [zero_add] at hm3
              exact Submodule.add_mem _ (gradeSubmodule_le_negUnipotent K (by omega) hm1)
                (Submodule.smul_mem _ _ (gradeSubmodule_le_negUnipotent K (by omega) hm3))⟩ :
            negUnipotentSubmodule t ht ({i}ᶜ) K)) := by
  obtain ⟨coords, hW_ev, hsurj⟩ := exists_unipotent_surjective_avoiding D K ord hgen W hW
  refine ⟨coords, hW_ev, fun Y ↦ ?_⟩
  obtain ⟨h, hh⟩ := hsurj Y
  refine ⟨h, funext fun k ↦ Subtype.ext ?_⟩
  have hh_par : h.1 ∈ parabolicLieSubalgebra t ht ({i}ᶜ) K :=
    ((mem_parabolicIntersectOpp_iff D K ({i}ᶜ) h.1).mp h.2).1
  have hh_eq := eq_gradeProj_zero_add_one_of_threeGrading K h3 hh_par
  have hk := congrArg Subtype.val (congrFun hh k)
  dsimp only at hk
  rw [← hk]
  conv_rhs => rw [hh_eq]
  exact (projNegUnipotent_adjointLieEquiv_inv_threeGrading K D h3 ord (coords k)
    (gradeProj t ht i 0 K h.1).2 (gradeProj t ht i 1 K h.1).2).symm

end ThreeGradingRiccati

/-! ### Type-$D_l$ Matrix Carrier and Serre Isomorphism -/

/-- The split even orthogonal Lie algebra $\mathfrak{so}_{2l}(K)$. -/
abbrev TypeDMat (l : ℕ) (K : Type u) [Field K] :=
  LieAlgebra.Orthogonal.typeD (Fin l) K

section TypeDCarrier

variable (K : Type u) [Field K]

/-- Construct the `(Fin l ⊕ Fin l) × (Fin l ⊕ Fin l)` block matrix `[[A, B], [C, -Aᵀ]]`.
It lies in `TypeDMat l K` whenever `B` and `C` are skew-symmetric (see `mkTypeDMatrix_mem`). -/
def mkTypeDMatrix {l : ℕ} (A B C : Matrix (Fin l) (Fin l) K) :
    Matrix (Fin l ⊕ Fin l) (Fin l ⊕ Fin l) K :=
  Matrix.fromBlocks A B C (-Aᵀ)

/-- The top-left `(.inl a, .inl b)` entry of `mkTypeDMatrix K A B C` is `A a b`. -/
@[simp]
theorem mkTypeDMatrix_inl_inl {l : ℕ} (A B C : Matrix (Fin l) (Fin l) K) (a b : Fin l) :
    mkTypeDMatrix K A B C (.inl a) (.inl b) = A a b := by rfl

/-- The top-right `(.inl a, .inr b)` entry of `mkTypeDMatrix K A B C` is `B a b`. -/
@[simp]
theorem mkTypeDMatrix_inl_inr {l : ℕ} (A B C : Matrix (Fin l) (Fin l) K) (a b : Fin l) :
    mkTypeDMatrix K A B C (.inl a) (.inr b) = B a b := by rfl

/-- The bottom-left `(.inr a, .inl b)` entry of `mkTypeDMatrix K A B C` is `C a b`. -/
@[simp]
theorem mkTypeDMatrix_inr_inl {l : ℕ} (A B C : Matrix (Fin l) (Fin l) K) (a b : Fin l) :
    mkTypeDMatrix K A B C (.inr a) (.inl b) = C a b := by rfl

/-- The bottom-right `(.inr a, .inr b)` entry of `mkTypeDMatrix K A B C` is `-A b a`. -/
@[simp]
theorem mkTypeDMatrix_inr_inr {l : ℕ} (A B C : Matrix (Fin l) (Fin l) K) (a b : Fin l) :
    mkTypeDMatrix K A B C (.inr a) (.inr b) = -A b a := by rfl

/-- Membership of `mkTypeDMatrix` in `TypeDMat l K` when `B` and `C` are skew-symmetric. -/
theorem mkTypeDMatrix_mem {l : ℕ} (A B C : Matrix (Fin l) (Fin l) K)
    (hB : ∀ a b, B a b = -B b a) (hC : ∀ a b, C a b = -C b a) :
    mkTypeDMatrix K A B C ∈ TypeDMat l K := by
  rw [TypeDMat, mkTypeDMatrix, Matrix.fromBlocks_mem_typeD_iff]
  refine ⟨?_, ?_, rfl⟩
  · ext a b; exact hB b a
  · ext a b; exact hC b a

/-- Construct an element of `TypeDMat l K` from its three independent blocks `(A, B, C)`. -/
def mkTypeD {l : ℕ} (A B C : Matrix (Fin l) (Fin l) K)
    (hB : ∀ a b, B a b = -B b a) (hC : ∀ a b, C a b = -C b a) : TypeDMat l K :=
  ⟨mkTypeDMatrix K A B C, mkTypeDMatrix_mem K A B C hB hC⟩

/-- The underlying matrix of `mkTypeD K A B C hB hC` is `mkTypeDMatrix K A B C`. -/
@[simp]
theorem mkTypeD_val {l : ℕ} (A B C : Matrix (Fin l) (Fin l) K)
    (hB : ∀ a b, B a b = -B b a) (hC : ∀ a b, C a b = -C b a) :
    (mkTypeD K A B C hB hC).1 = mkTypeDMatrix K A B C := by rfl

private abbrev StrictPairD (l : ℕ) := {p : Fin l × Fin l // p.1 < p.2}

private def typeDCoordEquiv [CharZero K] (l : ℕ) :
    TypeDMat l K ≃ₗ[K]
      Matrix (Fin l) (Fin l) K × (StrictPairD l → K) × (StrictPairD l → K) where
  toFun X :=
    (Matrix.of fun a b ↦ X.1 (.inl a) (.inl b),
     fun p ↦ X.1 (.inl p.1.1) (.inr p.1.2),
     fun p ↦ X.1 (.inr p.1.1) (.inl p.1.2))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun t := mkTypeD K t.1 (skewOfStrict K t.2.1) (skewOfStrict K t.2.2)
    (skewOfStrict_skew K _) (skewOfStrict_skew K _)
  left_inv X := by
    apply Subtype.ext
    ext (a | a) (b | b)
    · rfl
    · simp only [mkTypeD_val, mkTypeDMatrix_inl_inr]
      exact congrFun (congrFun (skewOfStrict_of_skew K
        (fun i j ↦ X.1 (.inl i) (.inr j)) (LieAlgebra.Orthogonal.typeD.apply_inl_inr X)) a) b
    · simp only [mkTypeD_val, mkTypeDMatrix_inr_inl]
      exact congrFun (congrFun (skewOfStrict_of_skew K
        (fun i j ↦ X.1 (.inr i) (.inl j)) (LieAlgebra.Orthogonal.typeD.apply_inr_inl X)) a) b
    · simp only [mkTypeD_val, mkTypeDMatrix_inr_inr, Matrix.of_apply]
      exact (LieAlgebra.Orthogonal.typeD.apply_inr_inr X a b).symm
  right_inv t := by
    rcases t with ⟨A, B, C⟩
    refine Prod.ext rfl (Prod.ext ?_ ?_)
    · funext ⟨⟨a, b⟩, hab⟩
      simp [mkTypeD, mkTypeDMatrix, skewOfStrict_apply_lt K _ hab]
    · funext ⟨⟨a, b⟩, hab⟩
      simp [mkTypeD, mkTypeDMatrix, skewOfStrict_apply_lt K _ hab]

private lemma finrank_typeD_eq [CharZero K] (l : ℕ) (hl : 4 ≤ l) :
    Module.finrank K (TypeDMat l K) =
      (DynkinType.D l).rank + (DynkinType.D l).numRoots := by
  rw [(typeDCoordEquiv K l).finrank_eq, Module.finrank_prod, Module.finrank_prod,
    Module.finrank_matrix, Module.finrank_self, Module.finrank_pi,
    Fintype.card_fin, DynkinType.rank_D, DynkinType.numRoots_D]
  have hsp := two_mul_card_strictPair l
  have hl1 : l - 1 + 1 = l := by omega
  nlinarith

private lemma isSerreSystem_typeD (l : ℕ) (hl : 4 ≤ l) :
    IsSerreSystem K (DynkinType.D l).cartanMatrixᵀ
      (TypeDStd.cartanGenerator (K := K) l hl)
      (fun j ↦ TypeDStd.rootGenerator (K := K) l hl (.inl j))
      (fun j ↦ TypeDStd.rootGenerator (K := K) l hl (.inr j)) := by
  have hcm : (DynkinType.D l).cartanMatrixᵀ = CartanMatrix.D l := by
    rw [DynkinType.cartanMatrix_D]
    exact (CartanMatrix.D_isSymm l).eq
  rw [hcm]
  exact TypeDStd.isSerreSystem_rootGenerator l hl

private lemma typeDRootGenerator_zero_ne_zero (l : ℕ) (ht : (DynkinType.D l).Valid) :
    TypeDStd.rootGenerator (K := K) l (DynkinType.valid_D.mp ht)
      (.inl ⟨0, (DynkinType.D l).rank_pos ht⟩) ≠ 0 := by
  have hl : 4 ≤ l := DynkinType.valid_D.mp ht
  intro h
  have hval := congrArg
    (fun M : TypeDMat l K ↦ M.1 (.inl ⟨0, by omega⟩) (.inl ⟨1, by omega⟩)) h
  have h0lt : (0 : ℕ) + 1 < l := by omega
  have hnext : TypeDStd.chainNext l ⟨0, by omega⟩ h0lt = ⟨1, by omega⟩ :=
    Fin.ext (by rw [TypeDStd.chainNext_val])
  rw [TypeDStd.val_rootGenerator_inl, TypeDStd.raisingMatrix_of_chain l hl h0lt] at hval
  simp only [Matrix.fromBlocks_apply₁₁, hnext, Matrix.single_apply, true_and, ↓reduceIte,
    ZeroMemClass.coe_zero, Matrix.zero_apply] at hval
  exact one_ne_zero hval

/-- Canonical Lie-algebra isomorphism $K \otimes_{\mathbb{Q}} \mathfrak{g}(D_l) \cong
\mathfrak{so}_{2l}(K)$ sending the Chevalley generators to `TypeDStd.rootGenerator`. -/
noncomputable def typeDLieEquiv [IsAlgClosed K] [CharZero K]
    (l : ℕ) (ht : (DynkinType.D l).Valid) :
    (K ⊗[ℚ] (DynkinType.D l).lieAlgebra ht) ≃ₗ⁅K⁆ TypeDMat l K :=
  lieEquivBaseChangeOfIsSerreSystem K (isSerreSystem_typeD K l (DynkinType.valid_D.mp ht))
    (typeDRootGenerator_zero_ne_zero K l ht) (finrank_typeD_eq K l (DynkinType.valid_D.mp ht))

/-- `typeDLieEquiv` maps the `j`-th Chevalley raising generator `(1 : K) ⊗ₜ[ℚ] e_j` to
`TypeDStd.rootGenerator l hl (.inl j)`. -/
@[simp]
theorem typeDLieEquiv_e [IsAlgClosed K] [CharZero K]
    (l : ℕ) (ht : (DynkinType.D l).Valid) (j : Fin (DynkinType.D l).rank) :
    typeDLieEquiv K l ht ((1 : K) ⊗ₜ[ℚ] ((DynkinType.D l).lieBasis ht).e j) =
      TypeDStd.rootGenerator (K := K) l (DynkinType.valid_D.mp ht) (.inl j) :=
  lieEquivBaseChangeOfIsSerreSystem_e K (isSerreSystem_typeD K l (DynkinType.valid_D.mp ht))
    (typeDRootGenerator_zero_ne_zero K l ht) (finrank_typeD_eq K l (DynkinType.valid_D.mp ht)) j

/-- `typeDLieEquiv` maps the `j`-th Chevalley lowering generator `(1 : K) ⊗ₜ[ℚ] f_j` to
`TypeDStd.rootGenerator l hl (.inr j)`. -/
@[simp]
theorem typeDLieEquiv_f [IsAlgClosed K] [CharZero K]
    (l : ℕ) (ht : (DynkinType.D l).Valid) (j : Fin (DynkinType.D l).rank) :
    typeDLieEquiv K l ht ((1 : K) ⊗ₜ[ℚ] ((DynkinType.D l).lieBasis ht).f j) =
      TypeDStd.rootGenerator (K := K) l (DynkinType.valid_D.mp ht) (.inr j) :=
  lieEquivBaseChangeOfIsSerreSystem_f K (isSerreSystem_typeD K l (DynkinType.valid_D.mp ht))
    (typeDRootGenerator_zero_ne_zero K l ht) (finrank_typeD_eq K l (DynkinType.valid_D.mp ht)) j

end TypeDCarrier

/-- Positive non-vacuity witness on `ℚ`: at rank `l = 4`, the block matrix
`mkTypeDMatrix ℚ 1 0 0` (`[[1, 0], [0, -1]]`) is a nonzero element of `TypeDMat 4 ℚ`, realized by
`mkTypeD ℚ 1 0 0`. -/
theorem mkTypeDMatrix_one_mem_and_ne_zero_rat :
    mkTypeDMatrix ℚ (1 : Matrix (Fin 4) (Fin 4) ℚ) 0 0 ∈ TypeDMat 4 ℚ ∧
      mkTypeDMatrix ℚ (1 : Matrix (Fin 4) (Fin 4) ℚ) 0 0 ≠ 0 := by
  refine ⟨mkTypeDMatrix_mem ℚ 1 0 0 (fun _ _ ↦ by simp) (fun _ _ ↦ by simp), fun h ↦ ?_⟩
  have h00 := congrArg (fun M : Matrix (Fin 4 ⊕ Fin 4) (Fin 4 ⊕ Fin 4) ℚ ↦
    M (.inl 0) (.inl 0)) h
  simp at h00

/-- Negative non-vacuity witness on `ℚ`: at rank `l = 4`, the identity matrix
`1 : Matrix (Fin 4 ⊕ Fin 4) (Fin 4 ⊕ Fin 4) ℚ` does not lie in `TypeDMat 4 ℚ`. -/
theorem one_notMem_typeDMat_four_rat :
    (1 : Matrix (Fin 4 ⊕ Fin 4) (Fin 4 ⊕ Fin 4) ℚ) ∉ TypeDMat 4 ℚ := by
  intro h
  have hdiag := LieAlgebra.Orthogonal.typeD.apply_inr_inr
    (⟨1, h⟩ : TypeDMat 4 ℚ) (0 : Fin 4) (0 : Fin 4)
  norm_num [Matrix.one_apply] at hdiag

/-! ### Type-$D_l$ Diagram Symmetries and Opposition Involution -/

section TypeDOpposition

private lemma cartanMatrix_D_eq_neg_one_iff {l : ℕ} (hl : 4 ≤ l) (a b : Fin l) :
    CartanMatrix.D l a b = -1 ↔
      (a.1 + 1 = b.1 ∧ b.1 + 2 < l) ∨ (b.1 + 1 = a.1 ∧ a.1 + 2 < l) ∨
      (a.1 + 3 = l ∧ (b.1 + 2 = l ∨ b.1 + 1 = l)) ∨
      (b.1 + 3 = l ∧ (a.1 + 2 = l ∨ a.1 + 1 = l)) := by
  have ha := a.2; have hb := b.2
  rw [CartanMatrix.D, Matrix.of_apply]
  split_ifs with h1 h2 h3 h4 h5 h6
  · subst h1
    constructor
    · intro h'; exact absurd h' (by decide)
    · rintro (h | h | h | h) <;> omega
  · omega
  · exact ⟨fun _ ↦ Or.inl h3, fun _ ↦ rfl⟩
  · exact ⟨fun _ ↦ Or.inr (Or.inl h4), fun _ ↦ rfl⟩
  · exact ⟨fun _ ↦ Or.inr (Or.inr (Or.inl h5)), fun _ ↦ rfl⟩
  · exact ⟨fun _ ↦ Or.inr (Or.inr (Or.inr h6)), fun _ ↦ rfl⟩
  · constructor
    · intro h'; exact absurd h' (by decide)
    · rintro (h | h | h | h)
      · exact absurd h h3
      · exact absurd h h4
      · exact absurd h h5
      · exact absurd h h6

private lemma cartanMatrix_D_deg {l : ℕ} (hl : 4 ≤ l) (a : Fin l) :
    (Finset.univ.filter fun b : Fin l ↦ CartanMatrix.D l a b = -1).card =
      if a.1 + 3 = l then 3
      else if a.1 = 0 ∨ a.1 + 2 = l ∨ a.1 + 1 = l then 1
      else 2 := by
  have ha := a.2
  by_cases hc : a.1 + 3 = l
  · have hset : (Finset.univ.filter fun b : Fin l ↦ CartanMatrix.D l a b = -1) =
        {⟨l - 4, by omega⟩, ⟨l - 2, by omega⟩, ⟨l - 1, by omega⟩} := by
      ext b
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, cartanMatrix_D_eq_neg_one_iff hl, Fin.ext_iff]
      have hb := b.2; omega
    rw [hset]; simp only [hc, ↓reduceIte]
    have h12 : (⟨l - 4, by omega⟩ : Fin l) ≠ ⟨l - 2, by omega⟩ := by
      intro h; have := congrArg Fin.val h; dsimp at this; omega
    have h13 : (⟨l - 4, by omega⟩ : Fin l) ≠ ⟨l - 1, by omega⟩ := by
      intro h; have := congrArg Fin.val h; dsimp at this; omega
    have h23 : (⟨l - 2, by omega⟩ : Fin l) ≠ ⟨l - 1, by omega⟩ := by
      intro h; have := congrArg Fin.val h; dsimp at this; omega
    simp [h12, h13, h23]
  · simp only [hc, ↓reduceIte]
    by_cases h0 : a.1 = 0
    · have hset : (Finset.univ.filter fun b : Fin l ↦ CartanMatrix.D l a b = -1) =
          {⟨1, by omega⟩} := by
        ext b
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
          cartanMatrix_D_eq_neg_one_iff hl, Fin.ext_iff]
        have hb := b.2; omega
      rw [hset]; simp only [h0, true_or, ↓reduceIte, Finset.card_singleton]
    · by_cases hf1 : a.1 + 2 = l
      · have hset : (Finset.univ.filter fun b : Fin l ↦ CartanMatrix.D l a b = -1) =
            {⟨l - 3, by omega⟩} := by
          ext b
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
            cartanMatrix_D_eq_neg_one_iff hl, Fin.ext_iff]
          have hb := b.2; omega
        rw [hset]; simp only [hf1, true_or, or_true, ↓reduceIte, Finset.card_singleton]
      · by_cases hf2 : a.1 + 1 = l
        · have hset : (Finset.univ.filter fun b : Fin l ↦ CartanMatrix.D l a b = -1) =
              {⟨l - 3, by omega⟩} := by
            ext b
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
              cartanMatrix_D_eq_neg_one_iff hl, Fin.ext_iff]
            have hb := b.2; omega
          rw [hset]; simp only [hf2, or_true, ↓reduceIte, Finset.card_singleton]
        · have hnot : ¬ (a.1 = 0 ∨ a.1 + 2 = l ∨ a.1 + 1 = l) := by omega
          have hset : (Finset.univ.filter fun b : Fin l ↦ CartanMatrix.D l a b = -1) =
              {⟨a.1 - 1, by omega⟩, ⟨a.1 + 1, by omega⟩} := by
            ext b
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
              Finset.mem_singleton, cartanMatrix_D_eq_neg_one_iff hl, Fin.ext_iff]
            have hb := b.2; omega
          rw [hset]; simp only [hnot, ↓reduceIte]
          have hne : (⟨a.1 - 1, by omega⟩ : Fin l) ≠ ⟨a.1 + 1, by omega⟩ := by
            intro h; have := congrArg Fin.val h; dsimp at this; omega
          simp [hne]

private lemma diagramSymmetry_D_deg_eq {l : ℕ} (σ : Equiv.Perm (Fin l))
    (hent : ∀ x y : Fin l, CartanMatrix.D l (σ x) (σ y) = CartanMatrix.D l x y) (a : Fin l) :
    (Finset.univ.filter fun b : Fin l ↦ CartanMatrix.D l (σ a) b = -1).card =
      (Finset.univ.filter fun b : Fin l ↦ CartanMatrix.D l a b = -1).card := by
  refine Finset.card_bij (fun b _ ↦ σ.symm b) ?_ ?_ ?_
  · intro b hb
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
    have h1 : CartanMatrix.D l a (σ.symm b) = CartanMatrix.D l (σ a) b := by
      rw [← hent a (σ.symm b), Equiv.apply_symm_apply]
    rwa [h1]
  · intro b₁ _ b₂ _ h; exact σ.symm.injective h
  · intro b hb
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
    refine ⟨σ b, ?_, σ.symm_apply_apply b⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hent a b]
    exact hb

private lemma diagramSymmetry_D_fix_lt {l : ℕ} (hl : 5 ≤ l) (σ : Equiv.Perm (Fin l))
    (hent : ∀ x y : Fin l, CartanMatrix.D l (σ x) (σ y) = CartanMatrix.D l x y)
    (k : Fin l) (hk : k.1 < l - 2) :
    σ k = k := by
  have hl4 : 4 ≤ l := by omega
  have hdeg := fun a ↦ diagramSymmetry_D_deg_eq σ hent a
  let c : Fin l := ⟨l - 3, by omega⟩
  have hfix_c : σ c = c := by
    have h := hdeg c
    rw [cartanMatrix_D_deg hl4 (σ c), cartanMatrix_D_deg hl4 c] at h
    have hc3 : c.1 + 3 = l := by dsimp [c]; omega
    simp only [hc3, ↓reduceIte] at h
    split_ifs at h with h1 h2
    · exact Fin.ext (by dsimp [c] at h1 ⊢; omega)
    · omega
    · omega
  let c1 : Fin l := ⟨l - 4, by omega⟩
  have hfix_c1 : σ c1 = c1 := by
    have hadj : CartanMatrix.D l (σ c1) c = -1 := by
      rw [← hfix_c, hent c1 c, cartanMatrix_D_eq_neg_one_iff hl4]
      dsimp [c1, c]; omega
    rw [cartanMatrix_D_eq_neg_one_iff hl4] at hadj
    have hd := hdeg c1
    rw [cartanMatrix_D_deg hl4 (σ c1), cartanMatrix_D_deg hl4 c1] at hd
    have hc1_not : ¬ c1.1 + 3 = l ∧ ¬ (c1.1 = 0 ∨ c1.1 + 2 = l ∨ c1.1 + 1 = l) := by
      dsimp [c1]; omega
    simp only [hc1_not.1, hc1_not.2, ↓reduceIte] at hd
    have hσc1_deg2 : ¬ ((σ c1).1 + 3 = l) ∧
        ¬ ((σ c1).1 = 0 ∨ (σ c1).1 + 2 = l ∨ (σ c1).1 + 1 = l) := by
      split_ifs at hd with h1 h2 <;> omega
    exact Fin.ext (by
      have hsc := (σ c1).2
      dsimp [c1, c] at hadj hσc1_deg2 ⊢
      omega)
  have hdown : ∀ d : ℕ, d ≤ l - 3 → σ ⟨l - 3 - d, by omega⟩ = ⟨l - 3 - d, by omega⟩ := by
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro hd
      rcases d with _ | _ | d'
      · exact hfix_c
      · have h1 : (⟨l - 3 - 1, by omega⟩ : Fin l) = c1 := Fin.ext (by dsimp [c1]; omega)
        rwa [h1]
      · let x : Fin l := ⟨l - 3 - (d' + 2), by omega⟩
        let x1 : Fin l := ⟨l - 3 - (d' + 1), by omega⟩
        let x2 : Fin l := ⟨l - 3 - d', by omega⟩
        have hx1 : σ x1 = x1 := ih (d' + 1) (by omega) (by omega)
        have hx2 : σ x2 = x2 := ih d' (by omega) (by omega)
        have hadj : CartanMatrix.D l (σ x) x1 = -1 := by
          rw [← hx1, hent x x1, cartanMatrix_D_eq_neg_one_iff hl4]
          dsimp [x, x1]; omega
        rw [cartanMatrix_D_eq_neg_one_iff hl4] at hadj
        have hcases : (σ x).1 = x.1 ∨ (σ x).1 = x2.1 := by dsimp [x, x1, x2] at hadj ⊢; omega
        rcases hcases with h1 | h2
        · exact Fin.ext h1
        · exfalso
          have heq : σ x = x2 := Fin.ext h2
          have := congrArg Fin.val (σ.injective (heq.trans hx2.symm))
          dsimp [x, x2] at this; omega
  have hk' := hdown (l - 3 - k.1) (by omega)
  have hkeq : (⟨l - 3 - (l - 3 - k.1), by omega⟩ : Fin l) = k := Fin.ext (by dsimp; omega)
  rwa [hkeq] at hk'

private lemma typeD_rationalRootSystem_root_eq {l : ℕ} (ht : (DynkinType.D l).Valid)
    (α : Fin (DynkinType.D l).numRoots) (k : Fin (DynkinType.D l).rank) :
    ((DynkinType.D l).rationalRootSystem ht).root α k =
      ((typeDSimplyConnectedRootDatum l (DynkinType.valid_D.mp ht)).root
        (Fin.cast (DynkinType.numRoots_D l) α) (Fin.cast (DynkinType.rank_D l) k) : ℚ) := by
  rw [DynkinType.root_rationalRootSystem, DynkinType.simplyConnectedRootDatum_D]; rfl

private lemma typeD_rationalRootSystem_coroot_eq {l : ℕ} (ht : (DynkinType.D l).Valid)
    (α : Fin (DynkinType.D l).numRoots) (k : Fin (DynkinType.D l).rank) :
    ((DynkinType.D l).rationalRootSystem ht).coroot α k =
      ((typeDSimplyConnectedRootDatum l (DynkinType.valid_D.mp ht)).coroot
        (Fin.cast (DynkinType.numRoots_D l) α) (Fin.cast (DynkinType.rank_D l) k) : ℚ) := by
  rw [DynkinType.coroot_rationalRootSystem, DynkinType.simplyConnectedRootDatum_D]; rfl

private lemma longestElement_smul_typeDSpinWeight {l : ℕ} (ht : (DynkinType.D l).Valid)
    (s : Finset (Fin l)) :
    ∃ s' : Finset (Fin l), (Even s'.card ↔ Even s.card) ∧
      TauCeti.longestElement ((DynkinType.D l).rationalRootSystem ht)
          ((DynkinType.D l).rationalBase ht) •
        (fun k : Fin (DynkinType.D l).rank ↦
          (typeDSpinWeight s (Fin.cast (DynkinType.rank_D l) k) : ℚ)) =
        fun k : Fin (DynkinType.D l).rank ↦
          (typeDSpinWeight s' (Fin.cast (DynkinType.rank_D l) k) : ℚ) := by
  have hl : 4 ≤ l := DynkinType.valid_D.mp ht
  let P := (DynkinType.D l).rationalRootSystem ht
  let b := (DynkinType.D l).rationalBase ht
  obtain ⟨L, hL⟩ := TauCeti.exists_wordProd_eq P b (TauCeti.longestElement P b)
  rw [← hL]
  suffices ∀ (L : List b.support) (s : Finset (Fin l)),
      ∃ s' : Finset (Fin l), (Even s'.card ↔ Even s.card) ∧
        TauCeti.wordProd P b L •
          (fun k : Fin (DynkinType.D l).rank ↦
            (typeDSpinWeight s (Fin.cast (DynkinType.rank_D l) k) : ℚ)) =
          fun k : Fin (DynkinType.D l).rank ↦
            (typeDSpinWeight s' (Fin.cast (DynkinType.rank_D l) k) : ℚ) from this L s
  intro L
  induction L with
  | nil =>
    intro s
    exact ⟨s, Iff.rfl, by rw [TauCeti.wordProd_nil b, one_smul]⟩
  | cons a rest ih =>
    intro s
    obtain ⟨s1, hs1_par, hs1_eq⟩ := ih s
    let iR : Fin (DynkinType.D l).rank := ((DynkinType.D l).simpleSupportEquiv ht).symm a
    let i : Fin l := Fin.cast (DynkinType.rank_D l) iR
    have ha_eq : (a : Fin (DynkinType.D l).numRoots) = (DynkinType.D l).simpleIndex ht iR := by
      rw [← DynkinType.coe_simpleSupportEquiv]
      exact (congrArg Subtype.val (Equiv.apply_symm_apply _ a)).symm
    have hrefl : RootPairing.weylGroup.ofIdx P (a : Fin (DynkinType.D l).numRoots) •
        (fun k : Fin (DynkinType.D l).rank ↦
          (typeDSpinWeight s1 (Fin.cast (DynkinType.rank_D l) k) : ℚ)) =
        fun k : Fin (DynkinType.D l).rank ↦
          (typeDSpinWeight (typeDSpinReflection i s1) (Fin.cast (DynkinType.rank_D l) k) : ℚ) := by
      have h1 : RootPairing.weylGroup.ofIdx P (a : Fin (DynkinType.D l).numRoots) •
          (fun k : Fin (DynkinType.D l).rank ↦
            (typeDSpinWeight s1 (Fin.cast (DynkinType.rank_D l) k) : ℚ)) =
          P.reflection (a : Fin (DynkinType.D l).numRoots)
            (fun k : Fin (DynkinType.D l).rank ↦
              (typeDSpinWeight s1 (Fin.cast (DynkinType.rank_D l) k) : ℚ)) := rfl
      rw [h1, ha_eq]
      funext k
      have hD_refl := congrFun (typeDSimplyConnectedRootDatum_reflection_typeDSpinWeight hl i s1)
        (Fin.cast (DynkinType.rank_D l) k)
      have hcast := congrArg (Int.cast (R := ℚ)) hD_refl
      rw [← hcast]
      have hidx : Fin.cast (DynkinType.numRoots_D l) ((DynkinType.D l).simpleIndex ht iR) =
          typeDSimpleIndex l hl i :=
        Fin.ext (by rw [Fin.val_cast, typeDSimpleIndex_val, DynkinType.simpleIndex_val]; rfl)
      rw [RootPairing.reflection_apply, RootPairing.reflection_apply]
      change (typeDSpinWeight s1 (Fin.cast (DynkinType.rank_D l) k) : ℚ) -
          P.toLinearMap
            (fun r ↦ (typeDSpinWeight s1 (Fin.cast (DynkinType.rank_D l) r) : ℚ))
            (P.coroot ((DynkinType.D l).simpleIndex ht iR)) *
          P.root ((DynkinType.D l).simpleIndex ht iR) k =
        ((typeDSpinWeight s1 (Fin.cast (DynkinType.rank_D l) k) -
          (typeDSimplyConnectedRootDatum l hl).toLinearMap (typeDSpinWeight s1)
            ((typeDSimplyConnectedRootDatum l hl).coroot (typeDSimpleIndex l hl i)) *
          (typeDSimplyConnectedRootDatum l hl).root (typeDSimpleIndex l hl i)
            (Fin.cast (DynkinType.rank_D l) k) : ℤ) : ℚ)
      simp only [P, DynkinType.toLinearMap_rationalRootSystem, typeD_rationalRootSystem_root_eq,
        typeD_rationalRootSystem_coroot_eq, hidx, toLinearMap_typeDSimplyConnectedRootDatum,
        dotProduct, Int.cast_sub, Int.cast_mul, Int.cast_sum]
      congr 2
    refine ⟨typeDSpinReflection i s1,
      (even_card_typeDSpinReflection_iff (by omega) i s1).trans hs1_par, ?_⟩
    rw [TauCeti.wordProd_cons, mul_smul, hs1_eq, hrefl]

private lemma longestElement_smul_single_eq {l : ℕ} (ht : (DynkinType.D l).Valid)
    (m : Fin (DynkinType.D l).rank) :
    TauCeti.longestElement ((DynkinType.D l).rationalRootSystem ht)
        ((DynkinType.D l).rationalBase ht) •
      (Pi.single m (1 : ℚ) : Fin (DynkinType.D l).rank → ℚ) =
      -(Pi.single (oppositionDynkinPerm (.D l) ht m) (1 : ℚ) : Fin (DynkinType.D l).rank → ℚ) := by
  have hl : 4 ≤ l := DynkinType.valid_D.mp ht
  let P := (DynkinType.D l).rationalRootSystem ht
  let b := (DynkinType.D l).rationalBase ht
  let σ := oppositionDynkinPerm (.D l) ht
  funext k
  have hcor : ∀ (j : Fin (DynkinType.D l).rank) (v : Fin (DynkinType.D l).rank → ℚ),
      P.coroot' ((DynkinType.D l).simpleIndex ht j) v = v j := by
    intro j v
    have hidx : Fin.cast (DynkinType.numRoots_D l) ((DynkinType.D l).simpleIndex ht j) =
        typeDSimpleIndex l hl (Fin.cast (DynkinType.rank_D l) j) :=
      Fin.ext (by rw [Fin.val_cast, typeDSimpleIndex_val, DynkinType.simpleIndex_val]; rfl)
    change P.toLinearMap v (P.coroot ((DynkinType.D l).simpleIndex ht j)) = v j
    rw [DynkinType.toLinearMap_rationalRootSystem]
    have hc : P.coroot ((DynkinType.D l).simpleIndex ht j) = Pi.single j (1 : ℚ) := by
      funext r
      rw [typeD_rationalRootSystem_coroot_eq, hidx,
        coroot_typeDSimpleIndex hl (Fin.cast (DynkinType.rank_D l) j)]
      by_cases hr : r = j
      · subst hr; simp only [Pi.single_eq_same, Int.cast_one]
      · have hr' : Fin.cast (DynkinType.rank_D l) r ≠ Fin.cast (DynkinType.rank_D l) j :=
          fun h ↦ hr (Fin.ext (congrArg Fin.val h))
        simp only [Pi.single_apply, hr, hr', ↓reduceIte, Int.cast_zero]
    rw [hc, dotProduct_single, mul_one]
  rw [← hcor k (TauCeti.longestElement P b • (Pi.single m (1 : ℚ) : Fin (DynkinType.D l).rank → ℚ)),
    TauCeti.coroot'_smul_longestElement]
  let idx := (DynkinType.D l).simpleIndex ht (σ k)
  have hw_idx : P.weylGroupToPerm (TauCeti.longestElement P b)
      ((DynkinType.D l).simpleIndex ht k) = P.reflectionPerm idx idx := by
    have hroot : P.root (P.weylGroupToPerm (TauCeti.longestElement P b)
        ((DynkinType.D l).simpleIndex ht k)) = P.root (P.reflectionPerm idx idx) := by
      rw [RootPairing.root_reflectionPerm, RootPairing.reflection_apply_self]
      have hlr : P.weylGroupToPerm (TauCeti.longestElement P b)
          ((DynkinType.D l).simpleIndex ht k) =
          longestRootPerm (.D l) ht ((DynkinType.D l).simpleIndex ht k) :=
        (longestRootPerm_apply (.D l) ht _).symm
      rw [hlr, root_eq_sum_rootCoord (.D l) ht, Finset.sum_eq_single (σ k)]
      · rw [rootCoord_longestRootPerm_eq_neg_opposition, oppositionDynkinPerm_involutive,
          rootCoord_simpleIndex]
        simp only [↓reduceIte, Int.cast_neg, Int.cast_one, neg_smul, one_smul, P, idx]
      · intro j _ hj
        rw [rootCoord_longestRootPerm_eq_neg_opposition, rootCoord_simpleIndex]
        have hne : k ≠ oppositionDynkinPerm (.D l) ht j :=
          fun h ↦ hj (by rw [h, oppositionDynkinPerm_involutive])
        simp only [hne, ↓reduceIte, Int.cast_zero, neg_zero, zero_smul]
      · intro h; exact absurd (Finset.mem_univ _) h
    exact P.root.injective hroot
  rw [hw_idx]
  have hneg : P.coroot' (P.reflectionPerm idx idx)
      (Pi.single m (1 : ℚ) : Fin (DynkinType.D l).rank → ℚ) =
      -P.coroot' idx (Pi.single m (1 : ℚ) : Fin (DynkinType.D l).rank → ℚ) := by
    change P.toLinearMap _ (P.coroot (P.reflectionPerm idx idx)) = -P.toLinearMap _ (P.coroot idx)
    rw [RootPairing.coroot_reflectionPerm, RootPairing.coreflection_apply_self, map_neg]
  rw [hneg, hcor (σ k)]
  simp only [Pi.neg_apply, Pi.single_apply]
  have hiff : σ k = m ↔ k = σ m :=
    ⟨fun h ↦ by rw [← h, oppositionDynkinPerm_involutive],
     fun h ↦ by rw [h, oppositionDynkinPerm_involutive]⟩
  change -(if σ k = m then (1 : ℚ) else 0) = -(if k = σ m then 1 else 0)
  simp only [hiff]

private lemma typeDSpinWeight_eq_neg_single_cases {l : ℕ} (hl : 4 ≤ l)
    (s : Finset (Fin l)) (j : Fin l)
    (h : typeDSpinWeight s = -Pi.single j 1) :
    (j = ⟨l - 1, by omega⟩ ∧ s = ∅) ∨
      (j = ⟨l - 2, by omega⟩ ∧ s = {⟨l - 1, by omega⟩}) := by
  let p : Fin l := ⟨l - 2, by omega⟩
  let q : Fin l := ⟨l - 1, by omega⟩
  change (j = q ∧ s = ∅) ∨ (j = p ∧ s = {q})
  by_cases hjq : j = q
  · refine Or.inl ⟨hjq, typeDSpinWeight_injective ?_⟩
    rw [h, hjq]
    funext k
    rw [typeDSpinWeight_apply, Pi.neg_apply, Pi.single_apply]
    by_cases hk : k.1 + 1 < l
    · have hkq : k ≠ q := fun hq ↦ by have := congrArg Fin.val hq; dsimp [q] at this; omega
      simp only [hk, ↓reduceDIte, Finset.notMem_empty, ↓reduceIte, sub_self, hkq, neg_zero]
    · have hkq : k = q := Fin.ext (by dsimp [q]; have := k.2; omega)
      subst hkq
      have hqnot : ¬ q.1 + 1 < l := by dsimp [q]; omega
      simp only [hqnot, ↓reduceDIte, Finset.notMem_empty, ↓reduceIte]
      ring
  · by_cases hjp : j = p
    · refine Or.inr ⟨hjp, typeDSpinWeight_injective ?_⟩
      rw [h, hjp]
      funext k
      rw [typeDSpinWeight_apply, Pi.neg_apply, Pi.single_apply]
      by_cases hk : k.1 + 1 < l
      · simp only [hk, ↓reduceDIte, Finset.mem_singleton]
        by_cases hkp : k = p
        · subst hkp
          have hpq : p ≠ q := fun h1 ↦ by
            have := congrArg Fin.val h1; dsimp [p, q] at this; omega
          have hnext : (⟨p.1 + 1, hk⟩ : Fin l) = q := Fin.ext (by dsimp [p, q]; omega)
          simp only [↓reduceIte, hpq, hnext]
          ring
        · have hne1 : k ≠ q := fun h1 ↦ by
            have := congrArg Fin.val h1; dsimp [q] at this; omega
          have hne2 : (⟨k.1 + 1, hk⟩ : Fin l) ≠ q := fun h1 ↦ hkp (Fin.ext (by
            have := congrArg Fin.val h1; dsimp [p, q] at this ⊢; omega))
          simp only [hkp, ↓reduceIte, hne1, hne2, neg_zero, sub_self]
      · have hkq : k = q := Fin.ext (by dsimp [q]; have := k.2; omega)
        subst hkq
        have hqnot : ¬ q.1 + 1 < l := by dsimp [q]; omega
        have hqp : q ≠ p := fun h1 ↦ by
          have := congrArg Fin.val h1; dsimp [p, q] at this; omega
        have hprev : (⟨q.1 - 1, by have := q.2; omega⟩ : Fin l) ≠ q := fun h1 ↦ by
          have := congrArg Fin.val h1; dsimp [q] at this; omega
        simp only [hqnot, ↓reduceDIte, Finset.mem_singleton, hqp, ↓reduceIte, hprev, neg_zero]
        ring
    · exfalso
      have hp_eq := congrFun h p
      have hq_eq := congrFun h q
      rw [typeDSpinWeight_apply, Pi.neg_apply, Pi.single_apply] at hp_eq hq_eq
      simp only [Ne.symm hjp, Ne.symm hjq, ↓reduceIte, neg_zero] at hp_eq hq_eq
      have hplt : p.1 + 1 < l := by dsimp [p]; omega
      have hqnot : ¬ q.1 + 1 < l := by dsimp [q]; omega
      simp only [hplt, ↓reduceDIte] at hp_eq
      simp only [hqnot, ↓reduceDIte] at hq_eq
      have hnext : (⟨p.1 + 1, hplt⟩ : Fin l) = q := Fin.ext (by dsimp [p, q]; omega)
      have hprev : (⟨q.1 - 1, by have := q.2; omega⟩ : Fin l) = p :=
        Fin.ext (by dsimp [p, q]; omega)
      rw [hnext] at hp_eq
      rw [hprev] at hq_eq
      by_cases hp_mem : p ∈ s <;> by_cases hq_mem : q ∈ s <;> simp [hp_mem, hq_mem] at hp_eq hq_eq

private lemma opposition_D_entry {l : ℕ} (ht : (DynkinType.D l).Valid) :
    let σ : Equiv.Perm (Fin l) := oppositionDynkinPerm (.D l) ht
    ∀ x y : Fin l, CartanMatrix.D l (σ x) (σ y) = CartanMatrix.D l x y := by
  intro σ x y
  have h := (DynkinType.mem_diagramSymmetry_iff.mp
    (oppositionDynkinPerm_mem_diagramSymmetry (.D l) ht)) x y
  rwa [DynkinType.cartanMatrix_D] at h

private lemma typeDSpinWeight_cast_single {l : ℕ} (s : Finset (Fin l)) (r : Fin l)
    (hr : typeDSpinWeight s = Pi.single r 1) :
    (fun k : Fin (DynkinType.D l).rank ↦
        (typeDSpinWeight s (Fin.cast (DynkinType.rank_D l) k) : ℚ)) =
      Pi.single (Fin.cast (DynkinType.rank_D l).symm r) (1 : ℚ) := by
  funext k
  rw [hr, Pi.single_apply, Pi.single_apply]
  by_cases hk : Fin.cast (DynkinType.rank_D l) k = r
  · have hk' : k = Fin.cast (DynkinType.rank_D l).symm r := Fin.ext (congrArg Fin.val hk)
    rw [hk, hk']
    simp only [↓reduceIte, Int.cast_one]
  · have hk' : k ≠ Fin.cast (DynkinType.rank_D l).symm r :=
      fun h ↦ hk (Fin.ext (congrArg Fin.val h))
    simp only [hk, hk', ↓reduceIte, Int.cast_zero]

private lemma typeDSpinWeight_eq_neg_single_of_cast {l : ℕ} (ht : (DynkinType.D l).Valid)
    (s' : Finset (Fin l)) (r : Fin l)
    (heq : -(Pi.single (oppositionDynkinPerm (.D l) ht
          (Fin.cast (DynkinType.rank_D l).symm r)) (1 : ℚ) : Fin (DynkinType.D l).rank → ℚ) =
      fun k : Fin (DynkinType.D l).rank ↦
        (typeDSpinWeight s' (Fin.cast (DynkinType.rank_D l) k) : ℚ)) :
    let σ : Equiv.Perm (Fin l) := oppositionDynkinPerm (.D l) ht
    typeDSpinWeight s' = -Pi.single (σ r) 1 := by
  intro σ
  funext k
  have hk := congrFun heq (Fin.cast (DynkinType.rank_D l).symm k)
  have hkk : Fin.cast (DynkinType.rank_D l) (Fin.cast (DynkinType.rank_D l).symm k) = k :=
    Fin.ext rfl
  rw [hkk] at hk
  apply Int.cast_injective (α := ℚ)
  rw [← hk]
  simp only [Pi.neg_apply, Pi.single_apply, Int.cast_neg]
  by_cases hkr : k = σ r
  · have hkr' : Fin.cast (DynkinType.rank_D l).symm k =
        oppositionDynkinPerm (.D l) ht (Fin.cast (DynkinType.rank_D l).symm r) :=
      Fin.ext (congrArg Fin.val hkr)
    rw [hkr', hkr]
    simp only [↓reduceIte, Int.cast_one]
  · have hkr' : Fin.cast (DynkinType.rank_D l).symm k ≠
        oppositionDynkinPerm (.D l) ht (Fin.cast (DynkinType.rank_D l).symm r) :=
      fun h ↦ hkr (Fin.ext (congrArg Fin.val h))
    simp only [hkr, hkr', ↓reduceIte, Int.cast_zero]

/-- For even $l \ge 4$, the opposition involution of $D_l$ is the identity ($-w_0 = 1$). -/
theorem typeD_opposition_even {l : ℕ} (ht : (DynkinType.D l).Valid) (heven : Even l) :
    oppositionDynkinPerm (.D l) ht = 1 := by
  have hl : 4 ≤ l := DynkinType.valid_D.mp ht
  let σ : Equiv.Perm (Fin l) := oppositionDynkinPerm (.D l) ht
  have hent := opposition_D_entry ht
  let p : Fin l := ⟨l - 2, by omega⟩
  let q : Fin l := ⟨l - 1, by omega⟩
  have hfix_q : σ q = q := by
    obtain ⟨s', hs'_par, hs'_eq⟩ := longestElement_smul_typeDSpinWeight ht Finset.univ
    have hmul := longestElement_smul_single_eq ht (Fin.cast (DynkinType.rank_D l).symm q)
    rw [typeDSpinWeight_cast_single Finset.univ q (typeDSpinWeight_univ_eq_single (by omega)),
      hmul] at hs'_eq
    have hwt := typeDSpinWeight_eq_neg_single_of_cast ht s' q hs'_eq
    rcases typeDSpinWeight_eq_neg_single_cases hl s' (σ q) hwt with ⟨hq', _⟩ | ⟨_, hs1⟩
    · exact hq'
    · exfalso
      rw [hs1, Finset.card_singleton, Finset.card_univ, Fintype.card_fin] at hs'_par
      have : Even (1 : ℕ) := hs'_par.mpr heven
      exact (by decide : ¬ Even (1 : ℕ)) this
  have hfix_p : σ p = p := by
    obtain ⟨s', hs'_par, hs'_eq⟩ :=
      longestElement_smul_typeDSpinWeight ht (Finset.univ.erase q)
    have hmul := longestElement_smul_single_eq ht (Fin.cast (DynkinType.rank_D l).symm p)
    rw [typeDSpinWeight_cast_single (Finset.univ.erase q) p
      (typeDSpinWeight_univ_erase_last_eq_single (by omega)), hmul] at hs'_eq
    have hwt := typeDSpinWeight_eq_neg_single_of_cast ht s' p hs'_eq
    rcases typeDSpinWeight_eq_neg_single_cases hl s' (σ p) hwt with ⟨_, hs0⟩ | ⟨hp', _⟩
    · exfalso
      rw [hs0, Finset.card_empty, Finset.card_erase_of_mem (Finset.mem_univ q),
        Finset.card_univ, Fintype.card_fin] at hs'_par
      have hev1 : Even (l - 1) := hs'_par.mp ⟨0, rfl⟩
      rcases heven with ⟨r, rfl⟩; rcases hev1 with ⟨t, ht'⟩; omega
    · exact hp'
  change σ = 1
  by_cases hl4 : l = 4
  · subst hl4
    have hdeg1 := diagramSymmetry_D_deg_eq σ hent ⟨1, by omega⟩
    rw [cartanMatrix_D_deg (le_refl 4) (σ ⟨1, by omega⟩),
      cartanMatrix_D_deg (le_refl 4) ⟨1, by omega⟩] at hdeg1
    have hfix1 : σ ⟨1, by omega⟩ = ⟨1, by omega⟩ := by
      simp only [show (1 : ℕ) + 3 = 4 by omega, ↓reduceIte] at hdeg1
      split_ifs at hdeg1 with h1 h2
      · exact Fin.ext (by dsimp at h1 ⊢; omega)
      · omega
      · omega
    ext x
    have hlt : x.1 < 4 := x.2
    have hx : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by omega
    rcases hx with rfl | rfl | rfl | rfl
    · have hne1 : σ 0 ≠ 1 := fun h ↦ by
        have := congrArg Fin.val (σ.injective (h.trans hfix1.symm)); dsimp at this; omega
      have hne2 : σ 0 ≠ 2 := fun h ↦ by
        have := congrArg Fin.val (σ.injective (h.trans hfix_p.symm)); dsimp [p] at this; omega
      have hne3 : σ 0 ≠ 3 := fun h ↦ by
        have := congrArg Fin.val (σ.injective (h.trans hfix_q.symm)); dsimp [q] at this; omega
      have hval := (σ 0).2
      have : (σ 0).1 ≠ 1 ∧ (σ 0).1 ≠ 2 ∧ (σ 0).1 ≠ 3 :=
        ⟨fun h ↦ hne1 (Fin.ext h), fun h ↦ hne2 (Fin.ext h), fun h ↦ hne3 (Fin.ext h)⟩
      change (σ 0).1 = 0; omega
    · exact congrArg Fin.val hfix1
    · exact congrArg Fin.val hfix_p
    · exact congrArg Fin.val hfix_q
  · ext x
    by_cases hlt : x.1 < l - 2
    · exact congrArg Fin.val (diagramSymmetry_D_fix_lt (by omega) σ hent x hlt)
    · by_cases hxp : x = p
      · subst hxp; exact congrArg Fin.val hfix_p
      · have hxq : x = q := Fin.ext (by
          have := x.2; have hne : x.1 ≠ l - 2 := fun h ↦ hxp (Fin.ext h)
          dsimp [q]; omega)
        subst hxq; exact congrArg Fin.val hfix_q

/-- For odd $l \ge 5$, the opposition involution of $D_l$ is `graphPermD l`, swapping the two
spinor fork nodes. -/
theorem typeD_opposition_odd {l : ℕ} (ht : (DynkinType.D l).Valid) (hodd : Odd l) :
    oppositionDynkinPerm (.D l) ht =
      graphPermD l (by have := DynkinType.valid_D.mp ht; omega) := by
  have hl : 4 ≤ l := DynkinType.valid_D.mp ht
  have hl5 : 5 ≤ l := by rcases hodd with ⟨r, rfl⟩; omega
  let σ : Equiv.Perm (Fin l) := oppositionDynkinPerm (.D l) ht
  have hent := opposition_D_entry ht
  let p : Fin l := ⟨l - 2, by omega⟩
  let q : Fin l := ⟨l - 1, by omega⟩
  have hσq : σ q = p := by
    obtain ⟨s', hs'_par, hs'_eq⟩ := longestElement_smul_typeDSpinWeight ht Finset.univ
    have hmul := longestElement_smul_single_eq ht (Fin.cast (DynkinType.rank_D l).symm q)
    rw [typeDSpinWeight_cast_single Finset.univ q (typeDSpinWeight_univ_eq_single (by omega)),
      hmul] at hs'_eq
    have hwt := typeDSpinWeight_eq_neg_single_of_cast ht s' q hs'_eq
    rcases typeDSpinWeight_eq_neg_single_cases hl s' (σ q) hwt with ⟨_, hs0⟩ | ⟨hp', _⟩
    · exfalso
      rw [hs0, Finset.card_empty, Finset.card_univ, Fintype.card_fin] at hs'_par
      have hevl : Even l := hs'_par.mp ⟨0, rfl⟩
      rcases hodd with ⟨r, rfl⟩; rcases hevl with ⟨t, ht'⟩; omega
    · exact hp'
  have hσp : σ p = q := by
    have hinv : σ (σ q) = q := oppositionDynkinPerm_involutive (.D l) ht q
    rwa [hσq] at hinv
  change σ = graphPermD l (by omega)
  ext x
  by_cases hlt : x.1 < l - 2
  · rw [diagramSymmetry_D_fix_lt hl5 σ hent x hlt,
      graphPermD_apply_of_ne_of_ne l (by omega) x (by omega) (by omega)]
  · by_cases hxp : x = p
    · subst hxp; rw [hσp, graphPermD_apply_left]
    · have hxq : x = q := Fin.ext (by
        have := x.2; have hne : x.1 ≠ l - 2 := fun h ↦ hxp (Fin.ext h)
        dsimp [q]; omega)
      subst hxq; rw [hσq, graphPermD_apply_right]

/-- Every chain node $i < l - 2$ of $D_l$ is self-opposite ($i^* = i$). -/
theorem typeD_hself_of_lt {l : ℕ} (ht : (DynkinType.D l).Valid)
    (i : Fin (DynkinType.D l).rank) (hi : i.1 < l - 2) (γ : Fin (DynkinType.D l).numRoots) :
    rootCoord (.D l) ht (longestRootPerm (.D l) ht γ) i = -rootCoord (.D l) ht γ i := by
  have hl : 4 ≤ l := DynkinType.valid_D.mp ht
  have hfix : oppositionDynkinPerm (.D l) ht i = i := by
    rcases Nat.even_or_odd l with heven | hodd
    · rw [typeD_opposition_even ht heven]; rfl
    · rw [typeD_opposition_odd ht hodd]
      exact graphPermD_apply_of_ne_of_ne l (by omega) (Fin.cast (DynkinType.rank_D l) i)
        (by rw [Fin.val_cast]; omega) (by rw [Fin.val_cast]; omega)
  rw [rootCoord_longestRootPerm_eq_neg_opposition, hfix]

/-- For even $l \ge 4$, every node of $D_l$ is self-opposite ($i^* = i$). -/
theorem typeD_hself_of_even {l : ℕ} (ht : (DynkinType.D l).Valid) (heven : Even l)
    (i : Fin (DynkinType.D l).rank) (γ : Fin (DynkinType.D l).numRoots) :
    rootCoord (.D l) ht (longestRootPerm (.D l) ht γ) i = -rootCoord (.D l) ht γ i := by
  rw [rootCoord_longestRootPerm_eq_neg_opposition, typeD_opposition_even ht heven]; rfl

/-- For odd $l \ge 5$, the terminal spinor node $l - 1$ is opposite to $l - 2$. -/
theorem typeD_hopp_last_of_odd {l : ℕ} (ht : (DynkinType.D l).Valid) (hodd : Odd l)
    (γ : Fin (DynkinType.D l).numRoots) :
    rootCoord (.D l) ht (longestRootPerm (.D l) ht γ)
        ⟨l - 1, by have := DynkinType.valid_D.mp ht; simp; omega⟩ =
      -rootCoord (.D l) ht γ ⟨l - 2, by have := DynkinType.valid_D.mp ht; simp; omega⟩ := by
  have hl : 4 ≤ l := DynkinType.valid_D.mp ht
  have hswap : oppositionDynkinPerm (.D l) ht
      ⟨l - 1, by simp; omega⟩ = ⟨l - 2, by simp; omega⟩ := by
    rw [typeD_opposition_odd ht hodd]
    exact graphPermD_apply_right l (by omega)
  rw [rootCoord_longestRootPerm_eq_neg_opposition, hswap]

end TypeDOpposition

end TauCeti.PopovProof
