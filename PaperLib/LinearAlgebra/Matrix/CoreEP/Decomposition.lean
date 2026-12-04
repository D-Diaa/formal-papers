module

public import PaperLib.LinearAlgebra.Matrix.CoreEP.HartwigSpindelbock
public import Mathlib.Analysis.Matrix.Normed

import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Wang's Core-EP Block Decomposition and Gao--Chen Identities

This module develops Wang's unitary block Core-EP decomposition and Gao--Chen's algebraic
equations for the Core-EP inverse `PaperLib.Matrix.coreEPInverse` and the canonical ring-theoretic
core inverse `StarRing.coreInverse` of a square matrix `A : Matrix n n 𝕜` over an `RCLike` scalar
field `𝕜`:

1. **Core-EP inverse equations and zero-spectral projector (`PaperLib.Matrix.IsCoreEPInverseOf`,
   `PaperLib.Matrix.isCoreInverseOf_iff_isHermitian`, `PaperLib.Matrix.coreEPProj`)**:
   characterization of `coreEPInverse A` by the three equations `X * A ^ (k + 1) = A ^ k`,
   `A * X ^ 2 = X`, and `(A * X).IsHermitian` (`PaperLib.Matrix.isCoreEPInverseOf_coreEPInverse`,
   `PaperLib.Matrix.isCoreEPInverseOf_iff_eq_coreEPInverse`), the Hermitian three-equation bridge
   for `StarRing.IsCoreInverseOf`, orthogonal projector properties of `A * coreEPInverse A` and
   `coreEPProj A = 1 - A * coreEPInverse A`, and reduction to `StarRing.IsCoreInverseOf` /
   `StarRing.coreInverse` when `drazinIndex A ≤ 1`.
2. **Wang's Core-EP decomposition (`PaperLib.Matrix.exists_unitary_coreEP_block`,
   `PaperLib.Matrix.exists_coreEPDecomposition`, `PaperLib.Matrix.unique_coreEPDecomposition`)**:
   unitary block upper-triangular form `U * fromBlocks T S 0 N * Uᴴ` with `T` invertible and
   `N ^ k = 0`, giving `coreEPInverse A = U * fromBlocks T⁻¹ 0 0 0 * Uᴴ` and
   `coreEPProj A = U * fromBlocks 0 0 0 1 * Uᴴ`, and the unique additive decomposition
   `A = A₁ + A₂` with `drazinIndex A₁ ≤ 1`, `A₂ ^ k = 0`, and `A₁ᴴ * A₂ = A₂ * A₁ = 0`.
3. **Gao--Chen power and bidual identities**:
   `A * coreEPInverse A = A ^ m * coreEPInverse A ^ m` (`1 ≤ m`),
   `coreEPInverse (coreEPInverse A) = A ^ 2 * coreEPInverse A`,
   `StarRing.coreInverse (coreEPInverse A) = A ^ 2 * coreEPInverse A`, and
   `coreEPInverse (coreEPInverse (coreEPInverse A)) = coreEPInverse A`.
4. **Concrete index-`2` witnesses**: the `2 × 2` nilpotent Jordan block and a `3 × 3`
   non-normal index-`2` matrix over `ℂ`.

## Main declarations

* `PaperLib.Matrix.IsCoreEPInverseOf`, `PaperLib.Matrix.isCoreEPInverseOf_iff`,
  `PaperLib.Matrix.isCoreInverseOf_iff_isHermitian`, `PaperLib.Matrix.coreEPProj`,
  `PaperLib.Matrix.coreEPProj_def`.
* `PaperLib.Matrix.isCoreEPInverseOf_coreEPInverse`,
  `PaperLib.Matrix.isCoreEPInverseOf_iff_eq_coreEPInverse`,
  `PaperLib.Matrix.IsCoreEPInverseOf.unique`.
* `PaperLib.Matrix.exists_unitary_coreEP_block`, `PaperLib.Matrix.exists_coreEPDecomposition`,
  `PaperLib.Matrix.unique_coreEPDecomposition`.
* `PaperLib.Matrix.isHermitian_mul_coreEPInverse`,
  `PaperLib.Matrix.isIdempotentElem_mul_coreEPInverse`,
  `PaperLib.Matrix.isHermitian_coreEPProj`, `PaperLib.Matrix.isIdempotentElem_coreEPProj`,
  `PaperLib.Matrix.l2_opNorm_coreEPProj_le_one`, `PaperLib.Matrix.mul_coreEPInverse_eq_pow_mul_pow`,
  `PaperLib.Matrix.coreEPInverse_coreEPInverse`,
  `PaperLib.Matrix.coreEPInverse_coreEPInverse_coreEPInverse`,
  `PaperLib.Matrix.drazinIndex_coreEPInverse_le_one`,
  `PaperLib.Matrix.coreInverse_coreEPInverse`,
  `PaperLib.Matrix.isCoreInverseOf_iff_isCoreEPInverseOf_of_drazinIndex_le_one`,
  `PaperLib.Matrix.coreEPInverse_eq_coreInverse_of_drazinIndex_le_one`,
  `PaperLib.Matrix.isCoreInverseOf_coreInverse_of_isGroupInvertible`,
  `PaperLib.Matrix.isCoreInvertible_iff_isGroupInvertible`,
  `PaperLib.Matrix.eq_coreInverse_iff_of_isGroupInvertible`.
* `PaperLib.Matrix.coreEPInverse_fin_two_nilpotent`,
  `PaperLib.Matrix.coreEPProj_fin_two_nilpotent`.

## References

* A. Ben-Israel and T. N. E. Greville, *Generalized Inverses: Theory and Applications*, 2nd ed.,
  Springer, 2003, doi:10.1007/b97366.
* S. L. Campbell and C. D. Meyer, *Generalized Inverses of Linear Transformations*, SIAM, 2009,
  doi:10.1137/1.9780898719048.
* O. M. Baksalary and G. Trenkler, *Core inverse of matrices*, Linear Multilinear Algebra (2009),
  doi:10.1080/03081080902778222.
* K. Manjunatha Prasad and K. S. Mohana, *Core–EP inverse*, Linear Multilinear Algebra (2013),
  doi:10.1080/03081087.2013.791690.
* H. Wang, *Core-EP decomposition and its applications*, Linear Algebra Appl. (2016),
  doi:10.1016/j.laa.2016.08.008.
* D. E. Ferreyra, F. E. Levis, and N. Thome, *Revisiting the core EP inverse and its extension to
  rectangular matrices*, Quaest. Math. (2017), doi:10.2989/16073606.2017.1377779.
-/

public section

open scoped Matrix Matrix.Norms.L2Operator InnerProductSpace ComplexOrder

namespace PaperLib.Matrix

open _root_.Matrix

/-! ### 1. Core-EP Inverse Equations, Core Inverse, and Zero-Spectral Projector -/

section CoreEPDefs

variable {n R : Type*} [Semiring R] [StarRing R] [Fintype n] [DecidableEq n]

/-- A square matrix `X` satisfies the three Core-EP inverse equations for `A` if
`X * A ^ (k + 1) = A ^ k`, `A * X ^ 2 = X`, and `(A * X).IsHermitian`, where
`k = drazinIndex A`. -/
@[expose] def IsCoreEPInverseOf (A X : Matrix n n R) : Prop :=
  X * A ^ (drazinIndex A + 1) = A ^ drazinIndex A ∧ A * X ^ 2 = X ∧ (A * X).IsHermitian

/-- Definitional unfolding of `PaperLib.Matrix.IsCoreEPInverseOf`. -/
@[grind =] theorem isCoreEPInverseOf_iff {A X : Matrix n n R} :
    IsCoreEPInverseOf A X ↔
      X * A ^ (drazinIndex A + 1) = A ^ drazinIndex A ∧ A * X ^ 2 = X ∧ (A * X).IsHermitian :=
  Iff.rfl

/-- Over any involutive semiring `R`, a square matrix `X` is a core inverse of `A`
(`StarRing.IsCoreInverseOf A X`) if and only if `X * A ^ 2 = A`, `A * X ^ 2 = X`, and
`(A * X).IsHermitian`. -/
theorem isCoreInverseOf_iff_isHermitian {A X : Matrix n n R} :
    StarRing.IsCoreInverseOf A X ↔ X * A ^ 2 = A ∧ A * X ^ 2 = X ∧ (A * X).IsHermitian := by
  rw [StarRing.isCoreInverseOf_iff_three_eqs, IsHermitian, star_eq_conjTranspose]
  tauto

end CoreEPDefs

section CoreEPProjDef

variable {n R : Type*} [Field R] [PartialOrder R] [StarRing R] [StarOrderedRing R]
  [Fintype n] [DecidableEq n]

/-- The orthogonal Core-EP spectral projector at zero $A^{\pi} = 1 - A A^{\oplus}$. -/
noncomputable def coreEPProj (A : Matrix n n R) : Matrix n n R :=
  1 - A * coreEPInverse A

/-- Definitional unfolding of `PaperLib.Matrix.coreEPProj`. -/
theorem coreEPProj_def (A : Matrix n n R) : coreEPProj A = 1 - A * coreEPInverse A := by
  rw [coreEPProj]

end CoreEPProjDef

/-! ### 2. Three-Equation Characterization and Uniqueness -/

section CoreEPEquations

variable {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

/-- `coreEPInverse A` satisfies the three defining Core-EP inverse equations. -/
theorem isCoreEPInverseOf_coreEPInverse (A : Matrix n n 𝕜) :
    IsCoreEPInverseOf A (coreEPInverse A) := by
  set k := drazinIndex A
  have hk_comm : Commute (A ^ k) (drazinInverse A) := (commute_drazinInverse_self A).pow_left k
  refine ⟨?_, ?_, ?_⟩
  · calc coreEPInverse A * A ^ (drazinIndex A + 1)
        = drazinInverse A * (A ^ drazinIndex A * (A ^ drazinIndex A).pinv * A ^ drazinIndex A) *
            A := by rw [coreEPInverse_def, pow_succ]; simp only [Matrix.mul_assoc]
      _ = (A ^ drazinIndex A * drazinInverse A) * A := by
          rw [mul_pinv_mul_self]
          have hc : drazinInverse A * A ^ drazinIndex A = A ^ drazinIndex A * drazinInverse A :=
            hk_comm.eq.symm
          rw [hc]
      _ = A ^ drazinIndex A := pow_drazinIndex_mul_drazinInverse_mul A
  · calc A * coreEPInverse A ^ 2
        = (A * coreEPInverse A) * coreEPInverse A := by rw [sq, Matrix.mul_assoc]
      _ = (A ^ drazinIndex A * (A ^ drazinIndex A).pinv * A ^ drazinIndex A) *
            drazinInverse A * (A ^ drazinIndex A).pinv := by
          rw [mul_coreEPInverse, coreEPInverse_def]
          have hcomm : drazinInverse A * A ^ drazinIndex A = A ^ drazinIndex A * drazinInverse A :=
            hk_comm.eq.symm
          simp only [Matrix.mul_assoc]
          rw [← Matrix.mul_assoc (drazinInverse A), hcomm]
          simp only [Matrix.mul_assoc]
      _ = coreEPInverse A := by
          rw [mul_pinv_mul_self]
          have hcomm : A ^ drazinIndex A * drazinInverse A = drazinInverse A * A ^ drazinIndex A :=
            hk_comm.eq
          rw [hcomm, ← coreEPInverse_def]
  · rw [mul_coreEPInverse]; exact isHermitian_mul_pinv (A ^ k)

/-- `X` satisfies `IsCoreEPInverseOf A X` if and only if `X = coreEPInverse A`. -/
theorem isCoreEPInverseOf_iff_eq_coreEPInverse {A X : Matrix n n 𝕜} :
    IsCoreEPInverseOf A X ↔ X = coreEPInverse A := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ isCoreEPInverseOf_coreEPInverse A⟩
  rcases Nat.eq_zero_or_pos (drazinIndex A) with hk0 | hkpos
  · have hu : IsUnit A := drazinIndex_eq_zero_iff_isUnit.mp hk0
    have hXA : X * A = 1 := by simpa [hk0] using h.1
    have hcoreA : coreEPInverse A * A = 1 := by
      simpa [hk0] using (isCoreEPInverseOf_coreEPInverse A).1
    rcases hu with ⟨u, rfl⟩
    calc X = X * (↑u : Matrix n n 𝕜) * (↑u⁻¹ : Matrix n n 𝕜) := by
          rw [Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]
      _ = coreEPInverse (↑u : Matrix n n 𝕜) * (↑u : Matrix n n 𝕜) * (↑u⁻¹ : Matrix n n 𝕜) := by
          rw [hXA, hcoreA]
      _ = coreEPInverse (↑u : Matrix n n 𝕜) := by
          rw [Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]
  · have hpc : StarRing.IsPseudoCoreInverseOf A X (drazinIndex A) :=
      StarRing.isPseudoCoreInverseOf_iff.mpr ⟨hkpos, h.1, h.2.1, h.2.2.eq⟩
    exact hpc.eq_pseudoCoreInverse.trans (coreEPInverse_eq_pseudoCoreInverse A).symm

/-- Over an `RCLike` field `𝕜`, a square matrix `A` admits at most one Core-EP inverse. -/
theorem IsCoreEPInverseOf.unique {A X Y : Matrix n n 𝕜}
    (hX : IsCoreEPInverseOf A X) (hY : IsCoreEPInverseOf A Y) : X = Y :=
  (isCoreEPInverseOf_iff_eq_coreEPInverse.mp hX).trans
    (isCoreEPInverseOf_iff_eq_coreEPInverse.mp hY).symm

/-- When `drazinIndex A ≤ 1`, core inverses and Core-EP inverses coincide. -/
theorem isCoreInverseOf_iff_isCoreEPInverseOf_of_drazinIndex_le_one {A X : Matrix n n 𝕜}
    (hk : drazinIndex A ≤ 1) : StarRing.IsCoreInverseOf A X ↔ IsCoreEPInverseOf A X := by
  rw [isCoreInverseOf_iff_isHermitian]
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hk with hk0 | hk1
  · rw [isCoreEPInverseOf_iff, hk0, zero_add, pow_one, pow_zero]
    rcases drazinIndex_eq_zero_iff_isUnit.mp hk0 with ⟨u, rfl⟩
    refine ⟨fun ⟨hXA2, hAX2, hHerm⟩ ↦ ⟨?_, hAX2, hHerm⟩, fun ⟨hXA, hAX2, hHerm⟩ ↦ ⟨?_, hAX2, hHerm⟩⟩
    · have hXinv : X = (↑u⁻¹ : Matrix n n 𝕜) := by
        calc X = (X * (↑u : Matrix n n 𝕜) ^ 2) *
              ((↑u⁻¹ : Matrix n n 𝕜) * (↑u⁻¹ : Matrix n n 𝕜)) := by
              rw [sq]; simp only [Matrix.mul_assoc]
              rw [← Matrix.mul_assoc (↑u : Matrix n n 𝕜) (↑u⁻¹ : Matrix n n 𝕜),
                Units.mul_inv, Matrix.one_mul, Units.mul_inv, Matrix.mul_one]
          _ = (↑u : Matrix n n 𝕜) * ((↑u⁻¹ : Matrix n n 𝕜) * (↑u⁻¹ : Matrix n n 𝕜)) := by
              rw [hXA2]
          _ = (↑u⁻¹ : Matrix n n 𝕜) := by
              rw [← Matrix.mul_assoc, Units.mul_inv, Matrix.one_mul]
      rw [hXinv, Units.inv_mul]
    · rw [sq, ← Matrix.mul_assoc, hXA, Matrix.one_mul]
  · rw [isCoreEPInverseOf_iff, hk1, pow_one]

end CoreEPEquations

/-! ### 3. Wang's Unitary Core-EP Block Decomposition -/

section CoreEPDecomposition

variable {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

private lemma toEuclideanLin_mul_eq (A B : Matrix n n 𝕜) :
    (A * B).toEuclideanLin = A.toEuclideanLin.comp B.toEuclideanLin := by
  ext v i; simp [Matrix.toEuclideanLin, Matrix.mulVec_mulVec]

private lemma fromBlocks_pow_zero_bl {m₁ m₂ R : Type*} [Semiring R] [Fintype m₁] [DecidableEq m₁]
    [Fintype m₂] [DecidableEq m₂] (T : Matrix m₁ m₁ R) (S : Matrix m₁ m₂ R)
    (N : Matrix m₂ m₂ R) :
    ∀ k : ℕ, ∃ S_k : Matrix m₁ m₂ R,
      (fromBlocks T S 0 N) ^ k = fromBlocks (T ^ k) S_k 0 (N ^ k)
  | 0 => ⟨0, by simp [fromBlocks_one]⟩
  | k + 1 => by
      obtain ⟨S_k, ih⟩ := fromBlocks_pow_zero_bl T S N k
      refine ⟨T ^ k * S + S_k * N, ?_⟩
      rw [pow_succ, ih, fromBlocks_multiply]
      simp [← pow_succ]

/-- **Wang's unitary Core-EP block decomposition**: for any square matrix `A : Matrix n n 𝕜` over
an `RCLike` field `𝕜`, with `k = drazinIndex A` and `r = (A ^ k).rank`, there exist an index
equivalence `e : Fin r ⊕ Fin (Fintype.card n - r) ≃ n`, a unitary matrix `U : unitaryGroup n 𝕜`,
an invertible block `T` with inverse `Tinv`, an off-diagonal block `S`, and a nilpotent block `N`
with `N ^ k = 0` such that:
1. `(unitaryReindexStarAlgEquiv e U).symm A = fromBlocks T S 0 N`,
2. `(unitaryReindexStarAlgEquiv e U).symm (coreEPInverse A) = fromBlocks Tinv 0 0 0`, and
3. `(unitaryReindexStarAlgEquiv e U).symm (coreEPProj A) = fromBlocks 0 0 0 1`. -/
theorem exists_unitary_coreEP_block (A : Matrix n n 𝕜) :
    ∃ (e : Fin (A ^ drazinIndex A).rank ⊕ Fin (Fintype.card n - (A ^ drazinIndex A).rank) ≃ n)
      (U : unitaryGroup n 𝕜)
      (T Tinv : Matrix (Fin (A ^ drazinIndex A).rank) (Fin (A ^ drazinIndex A).rank) 𝕜)
      (S : Matrix (Fin (A ^ drazinIndex A).rank)
        (Fin (Fintype.card n - (A ^ drazinIndex A).rank)) 𝕜)
      (N : Matrix (Fin (Fintype.card n - (A ^ drazinIndex A).rank))
        (Fin (Fintype.card n - (A ^ drazinIndex A).rank)) 𝕜),
      T * Tinv = 1 ∧ Tinv * T = 1 ∧ N ^ drazinIndex A = 0 ∧
      (unitaryReindexStarAlgEquiv e U).symm A = fromBlocks T S 0 N ∧
      (unitaryReindexStarAlgEquiv e U).symm (coreEPInverse A) = fromBlocks Tinv 0 0 0 ∧
      (unitaryReindexStarAlgEquiv e U).symm (coreEPProj A) = fromBlocks 0 0 0 1 := by
  set k := drazinIndex A
  set r := (A ^ k).rank
  set s := Fintype.card n - r
  set V : Submodule 𝕜 (EuclideanSpace 𝕜 n) := LinearMap.range (A ^ k).toEuclideanLin
  have hfin_V : Module.finrank 𝕜 V = r := (Matrix.rank_eq_finrank_range_toEuclideanLin (A ^ k)).symm
  have hr_le : r ≤ Fintype.card n := by
    rw [← hfin_V, ← finrank_euclideanSpace (𝕜 := 𝕜) (ι := n)]
    exact Submodule.finrank_le V
  have hrs : r + s = Fintype.card n := Nat.add_sub_of_le hr_le
  have hmap_V : Submodule.map A.toEuclideanLin V = V := by
    have hle : Submodule.map A.toEuclideanLin V ≤ V := by
      rw [← LinearMap.range_comp, ← toEuclideanLin_mul_eq, ← pow_succ', pow_succ,
        toEuclideanLin_mul_eq]
      exact LinearMap.range_comp_le_range _ _
    refine Submodule.eq_of_le_of_finrank_eq hle ?_
    rw [← LinearMap.range_comp, ← toEuclideanLin_mul_eq, ← pow_succ',
      ← Matrix.rank_eq_finrank_range_toEuclideanLin (A ^ (k + 1)),
      ← rank_pow_drazinIndex_eq_succ A, hfin_V]
  let bV : OrthonormalBasis (Fin r) 𝕜 V :=
    (stdOrthonormalBasis 𝕜 V).reindex (finCongr hfin_V)
  have horth_V : Orthonormal 𝕜 (fun i : Fin r ↦ (bV i : EuclideanSpace 𝕜 n)) := by
    rw [orthonormal_iff_ite]; intro i j
    simpa only [Submodule.coe_inner] using (orthonormal_iff_ite.mp bV.orthonormal) i j
  let e_sum : (Fin r ⊕ Fin s : Type) ≃ Fin (Fintype.card n) :=
    finSumFinEquiv.trans (finCongr hrs)
  have horth_inj : Orthonormal 𝕜 (Set.range (e_sum ∘ Sum.inl) |>.domRestrict
      (fun idx : Fin (Fintype.card n) ↦
        if h : ∃ i : Fin r, e_sum (Sum.inl i) = idx then
          (bV (Classical.choose h) : EuclideanSpace 𝕜 n)
        else 0)) := by
    refine ⟨?_, ?_⟩
    · rintro ⟨_, ⟨i, rfl⟩⟩
      simp only [Set.domRestrict_apply]
      split_ifs with h'
      · have hci : Classical.choose h' = i :=
          Sum.inl.inj (e_sum.injective (Classical.choose_spec h'))
        rw [hci]; exact horth_V.1 i
      · exact False.elim (h' ⟨i, rfl⟩)
    · rintro ⟨_, ⟨i, rfl⟩⟩ ⟨_, ⟨j, rfl⟩⟩ hne
      have hij : i ≠ j := fun h ↦ hne (by subst h; rfl)
      simp only [Set.domRestrict_apply]
      split_ifs with hi' hj'
      · have hci : Classical.choose hi' = i :=
          Sum.inl.inj (e_sum.injective (Classical.choose_spec hi'))
        have hcj : Classical.choose hj' = j :=
          Sum.inl.inj (e_sum.injective (Classical.choose_spec hj'))
        rw [hci, hcj]; exact horth_V.2 hij
      · exact False.elim (hj' ⟨j, rfl⟩)
      · exact False.elim (hi' ⟨i, rfl⟩)
      · exact False.elim (hi' ⟨i, rfl⟩)
  obtain ⟨b₀, hb₀⟩ := horth_inj.exists_orthonormalBasis_extension_of_card_eq
    (by simp only [finrank_euclideanSpace, Fintype.card_fin])
  let b' : OrthonormalBasis (Fin r ⊕ Fin s : Type) 𝕜 (EuclideanSpace 𝕜 n) :=
    b₀.reindex e_sum.symm
  have hb'_inl : ∀ i : Fin r, b' (Sum.inl i) = (bV i : EuclideanSpace 𝕜 n) := by
    intro i
    simp only [b', OrthonormalBasis.reindex_apply, Equiv.symm_symm]
    have hmem : e_sum (Sum.inl i) ∈ Set.range (e_sum ∘ Sum.inl) := ⟨i, rfl⟩
    have h1 := hb₀ (e_sum (Sum.inl i)) hmem
    split_ifs at h1 with hi'
    · have hci : Classical.choose hi' = i :=
        Sum.inl.inj (e_sum.injective (Classical.choose_spec hi'))
      rwa [hci] at h1
    · exact False.elim (hi' ⟨i, rfl⟩)
  have horth_b' : Orthonormal 𝕜 (fun i : Fin r ↦ b' (Sum.inl i)) :=
    b'.orthonormal.comp Sum.inl Sum.inl_injective
  have hspan_V : Submodule.span 𝕜 (Set.range (fun i : Fin r ↦ b' (Sum.inl i))) = V := by
    refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
    · rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩; dsimp only; rw [hb'_inl i]; exact (bV i).2
    · rw [finrank_span_eq_card (R := 𝕜) horth_b'.linearIndependent, Fintype.card_fin, hfin_V]
  have hb'_inr_orth : ∀ j : Fin s, b' (Sum.inr j) ∈ Vᗮ := by
    intro j; rw [Submodule.mem_orthogonal]; intro v hv; rw [← hspan_V] at hv
    induction hv using Submodule.span_induction with
    | mem x hx => rcases hx with ⟨i, rfl⟩; exact b'.orthonormal.2 (by simp)
    | zero => simp
    | add x y _ _ ihx ihy => rw [inner_add_left, ihx, ihy, add_zero]
    | smul c x _ ihx => rw [inner_smul_left, ihx, mul_zero]
  have hcard_sum : Fintype.card (Fin r ⊕ Fin s : Type) = Fintype.card n := by
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]; exact hrs
  let e : (Fin r ⊕ Fin s : Type) ≃ n := Fintype.equivOfCardEq hcard_sum
  let b : OrthonormalBasis n 𝕜 (EuclideanSpace 𝕜 n) := b'.reindex e
  let U : unitaryGroup n 𝕜 :=
    ⟨(EuclideanSpace.basisFun n 𝕜).toBasis.toMatrix b.toBasis,
      (EuclideanSpace.basisFun n 𝕜).toMatrix_orthonormalBasis_mem_unitary b⟩
  let φ := unitaryReindexStarAlgEquiv e U
  have hU_apply (idx : n) (ac : Fin r ⊕ Fin s) :
      (U : Matrix n n 𝕜) idx (e ac) = (b' ac).ofLp idx := by
    simp [U, Module.Basis.toMatrix_apply, b]
  have hconj_entry (M : Matrix n n 𝕜) (a c : Fin r ⊕ Fin s) :
      (φ.symm M) a c = ⟪b' a, M.toEuclideanLin (b' c)⟫_𝕜 := by
    simp only [φ, unitaryReindexStarAlgEquiv_symm_apply, submatrix_apply, Matrix.mul_apply,
      conjTranspose_apply, hU_apply, PiLp.inner_apply, RCLike.inner_apply,
      RCLike.star_def, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
      mulVec, dotProduct, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun idx _ ↦ Finset.sum_congr rfl fun jdx _ ↦ ?_
    ring
  let T : Matrix (Fin r) (Fin r) 𝕜 :=
    Matrix.of fun i₁ i₂ ↦ ⟪b' (Sum.inl i₁), A.toEuclideanLin (b' (Sum.inl i₂))⟫_𝕜
  let S : Matrix (Fin r) (Fin s) 𝕜 :=
    Matrix.of fun i₁ j₂ ↦ ⟪b' (Sum.inl i₁), A.toEuclideanLin (b' (Sum.inr j₂))⟫_𝕜
  let N : Matrix (Fin s) (Fin s) 𝕜 :=
    Matrix.of fun j₁ j₂ ↦ ⟪b' (Sum.inr j₁), A.toEuclideanLin (b' (Sum.inr j₂))⟫_𝕜
  have hA_block : φ.symm A = fromBlocks T S 0 N := by
    ext a c; rw [hconj_entry]
    cases a with
    | inl i₁ => cases c with | inl i₂ => simp [T] | inr j₂ => simp [S]
    | inr j₁ =>
        cases c with
        | inl i₂ =>
            simp only [fromBlocks_apply₂₁, Matrix.zero_apply]
            have hmem : A.toEuclideanLin (b' (Sum.inl i₂)) ∈ V := by
              rw [← hmap_V]; refine ⟨b' (Sum.inl i₂), ?_, rfl⟩; rw [hb'_inl i₂]; exact (bV i₂).2
            exact inner_eq_zero_symm.mp
              ((Submodule.mem_orthogonal V (b' (Sum.inr j₁))).mp (hb'_inr_orth j₁) _ hmem)
        | inr j₂ => simp [N]
  have hT_inj : Function.Injective T.mulVec := by
    change Function.Injective T.mulVecLin
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro v hv
    rw [LinearMap.mem_ker, mulVecLin_apply] at hv
    let w : EuclideanSpace 𝕜 n := ∑ i₂ : Fin r, v i₂ • b' (Sum.inl i₂)
    have hw_mem : w ∈ V :=
      Submodule.sum_mem V fun i₂ _ ↦ Submodule.smul_mem V _ (by rw [hb'_inl i₂]; exact (bV i₂).2)
    have hAw_mem : A.toEuclideanLin w ∈ V := by rw [← hmap_V]; exact ⟨w, hw_mem, rfl⟩
    have hAw_zero : A.toEuclideanLin w = 0 := by
      have horth_all : A.toEuclideanLin w ∈ Vᗮ := by
        rw [Submodule.mem_orthogonal]; intro u hu; rw [← hspan_V] at hu
        induction hu using Submodule.span_induction with
        | mem x hx =>
            rcases hx with ⟨i₁, rfl⟩
            simpa only [w, map_sum, map_smul, inner_sum, inner_smul_right, mulVec, dotProduct, T,
              Matrix.of_apply, Pi.zero_apply, mul_comm] using congrFun hv i₁
        | zero => simp
        | add x y _ _ ihx ihy => rw [inner_add_left, ihx, ihy, add_zero]
        | smul c x _ ihx => rw [inner_smul_left, ihx, mul_zero]
      exact inner_self_eq_zero.mp ((Submodule.mem_orthogonal V _).mp horth_all _ hAw_mem)
    let fV : V →ₗ[𝕜] V := A.toEuclideanLin.restrict fun x hx ↦ by rw [← hmap_V]; exact ⟨x, hx, rfl⟩
    have hfV_surj : Function.Surjective fV := by
      rintro ⟨y, hy⟩; rw [← hmap_V] at hy; rcases hy with ⟨x, hx, rfl⟩; exact ⟨⟨x, hx⟩, rfl⟩
    have hfv_eq : fV ⟨w, hw_mem⟩ = fV 0 := by rw [map_zero]; exact Subtype.ext hAw_zero
    have hw_zero : w = 0 :=
      congrArg Subtype.val ((LinearMap.injective_iff_surjective.mpr hfV_surj) hfv_eq)
    ext i₁
    have hinner0 : ⟪b' (Sum.inl i₁), w⟫_𝕜 = 0 := by rw [hw_zero, inner_zero_right]
    simp only [w, inner_sum, inner_smul_right, orthonormal_iff_ite.mp b'.orthonormal,
      Sum.inl.injEq, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      at hinner0
    exact hinner0
  clear_value T S N
  let eT : (Fin r → 𝕜) ≃ₗ[𝕜] (Fin r → 𝕜) :=
    LinearEquiv.ofBijective T.mulVecLin ⟨hT_inj, LinearMap.injective_iff_surjective.mp hT_inj⟩
  let Tinv : Matrix (Fin r) (Fin r) 𝕜 := eT.symm.toLinearMap.toMatrix'
  have hT_mat : LinearMap.toMatrix' T.mulVecLin = T := LinearMap.toMatrix'_toLin' T
  have hTTinv : T * Tinv = 1 := by
    ext i j
    have h1 := LinearMap.toMatrix'_mul T.mulVecLin eT.symm.toLinearMap
    have h2 : T.mulVecLin * eT.symm.toLinearMap = LinearMap.id :=
      LinearMap.ext fun v ↦ eT.apply_symm_apply v
    rw [h2, LinearMap.toMatrix'_id, hT_mat] at h1
    exact (congrFun (congrFun h1 i) j).symm
  have hTinvT : Tinv * T = 1 := by
    ext i j
    have h1 := LinearMap.toMatrix'_mul eT.symm.toLinearMap T.mulVecLin
    have h2 : eT.symm.toLinearMap * T.mulVecLin = LinearMap.id :=
      LinearMap.ext fun v ↦ eT.symm_apply_apply v
    rw [h2, LinearMap.toMatrix'_id, hT_mat] at h1
    exact (congrFun (congrFun h1 i) j).symm
  clear_value Tinv
  have hNk : N ^ k = 0 := by
    obtain ⟨_, hpow_block⟩ := fromBlocks_pow_zero_bl T S N k
    have h1 : (fromBlocks T S 0 N) ^ k = φ.symm (A ^ k) := by
      rw [← hA_block, map_pow]
    ext j₁ j₂
    have hent := congrFun (congrFun (hpow_block.symm.trans h1) (Sum.inr j₁)) (Sum.inr j₂)
    simp only [fromBlocks_apply₂₂, hconj_entry] at hent
    rw [hent]
    exact inner_eq_zero_symm.mp
      ((Submodule.mem_orthogonal V (b' (Sum.inr j₁))).mp (hb'_inr_orth j₁) _
        ⟨b' (Sum.inr j₂), rfl⟩)
  clear_value U
  have hX_block : φ.symm (coreEPInverse A) = fromBlocks Tinv 0 0 0 := by
    have hX_eq : coreEPInverse A = φ (fromBlocks Tinv 0 0 0) := by
      refine (isCoreEPInverseOf_iff_eq_coreEPInverse.mp ⟨?_, ?_, ?_⟩).symm
      · apply φ.symm.injective
        rw [map_mul, map_pow, map_pow]
        change φ.symm (φ (fromBlocks Tinv 0 0 0)) * φ.symm A ^ (drazinIndex A + 1) =
          φ.symm A ^ drazinIndex A
        rw [StarAlgEquiv.symm_apply_apply, hA_block]
        obtain ⟨S_k, hpow_k⟩ := fromBlocks_pow_zero_bl T S N k
        rw [pow_succ', hpow_k, hNk, fromBlocks_multiply, fromBlocks_multiply]
        simp only [Matrix.zero_mul, add_zero, Matrix.mul_zero, ← Matrix.mul_assoc,
          hTinvT, Matrix.one_mul]
      · apply φ.symm.injective
        rw [map_mul, map_pow]
        change φ.symm A * φ.symm (φ (fromBlocks Tinv 0 0 0)) ^ 2 =
          φ.symm (φ (fromBlocks Tinv 0 0 0))
        rw [StarAlgEquiv.symm_apply_apply, hA_block, sq, fromBlocks_multiply,
          fromBlocks_multiply]
        simp [← Matrix.mul_assoc, hTTinv]
      · have hprod : φ.symm (A * φ (fromBlocks Tinv 0 0 0)) = fromBlocks 1 0 0 0 := by
          rw [map_mul, hA_block, StarAlgEquiv.symm_apply_apply, fromBlocks_multiply]
          simp [hTTinv]
        have hherm : (φ.symm (A * φ (fromBlocks Tinv 0 0 0))).IsHermitian := by
          rw [hprod, IsHermitian, fromBlocks_conjTranspose]; simp
        rw [IsHermitian, ← map_conjTranspose_starAlgEquiv] at hherm
        exact φ.symm.injective hherm
    rw [hX_eq, StarAlgEquiv.symm_apply_apply]
  have hproj_block : φ.symm (coreEPProj A) = fromBlocks 0 0 0 1 := by
    rw [coreEPProj_def, map_sub, map_one, map_mul, hA_block, hX_block, fromBlocks_multiply]
    ext a c; cases a <;> cases c <;> simp [hTTinv, Matrix.one_apply]
  exact ⟨e, U, T, Tinv, S, N, hTTinv, hTinvT, hNk, hA_block, hX_block, hproj_block⟩

/-- **Wang's additive Core-EP decomposition**: every square matrix `A : Matrix n n 𝕜` over an
`RCLike` field `𝕜` with `0 < drazinIndex A` decomposes as `A = A₁ + A₂` with `drazinIndex A₁ ≤ 1`,
`A₂ ^ drazinIndex A = 0`, `A₁ᴴ * A₂ = 0`, and `A₂ * A₁ = 0`. -/
theorem exists_coreEPDecomposition (A : Matrix n n 𝕜) (hk : 0 < drazinIndex A) :
    ∃ A₁ A₂ : Matrix n n 𝕜,
      A = A₁ + A₂ ∧ drazinIndex A₁ ≤ 1 ∧ A₂ ^ drazinIndex A = 0 ∧
      A₁ᴴ * A₂ = 0 ∧ A₂ * A₁ = 0 := by
  obtain ⟨e, U, T, Tinv, S, N, hTTinv, hTinvT, hNk, hA_block, _, _⟩ :=
    exists_unitary_coreEP_block A
  let φ := unitaryReindexStarAlgEquiv e U
  let A₁ : Matrix n n 𝕜 := φ (fromBlocks T S 0 0)
  let A₂ : Matrix n n 𝕜 := φ (fromBlocks 0 0 0 N)
  refine ⟨A₁, A₂, ?_, ?_, ?_, ?_, ?_⟩
  · have hA_eq := congrArg (unitaryReindexStarAlgEquiv e U) hA_block
    rw [StarAlgEquiv.apply_symm_apply] at hA_eq
    dsimp only [A₁, A₂, φ]
    conv_lhs => rw [hA_eq]
    simp only [← map_add, fromBlocks_add, add_zero, zero_add]
  · rw [← isGroupInvertible_iff_drazinIndex_le_one]
    let B₁ := fromBlocks T S
      (0 : Matrix (Fin (Fintype.card n - (A ^ drazinIndex A).rank))
        (Fin (A ^ drazinIndex A).rank) 𝕜) 0
    let X₁ := fromBlocks Tinv (Tinv ^ 2 * S)
      (0 : Matrix (Fin (Fintype.card n - (A ^ drazinIndex A).rank))
        (Fin (A ^ drazinIndex A).rank) 𝕜) 0
    refine ⟨φ X₁, isDrazinInverseOf_one_iff_mul_and_comm.mpr ⟨?_, ?_, ?_⟩⟩
    · have h1 : B₁ * X₁ * B₁ = B₁ := by
        dsimp only [B₁, X₁]
        rw [fromBlocks_multiply, fromBlocks_multiply]
        ext a c; cases a <;> cases c <;> simp [hTTinv]
      simpa only [A₁, B₁, X₁, map_mul] using congrArg φ h1
    · have h2 : X₁ * B₁ * X₁ = X₁ := by
        dsimp only [B₁, X₁]
        rw [fromBlocks_multiply, fromBlocks_multiply]
        ext a c; cases a <;> cases c <;> simp [sq, ← Matrix.mul_assoc, hTinvT]
      simpa only [A₁, B₁, X₁, map_mul] using congrArg φ h2
    · have h3 : B₁ * X₁ = X₁ * B₁ := by
        dsimp only [B₁, X₁]
        rw [fromBlocks_multiply, fromBlocks_multiply]
        ext a c; cases a <;> cases c <;> simp [sq, ← Matrix.mul_assoc, hTTinv, hTinvT]
      simpa only [A₁, B₁, X₁, map_mul] using congrArg φ h3
  · have hpow0 : (fromBlocks
        (0 : Matrix (Fin (A ^ drazinIndex A).rank) (Fin (A ^ drazinIndex A).rank) 𝕜)
        0 0 N) ^ drazinIndex A = 0 := by
      have hpow_diag : ∀ m : ℕ, (fromBlocks
          (0 : Matrix (Fin (A ^ drazinIndex A).rank) (Fin (A ^ drazinIndex A).rank) 𝕜)
          0 0 N) ^ m = fromBlocks (0 ^ m) 0 0 (N ^ m) := by
        intro m; induction m with
        | zero => simp [fromBlocks_one]
        | succ m ih =>
            rw [pow_succ, ih, fromBlocks_multiply]
            ext a c; cases a <;> cases c <;> simp [← pow_succ]
      rw [hpow_diag, zero_pow hk.ne', hNk, ← fromBlocks_zero]
    simpa only [A₂, map_pow, map_zero] using congrArg φ hpow0
  · simp only [A₁, A₂, ← map_conjTranspose_starAlgEquiv, ← map_mul, fromBlocks_conjTranspose,
      fromBlocks_multiply]
    simp
  · simp only [A₁, A₂, ← map_mul, fromBlocks_multiply]
    simp

/-- Uniqueness of commuting Core-EP splittings: if `A = A₁ + A₂` with `drazinIndex A₁ ≤ 1`,
`A₂ ^ drazinIndex A = 0`, `A₁ᴴ * A₂ = 0`, and `A₂ * A₁ = 0`, then
`A₁ = A * coreEPInverse A * A` and `A₂ = A - A₁`. -/
theorem unique_coreEPDecomposition {A A₁ A₂ : Matrix n n 𝕜} (hsum : A = A₁ + A₂)
    (hk₁ : drazinIndex A₁ ≤ 1) (hA₂k : A₂ ^ drazinIndex A = 0)
    (h12 : A₁ᴴ * A₂ = 0) (h21 : A₂ * A₁ = 0) :
    A₁ = A * coreEPInverse A * A ∧ A₂ = A - A₁ := by
  rcases isEmpty_or_nonempty n with hne | hne
  · exact ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  have : Nonempty n := hne
  set k := drazinIndex A
  have hcore₁ := isCoreEPInverseOf_coreEPInverse A₁
  rcases isGroupInvertible_iff_drazinIndex_le_one.mpr hk₁ with ⟨D, hD⟩
  have hA₁_eq : A₁ = A₁ ^ 2 * D := by
    have h := hD.pow_mul_self
    rw [pow_one] at h
    rw [sq, Matrix.mul_assoc, hD.commute.eq, ← Matrix.mul_assoc]
    exact h.symm
  have hA₁_proj : (A₁ * coreEPInverse A₁) * A₁ = A₁ := by
    have h1 : coreEPInverse A₁ * A₁ ^ 2 = A₁ := by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hk₁ with h0 | h1'
      · have h := hcore₁.1
        rw [h0, zero_add, pow_one, pow_zero] at h
        rw [sq, ← Matrix.mul_assoc, h, Matrix.one_mul]
      · have h := hcore₁.1
        rw [h1', pow_one] at h
        exact h
    calc (A₁ * coreEPInverse A₁) * A₁
        = (A₁ * coreEPInverse A₁) * (A₁ ^ 2 * D) := by rw [← hA₁_eq]
      _ = A₁ * (coreEPInverse A₁ * A₁ ^ 2) * D := by simp only [Matrix.mul_assoc]
      _ = A₁ ^ 2 * D := by rw [h1, ← sq]
      _ = A₁ := hA₁_eq.symm
  have hproj_A₂ : (A₁ * coreEPInverse A₁) * A₂ = 0 := by
    calc (A₁ * coreEPInverse A₁) * A₂
        = (A₁ * coreEPInverse A₁)ᴴ * A₂ := by rw [hcore₁.2.2.eq]
      _ = (coreEPInverse A₁)ᴴ * (A₁ᴴ * A₂) := by rw [conjTranspose_mul, Matrix.mul_assoc]
      _ = 0 := by rw [h12, Matrix.mul_zero]
  have hA₁_eq_res : A₁ = A * coreEPInverse A * A := by
    by_cases hk0 : k = 0
    · have h : A₂ ^ drazinIndex A = 0 := hA₂k
      rw [show drazinIndex A = 0 from hk0, pow_zero] at h
      exact absurd h one_ne_zero
    · have hk_pos : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
      have hpow_form : ∀ m : ℕ, 1 ≤ m → ∃ X : Matrix n n 𝕜, A ^ m = A₁ * X + A₂ ^ m := by
        intro m hm
        induction m with
        | zero => omega
        | succ m ih =>
            rcases Nat.eq_zero_or_pos m with rfl | hm'
            · exact ⟨1, by simpa using hsum⟩
            · obtain ⟨X, ihX⟩ := ih hm'
              refine ⟨A₁ * X + A₂ ^ m, ?_⟩
              rw [pow_succ', ihX]
              conv_lhs => arg 1; rw [hsum]
              rw [Matrix.add_mul, Matrix.mul_add A₂ (A₁ * X), ← Matrix.mul_assoc A₂ A₁ X,
                h21, Matrix.zero_mul, zero_add, ← pow_succ']
      obtain ⟨X_k, hAk_form⟩ := hpow_form k hk_pos
      have hAk : A ^ k = A₁ * X_k := by
        have h2 : A₂ ^ k = 0 := hA₂k
        rw [hAk_form, h2, add_zero]
      have hpow_mul_A₁ : ∀ m : ℕ, A ^ m * A₁ = A₁ ^ (m + 1) := by
        intro m
        induction m with
        | zero => simp
        | succ m ih =>
            rw [pow_succ A m, Matrix.mul_assoc]
            conv_lhs => arg 2; arg 1; rw [hsum]
            rw [Matrix.add_mul, h21, add_zero, ← Matrix.mul_assoc, ih, ← pow_succ A₁ (m + 1)]
      have hA₁_pow_D : ∀ m : ℕ, A₁ ^ (m + 1) * D ^ m = A₁ := by
        intro m
        induction m with
        | zero => simp
        | succ m ih =>
            calc A₁ ^ (m + 2) * D ^ (m + 1)
                = (A₁ ^ (m + 1) * A₁) * (D * D ^ m) := by
                  rw [pow_succ A₁ (m + 1), pow_succ' D m]
              _ = (A₁ ^ m * A₁) * (A₁ * D) * D ^ m := by
                  rw [pow_succ A₁ m]; simp only [Matrix.mul_assoc]
              _ = A₁ ^ m * (A₁ ^ 2 * D) * D ^ m := by
                  rw [sq]; simp only [Matrix.mul_assoc]
              _ = A₁ ^ (m + 1) * D ^ m := by
                  rw [← hA₁_eq, ← pow_succ A₁ m]
              _ = A₁ := ih
      have hcore := isCoreEPInverseOf_coreEPInverse A
      have hP_Ak : (A * coreEPInverse A) * A ^ k = A ^ k := by
        calc (A * coreEPInverse A) * A ^ k
            = (A * coreEPInverse A) * (A ^ (k + 1) * drazinInverse A) := by
              rw [pow_succ_drazinIndex_mul_drazinInverse]
          _ = A * (coreEPInverse A * A ^ (k + 1)) * drazinInverse A := by
              simp only [Matrix.mul_assoc]
          _ = A * A ^ k * drazinInverse A := by rw [hcore.1]
          _ = A ^ (k + 1) * drazinInverse A := by rw [← pow_succ']
          _ = A ^ k := pow_succ_drazinIndex_mul_drazinInverse A
      have hP_A₁ : (A * coreEPInverse A) * A₁ = A₁ := by
        calc (A * coreEPInverse A) * A₁
            = (A * coreEPInverse A) * ((A ^ k * A₁) * D ^ k) := by
              rw [hpow_mul_A₁ k, hA₁_pow_D k]
          _ = ((A * coreEPInverse A) * A ^ k) * (A₁ * D ^ k) := by
              simp only [Matrix.mul_assoc]
          _ = A ^ k * (A₁ * D ^ k) := by rw [hP_Ak]
          _ = (A ^ k * A₁) * D ^ k := by simp only [Matrix.mul_assoc]
          _ = A₁ := by rw [hpow_mul_A₁ k, hA₁_pow_D k]
      have hP₁_Ak : (A₁ * coreEPInverse A₁) * A ^ k = A ^ k := by
        rw [hAk, ← Matrix.mul_assoc, hA₁_proj]
      have hP_pow : A * coreEPInverse A = A ^ k * coreEPInverse A ^ k :=
        (pow_mul_pow_eq_mul_of_mul_sq hcore.2.1 hk_pos).symm
      have hP_mul_P₁ :
          (A * coreEPInverse A) * (A₁ * coreEPInverse A₁) = A₁ * coreEPInverse A₁ := by
        rw [← Matrix.mul_assoc, hP_A₁]
      have hP₁_mul_P :
          (A₁ * coreEPInverse A₁) * (A * coreEPInverse A) = A * coreEPInverse A := by
        rw [hP_pow, ← Matrix.mul_assoc, hP₁_Ak]
      have hproj_eq : A * coreEPInverse A = A₁ * coreEPInverse A₁ := by
        have ht := congrArg _root_.Matrix.conjTranspose hP_mul_P₁
        rw [conjTranspose_mul, hcore.2.2.eq, hcore₁.2.2.eq] at ht
        exact hP₁_mul_P.symm.trans ht
      conv_rhs => arg 2; rw [hsum]
      rw [Matrix.mul_add, hproj_eq, hA₁_proj, hproj_A₂, add_zero]
  exact ⟨hA₁_eq_res, by rw [hsum]; abel⟩

end CoreEPDecomposition

/-! ### 4. Core-EP Projector, Equivariance, and Gao--Chen Power Identities -/

section CoreEPIdentities

variable {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

/-- `A * coreEPInverse A` is Hermitian. -/
theorem isHermitian_mul_coreEPInverse (A : Matrix n n 𝕜) :
    (A * coreEPInverse A).IsHermitian :=
  (isCoreEPInverseOf_coreEPInverse A).2.2

/-- `A * coreEPInverse A` is idempotent. -/
theorem isIdempotentElem_mul_coreEPInverse (A : Matrix n n 𝕜) :
    IsIdempotentElem (A * coreEPInverse A) := by
  rw [IsIdempotentElem]
  calc (A * coreEPInverse A) * (A * coreEPInverse A)
      = A * (coreEPInverse A * A * coreEPInverse A) := by simp only [Matrix.mul_assoc]
    _ = A * coreEPInverse A := by rw [isOuterInverse_coreEPInverse A]

/-- The zero-spectral projector `coreEPProj A = 1 - A * coreEPInverse A` is Hermitian. -/
theorem isHermitian_coreEPProj (A : Matrix n n 𝕜) : (coreEPProj A).IsHermitian :=
  isHermitian_one.sub (isHermitian_mul_coreEPInverse A)

/-- The zero-spectral projector `coreEPProj A = 1 - A * coreEPInverse A` is idempotent. -/
theorem isIdempotentElem_coreEPProj (A : Matrix n n 𝕜) : IsIdempotentElem (coreEPProj A) := by
  rw [IsIdempotentElem, coreEPProj_def]
  have hid : (A * coreEPInverse A) * (A * coreEPInverse A) = A * coreEPInverse A :=
    isIdempotentElem_mul_coreEPInverse A
  rw [sub_mul, mul_sub, mul_sub, Matrix.one_mul, Matrix.mul_one, hid]
  noncomm_ring

/-- As an orthogonal projector, `coreEPProj A` has Euclidean operator norm at most `1`. -/
theorem l2_opNorm_coreEPProj_le_one (A : Matrix n n 𝕜) : ‖coreEPProj A‖ ≤ 1 := by
  have hproj := isIdempotentElem_coreEPProj A
  rw [IsIdempotentElem] at hproj
  have hherm := isHermitian_coreEPProj A
  have hsq : ‖coreEPProj A‖ ^ 2 = ‖coreEPProj A‖ := by
    calc ‖coreEPProj A‖ ^ 2 = ‖(coreEPProj A)ᴴ * coreEPProj A‖ := by
          rw [sq, l2_opNorm_conjTranspose_mul_self]
      _ = ‖coreEPProj A * coreEPProj A‖ := by rw [hherm.eq]
      _ = ‖coreEPProj A‖ := by rw [hproj]
  nlinarith [norm_nonneg (coreEPProj A)]

/-- The zero-spectral projector of `0` is `1`. -/
@[simp, grind =] theorem coreEPProj_zero : coreEPProj (0 : Matrix n n 𝕜) = 1 := by
  simp [coreEPProj_def]

/-- The zero-spectral projector of `1` is `0`. -/
@[simp, grind =] theorem coreEPProj_one : coreEPProj (1 : Matrix n n 𝕜) = 0 := by
  simp [coreEPProj_def]

/-- For an invertible matrix `A`, `coreEPInverse A = ↑(hA.unit⁻¹)`. -/
theorem IsUnit.coreEPInverse_eq_inv {A : Matrix n n 𝕜} (hA : IsUnit A) :
    coreEPInverse A = (↑(hA.unit⁻¹) : Matrix n n 𝕜) := by
  set u := hA.unit
  have hu : (↑u : Matrix n n 𝕜) = A := hA.unit_spec
  rw [← hu]
  have hk0 : drazinIndex (↑u : Matrix n n 𝕜) = 0 := drazinIndex_eq_zero_iff_isUnit.mpr ⟨u, rfl⟩
  refine (isCoreEPInverseOf_iff_eq_coreEPInverse.mp ⟨?_, ?_, ?_⟩).symm
  · rw [hk0, zero_add, pow_one, pow_zero, Units.inv_mul]
  · rw [sq, ← Matrix.mul_assoc, Units.mul_inv, Matrix.one_mul]
  · rw [Units.mul_inv]; exact isHermitian_one

/-- For an invertible matrix `A`, `coreEPProj A = 0`. -/
theorem IsUnit.coreEPProj_eq_zero {A : Matrix n n 𝕜} (hA : IsUnit A) : coreEPProj A = 0 := by
  have hu : A * (↑(hA.unit⁻¹) : Matrix n n 𝕜) = 1 := by
    conv_lhs => arg 1; rw [← hA.unit_spec]
    exact Units.mul_inv hA.unit
  rw [coreEPProj_def, IsUnit.coreEPInverse_eq_inv hA, hu, sub_self]

/-- Unitary reindexing commutes with `coreEPProj`. -/
theorem map_coreEPProj_starAlgEquiv {m : Type*} [Fintype m] [DecidableEq m]
    (e : m ≃ n) (U : unitaryGroup n 𝕜) (M : Matrix m m 𝕜) :
    unitaryReindexStarAlgEquiv e U (coreEPProj M) =
      coreEPProj (unitaryReindexStarAlgEquiv e U M) := by
  rw [coreEPProj_def, coreEPProj_def, map_sub, map_one, map_mul, map_coreEPInverse_starAlgEquiv]

/-- `coreEPProj` commutes with simultaneous row/column reindexing along `e : m ≃ n`. -/
theorem coreEPProj_reindex {m : Type*} [Fintype m] [DecidableEq m]
    (e : m ≃ n) (M : Matrix m m 𝕜) :
    coreEPProj (M.reindex e e) = (coreEPProj M).reindex e e := by
  have hre : ∀ A : Matrix m m 𝕜,
      unitaryReindexStarAlgEquiv e (1 : unitaryGroup n 𝕜) A = A.reindex e e := fun A ↦ by
    rw [unitaryReindexStarAlgEquiv_apply]
    simp [Matrix.reindex_apply]
  rw [← hre M, ← hre (coreEPProj M), map_coreEPProj_starAlgEquiv]

/-- **Gao--Chen power identity**: `A * coreEPInverse A = A ^ m * coreEPInverse A ^ m` for every
`m ≥ 1`. -/
theorem mul_coreEPInverse_eq_pow_mul_pow (A : Matrix n n 𝕜) {m : ℕ} (hm : 1 ≤ m) :
    A * coreEPInverse A = A ^ m * coreEPInverse A ^ m :=
  (pow_mul_pow_eq_mul_of_mul_sq (isCoreEPInverseOf_coreEPInverse A).2.1 hm).symm

/-- **Gao--Chen bidual identity**:
`coreEPInverse (coreEPInverse A) = A ^ 2 * coreEPInverse A`. -/
theorem coreEPInverse_coreEPInverse (A : Matrix n n 𝕜) :
    coreEPInverse (coreEPInverse A) = A ^ 2 * coreEPInverse A := by
  obtain ⟨e, U, T, Tinv, S, N, hTTinv, hTinvT, _, hA_block, hX_block, _⟩ :=
    exists_unitary_coreEP_block A
  let φ := unitaryReindexStarAlgEquiv e U
  have hTinv_core : coreEPInverse Tinv = T :=
    (isCoreEPInverseOf_iff_eq_coreEPInverse.mp ⟨by
        have hk0 : drazinIndex Tinv = 0 :=
          drazinIndex_eq_zero_iff_isUnit.mpr ⟨⟨Tinv, T, hTinvT, hTTinv⟩, rfl⟩
        rw [hk0, zero_add, pow_one, pow_zero, hTTinv],
      by rw [sq, ← Matrix.mul_assoc, hTinvT, Matrix.one_mul],
      by rw [hTinvT]; exact isHermitian_one⟩).symm
  have hblock_eq :
      coreEPInverse (fromBlocks Tinv (0 : Matrix _ _ 𝕜) 0 0) =
        fromBlocks T S 0 N ^ 2 * fromBlocks Tinv 0 0 0 := by
    rw [coreEPInverse_fromBlocks_zero_bottom, hTinv_core, sq, fromBlocks_multiply,
      fromBlocks_multiply]
    ext a c; cases a <;> cases c <;> simp [Matrix.mul_assoc, hTTinv]
  have hmap := congrArg φ hblock_eq
  rw [map_coreEPInverse_starAlgEquiv, map_mul, map_pow] at hmap
  have hX : φ (fromBlocks Tinv 0 0 0) = coreEPInverse A := by
    rw [← hX_block, φ.apply_symm_apply]
  have hA : φ (fromBlocks T S 0 N) = A := by
    rw [← hA_block, φ.apply_symm_apply]
  rwa [hX, hA] at hmap

/-- **Gao--Chen tridual identity**:
`coreEPInverse (coreEPInverse (coreEPInverse A)) = coreEPInverse A`. -/
theorem coreEPInverse_coreEPInverse_coreEPInverse (A : Matrix n n 𝕜) :
    coreEPInverse (coreEPInverse (coreEPInverse A)) = coreEPInverse A := by
  obtain ⟨e, U, T, Tinv, _, _, hTTinv, hTinvT, _, _, hX_block, _⟩ :=
    exists_unitary_coreEP_block A
  let φ := unitaryReindexStarAlgEquiv e U
  have hTinv_core : coreEPInverse Tinv = T :=
    (isCoreEPInverseOf_iff_eq_coreEPInverse.mp ⟨by
        have hk0 : drazinIndex Tinv = 0 :=
          drazinIndex_eq_zero_iff_isUnit.mpr ⟨⟨Tinv, T, hTinvT, hTTinv⟩, rfl⟩
        rw [hk0, zero_add, pow_one, pow_zero, hTTinv],
      by rw [sq, ← Matrix.mul_assoc, hTinvT, Matrix.one_mul],
      by rw [hTinvT]; exact isHermitian_one⟩).symm
  have hT_core : coreEPInverse T = Tinv :=
    (isCoreEPInverseOf_iff_eq_coreEPInverse.mp ⟨by
        have hk0 : drazinIndex T = 0 :=
          drazinIndex_eq_zero_iff_isUnit.mpr ⟨⟨T, Tinv, hTTinv, hTinvT⟩, rfl⟩
        rw [hk0, zero_add, pow_one, pow_zero, hTinvT],
      by rw [sq, ← Matrix.mul_assoc, hTTinv, Matrix.one_mul],
      by rw [hTTinv]; exact isHermitian_one⟩).symm
  have hX : coreEPInverse A = φ (fromBlocks Tinv 0 0 0) := by
    rw [← hX_block, φ.apply_symm_apply]
  have hXX : coreEPInverse (coreEPInverse A) = φ (fromBlocks T 0 0 0) := by
    rw [hX, ← map_coreEPInverse_starAlgEquiv, coreEPInverse_fromBlocks_zero_bottom, hTinv_core]
  rw [hXX, ← map_coreEPInverse_starAlgEquiv, coreEPInverse_fromBlocks_zero_bottom, hT_core, ← hX]

/-- When `drazinIndex A ≤ 1`, `coreEPInverse A = StarRing.coreInverse A`. -/
theorem coreEPInverse_eq_coreInverse_of_drazinIndex_le_one {A : Matrix n n 𝕜}
    (hk : drazinIndex A ≤ 1) : coreEPInverse A = StarRing.coreInverse A :=
  ((isCoreInverseOf_iff_isCoreEPInverseOf_of_drazinIndex_le_one hk).mpr
    (isCoreEPInverseOf_coreEPInverse A)).eq_coreInverse

/-- For every square matrix `A : Matrix n n 𝕜`, `drazinIndex (coreEPInverse A) ≤ 1`. -/
theorem drazinIndex_coreEPInverse_le_one (A : Matrix n n 𝕜) :
    drazinIndex (coreEPInverse A) ≤ 1 := by
  obtain ⟨e, U, T, Tinv, _, _, hTTinv, hTinvT, _, _, hX_block, _⟩ :=
    exists_unitary_coreEP_block A
  let φ := unitaryReindexStarAlgEquiv e U
  have hX : coreEPInverse A = φ (fromBlocks Tinv 0 0 0) := by
    rw [← hX_block, φ.apply_symm_apply]
  rw [hX, drazinIndex_starAlgEquiv]
  have hkTinv : drazinIndex Tinv = 0 :=
    drazinIndex_eq_zero_iff_isUnit.mpr ⟨⟨Tinv, T, hTinvT, hTTinv⟩, rfl⟩
  exact le_trans (drazinIndex_fromBlocks_zero_bottom_le Tinv (0 : Matrix _ _ 𝕜))
    (by rw [hkTinv])

/-- **Gao--Chen bidual core inverse identity**:
`StarRing.coreInverse (coreEPInverse A) = A ^ 2 * coreEPInverse A`. -/
theorem coreInverse_coreEPInverse (A : Matrix n n 𝕜) :
    StarRing.coreInverse (coreEPInverse A) = A ^ 2 * coreEPInverse A := by
  rw [← coreEPInverse_eq_coreInverse_of_drazinIndex_le_one (drazinIndex_coreEPInverse_le_one A),
    coreEPInverse_coreEPInverse]

/-- For every group-invertible matrix `A` over an `RCLike` field `𝕜`, `StarRing.coreInverse A`
is its unique core inverse. -/
theorem isCoreInverseOf_coreInverse_of_isGroupInvertible {A : Matrix n n 𝕜}
    (hA : IsGroupInvertible A) : StarRing.IsCoreInverseOf A (StarRing.coreInverse A) := by
  have hk : drazinIndex A ≤ 1 := isGroupInvertible_iff_drazinIndex_le_one.mp hA
  rw [← coreEPInverse_eq_coreInverse_of_drazinIndex_le_one hk]
  exact (isCoreInverseOf_iff_isCoreEPInverseOf_of_drazinIndex_le_one hk).mpr
    (isCoreEPInverseOf_coreEPInverse A)

/-- Over an `RCLike` field `𝕜`, a square matrix `A` is core invertible if and only if it is group
invertible. -/
theorem isCoreInvertible_iff_isGroupInvertible {A : Matrix n n 𝕜} :
    StarRing.IsCoreInvertible A ↔ IsGroupInvertible A :=
  ⟨fun hA ↦ hA.isGroupInvertible,
   fun hA ↦ (isCoreInverseOf_coreInverse_of_isGroupInvertible hA).isCoreInvertible⟩

/-- For a group-invertible matrix `A`,
`X = StarRing.coreInverse A ↔ StarRing.IsCoreInverseOf A X`. -/
theorem eq_coreInverse_iff_of_isGroupInvertible {A X : Matrix n n 𝕜} (hA : IsGroupInvertible A) :
    X = StarRing.coreInverse A ↔ StarRing.IsCoreInverseOf A X :=
  ⟨fun h ↦ h ▸ isCoreInverseOf_coreInverse_of_isGroupInvertible hA,
   fun h ↦ h.eq_coreInverse⟩

end CoreEPIdentities

/-! ### 5. Concrete Index-`2` Matrix Witnesses -/

section CoreEPWitnesses

/-- The `2 × 2` nilpotent Jordan block `[[0, 1], [0, 0]]` over `ℂ` has Drazin index `2`,
Core-EP inverse `0`, and zero-spectral projector `1`. -/
theorem coreEPInverse_fin_two_nilpotent :
    coreEPInverse (Matrix.of fun i j : Fin 2 ↦ if i = 0 ∧ j = 1 then (1 : ℂ) else 0) = 0 := by
  set N : Matrix (Fin 2) (Fin 2) ℂ :=
    Matrix.of fun i j : Fin 2 ↦ if i = 0 ∧ j = 1 then 1 else 0
  have hN2 : N ^ 2 = 0 := by
    rw [sq]; ext i j; fin_cases i <;> fin_cases j <;> simp [N, Matrix.mul_apply]
  have hN1 : N ≠ 0 := by
    intro h0; have h := congrFun (congrFun h0 0) 1; simp [N] at h
  have hk : drazinIndex N = 2 := by
    have hle : drazinIndex N ≤ 2 :=
      (isDrazinInverseOf_iff.mpr ⟨Commute.zero_right N, by simp, by simp [hN2]⟩).drazinIndex_le
    have hgt : ¬ drazinIndex N ≤ 1 := by
      intro h1
      rcases isGroupInvertible_iff_drazinIndex_le_one.mpr h1 with ⟨D, hD⟩
      have hN_eq : N = D * N ^ 2 := by
        calc N = N ^ 1 * D * N := by rw [hD.pow_mul_self, pow_one]
          _ = D * N ^ 1 * N := by rw [pow_one, hD.commute.eq]
          _ = D * N ^ 2 := by rw [pow_one, sq, Matrix.mul_assoc]
      rw [hN2, Matrix.mul_zero] at hN_eq
      exact hN1 hN_eq
    omega
  refine (isCoreEPInverseOf_iff_eq_coreEPInverse.mp ⟨?_, ?_, ?_⟩).symm
  · rw [hk, hN2, Matrix.zero_mul]
  · simp
  · simp [isHermitian_zero]

/-- The zero-spectral projector of the `2 × 2` nilpotent Jordan block is `1`. -/
theorem coreEPProj_fin_two_nilpotent :
    coreEPProj (Matrix.of fun i j : Fin 2 ↦ if i = 0 ∧ j = 1 then (1 : ℂ) else 0) = 1 := by
  rw [coreEPProj_def, coreEPInverse_fin_two_nilpotent, Matrix.mul_zero, sub_zero]

/-- The `3 × 3` non-normal index-`2` matrix `[[1, 0, 1], [0, 0, 1], [0, 0, 0]]` over `ℂ`
has Core-EP inverse `[[1, 0, 0], [0, 0, 0], [0, 0, 0]]`. -/
private theorem coreEPInverse_fin_three_witness :
    coreEPInverse (Matrix.of fun i j : Fin 3 ↦
      if (i = 0 ∧ j = 0) ∨ (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 2) then (1 : ℂ) else 0) =
      Matrix.of fun i j : Fin 3 ↦ if i = 0 ∧ j = 0 then (1 : ℂ) else 0 := by
  set A : Matrix (Fin 3) (Fin 3) ℂ :=
    Matrix.of fun i j : Fin 3 ↦
      if (i = 0 ∧ j = 0) ∨ (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 2) then 1 else 0
  set X : Matrix (Fin 3) (Fin 3) ℂ :=
    Matrix.of fun i j : Fin 3 ↦ if i = 0 ∧ j = 0 then 1 else 0
  have hA2 : A ^ 2 = Matrix.of fun i j : Fin 3 ↦
      if (i = 0 ∧ j = 0) ∨ (i = 0 ∧ j = 2) then (1 : ℂ) else 0 := by
    rw [sq]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [A, Matrix.mul_apply, Fin.sum_univ_three]
  have hA3 : A ^ 3 = A ^ 2 := by
    rw [pow_succ, hA2]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [A, Matrix.mul_apply, Fin.sum_univ_three]
  have hk : drazinIndex A = 2 := by
    have hD2 : IsDrazinInverseOf A (A ^ 2) 2 := by
      refine isDrazinInverseOf_iff.mpr ⟨(Commute.refl A).pow_right 2, ?_, ?_⟩
      · calc A ^ 2 * A * A ^ 2 = (A ^ 2 * A) * (A * A) := by rw [sq]
          _ = A ^ 2 * (A * A) := by rw [← pow_succ, hA3]
          _ = (A ^ 2 * A) * A := by rw [Matrix.mul_assoc]
          _ = A ^ 2 := by rw [← pow_succ, hA3, ← pow_succ, hA3]
      · calc A ^ 2 * A ^ 2 * A = (A ^ 2 * A) * (A * A) := by rw [sq]; simp only [Matrix.mul_assoc]
          _ = A ^ 2 * (A * A) := by rw [← pow_succ, hA3]
          _ = (A ^ 2 * A) * A := by rw [Matrix.mul_assoc]
          _ = A ^ 2 := by rw [← pow_succ, hA3, ← pow_succ, hA3]
    have hle : drazinIndex A ≤ 2 := hD2.drazinIndex_le
    have hgt : ¬ drazinIndex A ≤ 1 := by
      intro h1
      have hgi : IsGroupInvertible A := isGroupInvertible_iff_drazinIndex_le_one.mpr h1
      rcases hgi with ⟨D, hD1⟩
      have hDeq : D = A ^ 2 := hD1.unique hD2
      have hA_eq : A = A * D * A := by
        have h := hD1.pow_mul_self
        rw [pow_one] at h
        exact h.symm
      rw [hDeq, ← pow_succ', hA3, ← pow_succ, hA3] at hA_eq
      have hent := congrFun (congrFun hA_eq 1) 2
      simp [A, hA2] at hent
    omega
  refine (isCoreEPInverseOf_iff_eq_coreEPInverse.mp ⟨?_, ?_, ?_⟩).symm
  · rw [hk, hA3, hA2]
    ext i j; fin_cases i <;> fin_cases j <;> simp [X, Matrix.mul_apply]
  · rw [sq]
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, X, Matrix.mul_apply]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [A, X, Matrix.mul_apply]

end CoreEPWitnesses

end PaperLib.Matrix
