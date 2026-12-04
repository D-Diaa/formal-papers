module

public import Mathlib.Data.PNat.Interval
public import Mathlib.Topology.Compactification.OnePoint.Basic
public import PaperLib.Algebra.Star.VeryProper
public import PaperLib.Analysis.CStarAlgebra.FellIdeal.Basic
public import PaperLib.Analysis.OperatorAlgebraClassification.SimplePurelyInfinite

import PaperLib.Algebra.Star.Structure

/-!
# AF $C^*$-Algebras, Finite-Dimensional Simple-Summand Decompositions, and Ideal Classification

This module develops the finite-dimensional and approximately finite-dimensional (AF) ideal
theory of complex $C^*$-algebras:

1. **Very properness and Davidson Theorem III.1.1**: every (possibly non-unital) complex
   $C^*$-algebra is very proper (`PaperLib.CStarAlgebra.isVeryProperStar_of_nonUnitalCStarAlgebra`),
   and every finite-dimensional unital complex $C^*$-algebra is $*$-isomorphic to a finite product
   of complex matrix algebras (`PaperLib.CStarAlgebra.exists_starAlgEquiv_multiMatrixCStar`, with
   positive block count in the nontrivial case and a single matrix factor in the simple case).
2. **Simple-summand decompositions (`PaperLib.CStarAlgebra.IsSimpleSummandDecomp`)**: finite
   internal direct sums of simple closed two-sided ideals, central orthogonal projection units, and
   exact ideal lattice classification as finite suprema of simple summands.
3. **AF inductive sequences (`PaperLib.CStarAlgebra.IsAFInductiveSeq`,
   `PaperLib.CStarAlgebra.IsAFAlgebra`)**: Davidson Lemma III.4.1
   (`PaperLib.CStarAlgebra.ClosedTwoSidedIdeal.coe_eq_closure_iUnion_inter`, proved via the
   isometric first $*$-isomorphism theorem on `A ⧸ I`) and the repaired index-set classification
   of Davidson Theorem III.4.2 (`PaperLib.CStarAlgebra.ClosedTwoSidedIdeal.idealSummandIndices` and
   `PaperLib.CStarAlgebra.ClosedTwoSidedIdeal.eq_iff_forall_idealSummandIndices`).
4. **Concrete AF witnesses**: every finite-dimensional unital $C^*$-algebra is AF (in particular
   $\mathrm{M}_2(\mathbb{C})$), and $C(\mathbb{N} \cup \{\infty\}, \mathrm{M}_2(\mathbb{C}))$
   provides an infinite-dimensional noncommutative AF $C^*$-algebra witness.
All results are proved within standard Lean axioms.

## Main definitions

- `PaperLib.CStarAlgebra.ClosedTwoSidedIdeal.instSMulMemClass`,
  `PaperLib.CStarAlgebra.ClosedTwoSidedIdeal.instStarMemClass`,
  `PaperLib.CStarAlgebra.ClosedTwoSidedIdeal.isClosed_coe`: complex scalar closure, involution
  closure, and norm-closed carrier instances for `PaperLib.CStarAlgebra.ClosedTwoSidedIdeal`.
- `PaperLib.CStarAlgebra.IsSimpleSummandDecomp`: finite internal direct sum decompositions into
  simple closed two-sided ideals.
- `PaperLib.CStarAlgebra.IsAFInductiveSeq`, `PaperLib.CStarAlgebra.IsAFAlgebra`: AF inductive
  sequences of finite-dimensional unital $*$-subalgebras and approximately finite-dimensional
  unital $C^*$-algebras.
- `PaperLib.CStarAlgebra.ClosedTwoSidedIdeal.idealSummandIndices`: stage-$n$ simple-summand
  index sets $\mathring{n}(I)$ of a closed two-sided ideal.
- `PaperLib.CStarAlgebra.onePointMatrixAFSeq`: explicit finite-dimensional stage $*$-subalgebras
  inside $C(\mathbb{N} \cup \{\infty\}, \mathrm{M}_2(\mathbb{C}))$.

## Main results

- `PaperLib.CStarAlgebra.isVeryProperStar_of_nonUnitalCStarAlgebra`,
  `PaperLib.CStarAlgebra.exists_starAlgEquiv_multiMatrixCStar`,
  `PaperLib.CStarAlgebra.exists_starAlgEquiv_multiMatrixCStar_of_nontrivial`,
  `PaperLib.CStarAlgebra.exists_starAlgEquiv_cstarMatrix_of_isSimple`: very properness and
  Davidson Theorem III.1.1 for finite-dimensional unital complex $C^*$-algebras.
- `PaperLib.CStarAlgebra.isSimpleSummandDecomp_def`,
  `PaperLib.CStarAlgebra.isSimpleSummandDecomp_iff`,
  `PaperLib.CStarAlgebra.IsSimpleSummandDecomp.mul_eq_zero`,
  `PaperLib.CStarAlgebra.IsSimpleSummandDecomp.exists_unit_decomp`,
  `PaperLib.CStarAlgebra.IsSimpleSummandDecomp.le_or_disjoint`,
  `PaperLib.CStarAlgebra.IsSimpleSummandDecomp.ideal_eq_iSup`,
  `PaperLib.CStarAlgebra.IsSimpleSummandDecomp.isInternal_ideal`,
  `PaperLib.CStarAlgebra.IsSimpleSummandDecomp.ideal_ext_iff`,
  `PaperLib.CStarAlgebra.exists_isSimpleSummandDecomp`,
  `PaperLib.CStarAlgebra.isSimpleSummandDecomp_pi_complex`: simple-summand ideal lattice
  classification, central orthogonal projections, existence, and commutative `Fin r → ℂ` case.
- `PaperLib.CStarAlgebra.isAFInductiveSeq_def`,
  `PaperLib.CStarAlgebra.isAFInductiveSeq_iff`,
  `PaperLib.CStarAlgebra.IsAFInductiveSeq.isClosed`,
  `PaperLib.CStarAlgebra.isAFAlgebra_def`,
  `PaperLib.CStarAlgebra.isAFAlgebra_iff`,
  `PaperLib.StarAlgEquiv.isAFAlgebra_iff`: AF sequence closedness and $*$-isomorphism invariance.
- `PaperLib.CStarAlgebra.ClosedTwoSidedIdeal.coe_eq_closure_iUnion_inter`,
  `PaperLib.CStarAlgebra.ClosedTwoSidedIdeal.eq_iSup_closedIdealSpan_inter`,
  `PaperLib.CStarAlgebra.ClosedTwoSidedIdeal.eq_of_forall_inter_eq`,
  `PaperLib.CStarAlgebra.ClosedTwoSidedIdeal.exists_inter_ne_of_ne`: Davidson Lemma III.4.1 and
  stage-intersection ideal separation.
- `PaperLib.CStarAlgebra.ClosedTwoSidedIdeal.idealSummandIndices_def`,
  `PaperLib.CStarAlgebra.ClosedTwoSidedIdeal.mem_idealSummandIndices`,
  `PaperLib.CStarAlgebra.ClosedTwoSidedIdeal.idealSummandIndices_subset_Icc`,
  `PaperLib.CStarAlgebra.ClosedTwoSidedIdeal.card_idealSummandIndices_le`,
  `PaperLib.CStarAlgebra.ClosedTwoSidedIdeal.comapStarSubalgebra_eq_iSup_of_isSimpleSummandDecomp`,
  `PaperLib.CStarAlgebra.ClosedTwoSidedIdeal.eq_iff_forall_idealSummandIndices`: Davidson
  Theorem III.4.2 stage summand index classification.
- `PaperLib.CStarAlgebra.isAFAlgebra_of_finiteDimensional`,
  `PaperLib.CStarAlgebra.isAFAlgebra_cstarMatrix_two`,
  `PaperLib.CStarAlgebra.onePointMatrixAFSeq_def`,
  `PaperLib.CStarAlgebra.mem_onePointMatrixAFSeq`,
  `PaperLib.CStarAlgebra.isAFInductiveSeq_onePointMatrixAFSeq`,
  `PaperLib.CStarAlgebra.isAFAlgebra_continuousMap_onePoint_nat_cstarMatrix_two`,
  `PaperLib.CStarAlgebra.not_finiteDimensional_continuousMap_onePoint_nat_cstarMatrix_two`,
  `PaperLib.CStarAlgebra.not_comm_continuousMap_onePoint_nat_cstarMatrix_two`: finite-dimensional
  and infinite-dimensional noncommutative AF $C^*$-algebra witnesses.

## References

- O. Bratteli, *Inductive limits of finite dimensional $C^*$-algebras*, Transactions of the
  American Mathematical Society **171** (1972), 195–234 (`DOI: 10.2307/1996380`).
- J. B. Conway, *A Course in Functional Analysis*, Graduate Texts in Mathematics, vol. 96,
  Springer, New York, 1985 (2nd ed., 1990) (`DOI: 10.1007/978-1-4757-3828-5`).
- K. R. Davidson, *$C^*$-Algebras by Example*, Fields Institute Monographs, vol. 6,
  American Mathematical Society, Providence, RI, 1996 (`DOI: 10.1090/fim/006`), Chapter III
  (Theorems III.1.1, III.4.2, Lemma III.4.1).
- J. M. G. Fell, *The structure of algebras of operator fields*, Acta Mathematica **106** (1961),
  no. 3–4, 233–280 (`DOI: 10.1007/bf02545788`).
- P. S. Muhly and B. Solel, *Tensor algebras, induced representations, and the Wold decomposition*,
  Canadian Journal of Mathematics **51** (1999), no. 4, 850–880 (`DOI: 10.4153/cjm-1999-037-8`).
-/

public section

open Filter Topology
open scoped CStarAlgebra ComplexOrder DirectSum OnePoint

namespace PaperLib

namespace CStarAlgebra

open _root_.CStarAlgebra

/-! ### Section 1: Very Properness and Finite-Dimensional Structure (Davidson Theorem III.1.1) -/

section VeryProperAndStructure

/-- Every (possibly non-unital) complex $C^*$-algebra is very proper (`IsVeryProperStar`):
if $\sum_{i=1}^n a_i^* a_i = 0$, then every term $a_i$ vanishes. -/
theorem isVeryProperStar_of_nonUnitalCStarAlgebra (A : Type*) [NonUnitalCStarAlgebra A] :
    IsVeryProperStar A := by
  let _ : PartialOrder A := _root_.CStarAlgebra.spectralOrder A
  have _ : StarOrderedRing A := _root_.CStarAlgebra.spectralOrderedRing A
  refine ⟨fun {n} a ha i ↦ ?_⟩
  have hi_le : star (a i) * a i ≤ ∑ k : Fin n, star (a k) * a k :=
    Finset.single_le_sum (fun k _ ↦ star_mul_self_nonneg (a k)) (Finset.mem_univ i)
  rw [ha] at hi_le
  exact star_mul_self_eq_zero.mp (le_antisymm hi_le (star_mul_self_nonneg (a i)))

private noncomputable def piMatrixEquivMultiMatrixCStar {ℓ : ℕ} (d : Fin ℓ → ℕ) :
    (∀ k : Fin ℓ, Matrix (Fin (d k)) (Fin (d k)) ℂ) ≃⋆ₐ[ℂ] CStarMatrix.MultiMatrixCStar d where
  toFun f k := CStarMatrix.ofMatrixStarAlgEquiv (f k)
  invFun g k := CStarMatrix.ofMatrixStarAlgEquiv.symm (g k)
  left_inv f := funext fun k ↦ CStarMatrix.ofMatrixStarAlgEquiv.symm_apply_apply (f k)
  right_inv g := funext fun k ↦ CStarMatrix.ofMatrixStarAlgEquiv.apply_symm_apply (g k)
  map_mul' f g := funext fun k ↦ map_mul CStarMatrix.ofMatrixStarAlgEquiv (f k) (g k)
  map_add' f g := funext fun k ↦ map_add CStarMatrix.ofMatrixStarAlgEquiv (f k) (g k)
  map_smul' c f := funext fun k ↦ map_smul CStarMatrix.ofMatrixStarAlgEquiv c (f k)
  map_star' f := funext fun k ↦ map_star CStarMatrix.ofMatrixStarAlgEquiv (f k)

/-- **Davidson Theorem III.1.1 (multi-matrix form):** every finite-dimensional unital complex
$C^*$-algebra `K` is $*$-isomorphic to a finite product `CStarMatrix.MultiMatrixCStar d` of complex
matrix algebras of positive sizes `d k > 0`. -/
theorem exists_starAlgEquiv_multiMatrixCStar (K : Type*) [CStarAlgebra K]
    [FiniteDimensional ℂ K] :
    ∃ (ℓ : ℕ) (d : Fin ℓ → ℕ), (∀ k, 0 < d k) ∧
      Nonempty (K ≃⋆ₐ[ℂ] CStarMatrix.MultiMatrixCStar d) := by
  have _ : IsVeryProperStar K := isVeryProperStar_of_nonUnitalCStarAlgebra K
  obtain ⟨ℓ, d, hd, ⟨π⟩⟩ := StarAlgebra.exists_starAlgEquiv_pi_matrix_complex K
  exact ⟨ℓ, d, hd, ⟨π.trans (piMatrixEquivMultiMatrixCStar d)⟩⟩

/-- **Davidson Theorem III.1.1 (nontrivial case):** when `[Nontrivial K]`, the number of matrix
blocks `ℓ` in `exists_starAlgEquiv_multiMatrixCStar` is positive (`0 < ℓ`). -/
theorem exists_starAlgEquiv_multiMatrixCStar_of_nontrivial (K : Type*) [CStarAlgebra K]
    [FiniteDimensional ℂ K] [Nontrivial K] :
    ∃ (ℓ : ℕ) (d : Fin ℓ → ℕ), 0 < ℓ ∧ (∀ k, 0 < d k) ∧
      Nonempty (K ≃⋆ₐ[ℂ] CStarMatrix.MultiMatrixCStar d) := by
  obtain ⟨ℓ, d, hd, ⟨e⟩⟩ := exists_starAlgEquiv_multiMatrixCStar K
  have hℓ : 0 < ℓ := by
    by_contra h0
    have hℓ0 : ℓ = 0 := Nat.eq_zero_of_not_pos h0
    subst hℓ0
    have : Subsingleton (CStarMatrix.MultiMatrixCStar d) :=
      ⟨fun f g ↦ funext fun k ↦ Fin.elim0 k⟩
    exact not_subsingleton_iff_nontrivial.mpr (e.toEquiv.nontrivial_congr.mp inferInstance) this
  exact ⟨ℓ, d, hℓ, hd, ⟨e⟩⟩

/-- **Simple finite-dimensional classification:** every finite-dimensional simple unital complex
$C^*$-algebra `K` is $*$-isomorphic to a single matrix algebra `CStarMatrix (Fin d) (Fin d) ℂ`
with `0 < d`. -/
theorem exists_starAlgEquiv_cstarMatrix_of_isSimple (K : Type*) [CStarAlgebra K]
    [FiniteDimensional ℂ K] (hK : IsSimpleCStarAlgebra K) :
    ∃ d : ℕ, 0 < d ∧ Nonempty (K ≃⋆ₐ[ℂ] CStarMatrix (Fin d) (Fin d) ℂ) := by
  have _ : Nontrivial K := hK.1
  obtain ⟨ℓ, d, hℓ, hd, ⟨e⟩⟩ := exists_starAlgEquiv_multiMatrixCStar_of_nontrivial K
  have hS : IsSimpleCStarAlgebra (CStarMatrix.MultiMatrixCStar d) :=
    e.isSimpleCStarAlgebra_iff.mp hK
  have hℓ1 : ℓ = 1 := by
    by_contra hne
    have hge : 2 ≤ ℓ := by omega
    let i₀ : Fin ℓ := ⟨0, hℓ⟩
    let i₁ : Fin ℓ := ⟨1, hge⟩
    have hi : i₀ ≠ i₁ := fun h ↦ zero_ne_one (congrArg Fin.val h)
    let ev : CStarMatrix.MultiMatrixCStar d →⋆ₙₐ[ℂ]
        CStarMatrix (Fin (d i₀)) (Fin (d i₀)) ℂ :=
      { toFun := fun f ↦ f i₀
        map_smul' := fun _ _ ↦ rfl
        map_zero' := rfl
        map_add' := fun _ _ ↦ rfl
        map_mul' := fun _ _ ↦ rfl
        map_star' := fun _ ↦ rfl }
    let I : TwoSidedIdeal (CStarMatrix.MultiMatrixCStar d) := TwoSidedIdeal.ker ev
    rcases hS.2 I (NonUnitalStarAlgHom.isClosed_ker ev) with hbot | htop
    · let u₁ : CStarMatrix.MultiMatrixCStar d :=
        Pi.single i₁ (1 : CStarMatrix (Fin (d i₁)) (Fin (d i₁)) ℂ)
      have hmem : u₁ ∈ I := by
        rw [TwoSidedIdeal.mem_ker]
        exact Pi.single_eq_of_ne hi (1 : CStarMatrix (Fin (d i₁)) (Fin (d i₁)) ℂ)
      rw [hbot, TwoSidedIdeal.mem_bot] at hmem
      have h10 := congrArg (fun M : CStarMatrix (Fin (d i₁)) (Fin (d i₁)) ℂ ↦
        M ⟨0, hd i₁⟩ ⟨0, hd i₁⟩) (congrFun hmem i₁)
      simp [u₁] at h10
    · let u₀ : CStarMatrix.MultiMatrixCStar d :=
        Pi.single i₀ (1 : CStarMatrix (Fin (d i₀)) (Fin (d i₀)) ℂ)
      have hmem : u₀ ∈ I := by rw [htop]; trivial
      rw [TwoSidedIdeal.mem_ker] at hmem
      change u₀ i₀ = 0 at hmem
      have h10 := congrArg (fun M : CStarMatrix (Fin (d i₀)) (Fin (d i₀)) ℂ ↦
        M ⟨0, hd i₀⟩ ⟨0, hd i₀⟩) hmem
      simp [u₀] at h10
  subst hℓ1
  let e1 : CStarMatrix.MultiMatrixCStar d ≃⋆ₐ[ℂ] CStarMatrix (Fin (d 0)) (Fin (d 0)) ℂ :=
    { toFun := fun f ↦ f 0
      invFun := fun M k ↦ (Fin.eq_zero k).symm ▸ M
      left_inv := fun f ↦ funext fun k ↦ by
        have hk : k = 0 := Fin.eq_zero k
        cases hk
        rfl
      right_inv := fun M ↦ rfl
      map_mul' := fun _ _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      map_star' := fun _ ↦ rfl }
  exact ⟨d 0, hd 0, ⟨e.trans e1⟩⟩

end VeryProperAndStructure

/-! ### Section 2: `ClosedTwoSidedIdeal` Subalgebra Instances & Simple-Summand Decompositions -/

namespace ClosedTwoSidedIdeal

section SubalgebraInstances

variable {A : Type*} [NonUnitalCStarAlgebra A]

/-- Complex scalar closure class for `ClosedTwoSidedIdeal A`. -/
instance instSMulMemClass : SMulMemClass (ClosedTwoSidedIdeal A) ℂ A where
  smul_mem {I} c _ ha := I.smul_mem c ha

/-- Involution closure class for `ClosedTwoSidedIdeal A`. -/
instance instStarMemClass : StarMemClass (ClosedTwoSidedIdeal A) A where
  star_mem {I} _ ha := I.star_mem ha

/-- Every `ClosedTwoSidedIdeal A` has norm-closed carrier in `A`. -/
instance isClosed_coe (I : ClosedTwoSidedIdeal A) : IsClosed (I : Set A) := I.isClosed'

end SubalgebraInstances

end ClosedTwoSidedIdeal

section SimpleSummandDecomp

/-- A finite family `S : ι → ClosedTwoSidedIdeal K` is a *simple-summand decomposition* of a
unital $C^*$-algebra `K` if each `S k` is a simple non-unital $C^*$-algebra and `K` decomposes
as the internal direct sum of the underlying subspaces `(S k).toTwoSidedIdeal.toSubmodule`. -/
@[expose] def IsSimpleSummandDecomp {K : Type*} [CStarAlgebra K] {ι : Type*}
    (S : ι → ClosedTwoSidedIdeal K) : Prop :=
  (∀ k, IsSimpleCStarAlgebra (S k)) ∧
    let _ := Classical.decEq ι
    DirectSum.IsInternal (fun k ↦ (S k).toTwoSidedIdeal.toSubmodule)

/-- Definitional equality for `PaperLib.CStarAlgebra.IsSimpleSummandDecomp`. -/
theorem isSimpleSummandDecomp_def {K : Type*} [CStarAlgebra K] {ι : Type*}
    (S : ι → ClosedTwoSidedIdeal K) :
    IsSimpleSummandDecomp S =
      ((∀ k, IsSimpleCStarAlgebra (S k)) ∧
        let _ := Classical.decEq ι
        DirectSum.IsInternal (fun k ↦ (S k).toTwoSidedIdeal.toSubmodule)) :=
  rfl

/-- Characterization of `PaperLib.CStarAlgebra.IsSimpleSummandDecomp`. -/
@[grind =]
theorem isSimpleSummandDecomp_iff {K : Type*} [CStarAlgebra K] {ι : Type*}
    (S : ι → ClosedTwoSidedIdeal K) :
    IsSimpleSummandDecomp S ↔
      (∀ k, IsSimpleCStarAlgebra (S k)) ∧
        let _ := Classical.decEq ι
        DirectSum.IsInternal (fun k ↦ (S k).toTwoSidedIdeal.toSubmodule) :=
  Iff.rfl

namespace IsSimpleSummandDecomp

section Operations

variable {K : Type*} [CStarAlgebra K] {ι : Type*} {S : ι → ClosedTwoSidedIdeal K}

/-- Elements belonging to distinct simple summands of a simple-summand decomposition multiply
to zero. -/
theorem mul_eq_zero (hS : IsSimpleSummandDecomp S) {k₁ k₂ : ι} (hk : k₁ ≠ k₂)
    {x y : K} (hx : x ∈ S k₁) (hy : y ∈ S k₂) : x * y = 0 := by
  classical
  have hdisj : Disjoint (S k₁).toTwoSidedIdeal.toSubmodule (S k₂).toTwoSidedIdeal.toSubmodule :=
    hS.2.submodule_iSupIndep.pairwiseDisjoint hk
  have hxy : x * y ∈ (S k₁).toTwoSidedIdeal.toSubmodule ⊓ (S k₂).toTwoSidedIdeal.toSubmodule :=
    ⟨(S k₁).mul_mem_right y hx, (S k₂).mul_mem_left x hy⟩
  rw [hdisj.eq_bot] at hxy
  exact hxy

/-- Every simple-summand decomposition `S` admits a central orthogonal family of $*$-projections
`e : ι → K` summing to `1` such that `S k = closedIdealSpan {e k}`, `S k ≤ I ↔ e k ∈ I`, and
`x ∈ S k ↔ x * e k = x`. -/
theorem exists_unit_decomp [Fintype ι] (hS : IsSimpleSummandDecomp S) :
    ∃ e : ι → K,
      (∑ k, e k = 1) ∧
      (∀ k, e k ∈ S k) ∧
      (∀ k, IsStarProjection (e k)) ∧
      (∀ k (x : K), e k * x = x * e k) ∧
      (∀ k₁ k₂, k₁ ≠ k₂ → e k₁ * e k₂ = 0) ∧
      (∀ k, S k = ClosedTwoSidedIdeal.closedIdealSpan {e k}) ∧
      (∀ k (I : ClosedTwoSidedIdeal K), S k ≤ I ↔ e k ∈ I) ∧
      (∀ k (x : K), x ∈ S k ↔ x * e k = x) := by
  classical
  let M : ι → Submodule ℂ K := fun k ↦ (S k).toTwoSidedIdeal.toSubmodule
  let equiv : (⨁ k, M k) ≃ₗ[ℂ] K := LinearEquiv.ofBijective (DirectSum.coeLinearMap M) hS.2
  let d : ⨁ k, M k := equiv.symm 1
  let e : ι → K := fun k ↦ (d k : K)
  have he_mem (k : ι) : e k ∈ S k := (d k).2
  have he_sum : ∑ k : ι, e k = 1 := by
    have hd : ∑ k : ι, DirectSum.of (fun j ↦ M j) k (d k) = d := DirectSum.sum_univ_of d
    have h1 : DirectSum.coeAddMonoidHom M (∑ k : ι, DirectSum.of (fun j ↦ M j) k (d k)) = 1 := by
      rw [hd]
      exact equiv.apply_symm_apply 1
    rw [map_sum] at h1
    simpa [e] using h1
  have he_orth (k₁ k₂ : ι) (hk : k₁ ≠ k₂) : e k₁ * e k₂ = 0 :=
    hS.mul_eq_zero hk (he_mem k₁) (he_mem k₂)
  have hmul_mem_left {k : ι} {x : K} (hx : x ∈ S k) : e k * x = x := by
    calc e k * x = ∑ j : ι, e j * x := by
          rw [Finset.sum_eq_single k]
          · intro j _ hj; exact hS.mul_eq_zero hj (he_mem j) hx
          · intro hk; exact absurd (Finset.mem_univ k) hk
      _ = (∑ j : ι, e j) * x := (Finset.sum_mul Finset.univ e x).symm
      _ = x := by rw [he_sum, one_mul]
  have hmul_mem_right {k : ι} {x : K} (hx : x ∈ S k) : x * e k = x := by
    calc x * e k = ∑ j : ι, x * e j := by
          rw [Finset.sum_eq_single k]
          · intro j _ hj; exact hS.mul_eq_zero hj.symm hx (he_mem j)
          · intro hk; exact absurd (Finset.mem_univ k) hk
      _ = x * ∑ j : ι, e j := (Finset.mul_sum Finset.univ e x).symm
      _ = x := by rw [he_sum, mul_one]
  have he_comm (k : ι) (x : K) : e k * x = x * e k := by
    have h1 : (e k * x) * e k = e k * x := hmul_mem_right ((S k).mul_mem_right x (he_mem k))
    have h2 : e k * (x * e k) = x * e k := hmul_mem_left ((S k).mul_mem_left x (he_mem k))
    rw [← h1, mul_assoc, h2]
  have he_proj (k : ι) : IsStarProjection (e k) := by
    refine ⟨hmul_mem_right (he_mem k), ?_⟩
    have h1 : e k * star (e k) = star (e k) := hmul_mem_left ((S k).star_mem (he_mem k))
    have h2 : e k * star (e k) = e k := by
      simpa [star_mul, star_star, he_comm k (star (e k))] using congrArg star h1
    exact h1.symm.trans h2
  have hS_span (k : ι) : S k = ClosedTwoSidedIdeal.closedIdealSpan {e k} := by
    refine le_antisymm (fun x hx ↦ ?_)
      (ClosedTwoSidedIdeal.closedIdealSpan_le_iff.mpr (Set.singleton_subset_iff.mpr (he_mem k)))
    rw [← hmul_mem_right hx]
    exact (ClosedTwoSidedIdeal.closedIdealSpan {e k}).mul_mem_left x
      (ClosedTwoSidedIdeal.subset_closedIdealSpan _ rfl)
  have hle_iff (k : ι) (I : ClosedTwoSidedIdeal K) : S k ≤ I ↔ e k ∈ I :=
    ⟨fun h ↦ h (he_mem k), fun h ↦ by
      rw [hS_span k]
      exact ClosedTwoSidedIdeal.closedIdealSpan_le_iff.mpr (Set.singleton_subset_iff.mpr h)⟩
  have hmem_iff (k : ι) (x : K) : x ∈ S k ↔ x * e k = x :=
    ⟨hmul_mem_right, fun h ↦ h ▸ (S k).mul_mem_left x (he_mem k)⟩
  exact ⟨e, he_sum, he_mem, he_proj, he_comm, he_orth, hS_span, hle_iff, hmem_iff⟩

/-- For any closed two-sided ideal `I` and simple summand `S k`, either `S k ≤ I` or
`I ⊓ S k = ⊥`. -/
theorem le_or_disjoint (hS : IsSimpleSummandDecomp S) (I : ClosedTwoSidedIdeal K) (k : ι) :
    S k ≤ I ∨ I ⊓ S k = ⊥ := by
  let inc : S k →⋆ₙₐ[ℂ] K :=
    { toFun := Subtype.val
      map_smul' := fun _ _ ↦ rfl
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl
      map_star' := fun _ ↦ rfl }
  let J := I.comap inc
  rcases (hS.1 k).2 J.toTwoSidedIdeal J.isClosed' with hbot | htop
  · right
    refine eq_bot_iff.mpr fun x ⟨hxI, hxS⟩ ↦ ?_
    have hmem : (⟨x, hxS⟩ : S k) ∈ J.toTwoSidedIdeal := (ClosedTwoSidedIdeal.mem_comap inc).mpr hxI
    rw [hbot, TwoSidedIdeal.mem_bot] at hmem
    exact congrArg Subtype.val hmem
  · left
    intro x hxS
    have hmem : (⟨x, hxS⟩ : S k) ∈ J.toTwoSidedIdeal := by rw [htop]; trivial
    exact (ClosedTwoSidedIdeal.mem_comap inc).mp hmem

/-- Every closed two-sided ideal `I` of `K` equals the supremum of the simple summands `S k`
contained in `I`. -/
theorem ideal_eq_iSup [Fintype ι] (hS : IsSimpleSummandDecomp S) (I : ClosedTwoSidedIdeal K) :
    let _ := Classical.decPred fun k ↦ S k ≤ I
    I = ⨆ k ∈ Finset.univ.filter (fun k ↦ S k ≤ I), S k := by
  classical
  obtain ⟨e, he_sum, he_mem, _, _, _, _, _, _⟩ := hS.exists_unit_decomp
  refine le_antisymm (fun x hxI ↦ ?_) (iSup₂_le fun k hk ↦ (Finset.mem_filter.mp hk).2)
  let J : ClosedTwoSidedIdeal K := ⨆ k ∈ Finset.univ.filter (fun k ↦ S k ≤ I), S k
  have hterm (k : ι) : x * e k ∈ J := by
    rcases hS.le_or_disjoint I k with hle | hdisj
    · have hkF : k ∈ Finset.univ.filter (fun k ↦ S k ≤ I) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ k, hle⟩
      exact (le_biSup S hkF : S k ≤ J) ((S k).mul_mem_left x (he_mem k))
    · have hmem : x * e k ∈ I ⊓ S k :=
        ⟨I.mul_mem_right (e k) hxI, (S k).mul_mem_left x (he_mem k)⟩
      rw [hdisj] at hmem
      exact (ClosedTwoSidedIdeal.mem_bot.mp hmem).symm ▸ J.toTwoSidedIdeal.zero_mem
  have hx_eq : x = ∑ k : ι, x * e k := by
    rw [← Finset.mul_sum, he_sum, mul_one]
  rw [hx_eq]
  exact sum_mem fun k _ ↦ hterm k

/-- Every closed two-sided ideal `I` of `K` decomposes as an internal direct sum over the
contained simple summands `{k : ι // S k ≤ I}`. -/
theorem isInternal_ideal [Finite ι] (hS : IsSimpleSummandDecomp S) (I : ClosedTwoSidedIdeal K) :
    let _ := Classical.decEq {k : ι // S k ≤ I}
    DirectSum.IsInternal fun k : {k : ι // S k ≤ I} ↦
      (S k.1).toTwoSidedIdeal.toSubmodule.comap I.toTwoSidedIdeal.toSubmodule.subtype := by
  let _ := Fintype.ofFinite ι
  let _ := Classical.decEq {k : ι // S k ≤ I}
  let _ := Classical.decPred fun k : ι ↦ S k ≤ I
  obtain ⟨e, he_sum, he_mem, _, _, _, _, _, hmem_iff⟩ := hS.exists_unit_decomp
  let M : {k : ι // S k ≤ I} → Submodule ℂ I.toTwoSidedIdeal.toSubmodule := fun k ↦
    (S k.1).toTwoSidedIdeal.toSubmodule.comap I.toTwoSidedIdeal.toSubmodule.subtype
  constructor
  · intro z₁ z₂ hz
    let z : ⨁ k, M k := z₁ - z₂
    have hz0 : DirectSum.coeAddMonoidHom M z = 0 := by
      dsimp [z]; rw [map_sub]; exact sub_eq_zero.mpr hz
    have hz_eq : z = 0 := by
      ext j
      rw [DirectSum.zero_apply]
      have hsum_val : ∑ k : {k : ι // S k ≤ I}, ((z k : _) : K) = 0 := by
        have h1 : DirectSum.coeAddMonoidHom M z =
            ∑ k : {k : ι // S k ≤ I}, (z k : I.toTwoSidedIdeal.toSubmodule) := by
          have hd : ∑ k : {k : ι // S k ≤ I}, DirectSum.of (fun i ↦ M i) k (z k) = z :=
            DirectSum.sum_univ_of z
          conv_lhs => rw [← hd, map_sum]
          simp
        have h2 := congrArg (fun u : I.toTwoSidedIdeal.toSubmodule ↦ (u : K)) (h1.symm.trans hz0)
        simpa using h2
      have hmul := congrArg (· * e j.1) hsum_val
      rw [Finset.sum_mul, zero_mul, Finset.sum_eq_single j] at hmul
      · have hjS : ((z j : _) : K) ∈ S j.1 := (z j).2
        rw [(hmem_iff j.1 _).mp hjS] at hmul
        simpa using hmul
      · intro k _ hkj
        have hne : k.1 ≠ j.1 := fun h ↦ hkj (Subtype.ext h)
        exact hS.mul_eq_zero hne (z k).2 (he_mem j.1)
      · intro hj; exact absurd (Finset.mem_univ j) hj
    exact sub_eq_zero.mp hz_eq
  · rintro ⟨x, hxI⟩
    have hx_eq : x = ∑ k : ι, x * e k := by rw [← Finset.mul_sum, he_sum, mul_one]
    have hzero (j : ι) (hj : ¬ S j ≤ I) : x * e j = 0 := by
      rcases hS.le_or_disjoint I j with hle | hdisj
      · exact absurd hle hj
      · have hmem : x * e j ∈ I ⊓ S j :=
          ⟨I.mul_mem_right (e j) hxI, (S j).mul_mem_left x (he_mem j)⟩
        rw [hdisj] at hmem
        exact ClosedTwoSidedIdeal.mem_bot.mp hmem
    let z : ⨁ k : {k : ι // S k ≤ I}, M k :=
      ∑ k : {k : ι // S k ≤ I},
        DirectSum.of (fun i ↦ M i) k
          ⟨⟨x * e k.1, I.mul_mem_right (e k.1) hxI⟩, (S k.1).mul_mem_left x (he_mem k.1)⟩
    refine ⟨z, Subtype.ext ?_⟩
    have hcoe : ((DirectSum.coeAddMonoidHom M z : I.toTwoSidedIdeal.toSubmodule) : K) =
        ∑ k : {k : ι // S k ≤ I}, x * e k.1 := by
      dsimp [z]; rw [map_sum]; simp
    change ((DirectSum.coeAddMonoidHom M z : I.toTwoSidedIdeal.toSubmodule) : K) = x
    rw [hcoe]
    calc ∑ k : {k : ι // S k ≤ I}, x * e k.1
        = ∑ k ∈ Finset.univ.filter (fun k : ι ↦ S k ≤ I), x * e k := by
          symm
          refine Finset.sum_subtype (Finset.univ.filter (fun k : ι ↦ S k ≤ I))
            (fun k ↦ by simp) (fun k ↦ x * e k)
      _ = ∑ k : ι, x * e k := by
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : ι ↦ S k ≤ I)]
          have h0 : ∑ k ∈ Finset.univ.filter (fun k : ι ↦ ¬ S k ≤ I), x * e k = 0 :=
            Finset.sum_eq_zero fun k hk ↦ hzero k (Finset.mem_filter.mp hk).2
          rw [h0, add_zero]
      _ = x := hx_eq.symm

/-- Two closed two-sided ideals of `K` coincide if and only if they contain the exact same
simple summands of `S`. -/
theorem ideal_ext_iff [Finite ι] (hS : IsSimpleSummandDecomp S) {I J : ClosedTwoSidedIdeal K} :
    I = J ↔ ∀ k, (S k ≤ I ↔ S k ≤ J) := by
  let _ := Fintype.ofFinite ι
  refine ⟨fun h ↦ by subst h; intro k; rfl, fun h ↦ ?_⟩
  classical
  rw [hS.ideal_eq_iSup I, hS.ideal_eq_iSup J]
  refine iSup_congr fun k ↦ iSup_congr_Prop ?_ fun _ ↦ rfl
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact h k

end Operations

end IsSimpleSummandDecomp

private noncomputable def piBlockIdeal {K : Type*} [CStarAlgebra K] {r : ℕ}
    {C : Fin r → Type*} [∀ k, CStarAlgebra (C k)] (e : K ≃⋆ₐ[ℂ] ∀ k : Fin r, C k)
    (k : Fin r) : ClosedTwoSidedIdeal K where
  toTwoSidedIdeal := TwoSidedIdeal.mk' {x : K | ∀ j : Fin r, j ≠ k → e x j = 0}
    (fun j _ ↦ by simp)
    (fun hx hy j hjk ↦ by simp [map_add, hx j hjk, hy j hjk])
    (fun hx j hjk ↦ by simp [map_neg, hx j hjk])
    (fun {a x} hx j hjk ↦ by simp [map_mul, hx j hjk])
    (fun {x b} hx j hjk ↦ by simp [map_mul, hx j hjk])
  isClosed' := by
    have hset : ((TwoSidedIdeal.mk' {x : K | ∀ j : Fin r, j ≠ k → e x j = 0}
        (fun j _ ↦ by simp)
        (fun hx hy j hjk ↦ by simp [map_add, hx j hjk, hy j hjk])
        (fun hx j hjk ↦ by simp [map_neg, hx j hjk])
        (fun {a x} hx j hjk ↦ by simp [map_mul, hx j hjk])
        (fun {x b} hx j hjk ↦ by simp [map_mul, hx j hjk]) : TwoSidedIdeal K) : Set K) =
        ⋂ j : Fin r, ⋂ (_ : j ≠ k), (fun x : K ↦ e x j) ⁻¹' {0} := by
      ext x; simp [TwoSidedIdeal.coe_mk']
    rw [hset]
    exact isClosed_iInter fun j ↦ isClosed_iInter fun _ ↦
      isClosed_singleton.preimage
        ((continuous_apply j).comp (StarAlgEquiv.isometry e).continuous)

private lemma mem_piBlockIdeal {K : Type*} [CStarAlgebra K] {r : ℕ} {C : Fin r → Type*}
    [∀ k, CStarAlgebra (C k)] (e : K ≃⋆ₐ[ℂ] ∀ k : Fin r, C k) (k : Fin r) (x : K) :
    x ∈ piBlockIdeal e k ↔ ∀ j : Fin r, j ≠ k → e x j = 0 := by
  change x ∈ (piBlockIdeal e k).toTwoSidedIdeal ↔ _
  simp [piBlockIdeal]

private lemma isSimpleSummandDecomp_piBlockIdeal {K : Type*} [CStarAlgebra K] {r : ℕ}
    {C : Fin r → Type*} [∀ k, CStarAlgebra (C k)] (e : K ≃⋆ₐ[ℂ] ∀ k : Fin r, C k)
    (hC : ∀ k, IsSimpleCStarAlgebra (C k)) :
    IsSimpleSummandDecomp (piBlockIdeal e) := by
  refine ⟨fun k ↦ ?_, ?_⟩
  · let ek : piBlockIdeal e k ≃⋆ₐ[ℂ] C k :=
      { toFun := fun x ↦ e x.1 k
        invFun := fun M ↦
          ⟨e.symm (Pi.single k M), (mem_piBlockIdeal e k _).mpr fun j hjk ↦ by
            simp [Pi.single_eq_of_ne hjk]⟩
        left_inv := fun x ↦ Subtype.ext <| e.injective <| funext fun j ↦ by
          change e (e.symm (Pi.single k (e x.1 k))) j = e x.1 j
          rw [StarAlgEquiv.apply_symm_apply]
          by_cases hjk : j = k
          · subst hjk; simp
          · simp [Pi.single_eq_of_ne hjk, (mem_piBlockIdeal e k x.1).mp x.2 j hjk]
        right_inv := fun M ↦ by
          change e (e.symm (Pi.single k M)) k = M
          rw [StarAlgEquiv.apply_symm_apply, Pi.single_eq_same]
        map_mul' := fun x y ↦ by change e (x.1 * y.1) k = e x.1 k * e y.1 k; rw [map_mul]; rfl
        map_add' := fun x y ↦ by change e (x.1 + y.1) k = e x.1 k + e y.1 k; rw [map_add]; rfl
        map_smul' := fun c x ↦ by change e (c • x.1) k = c • e x.1 k; rw [map_smul]; rfl
        map_star' := fun x ↦ by change e (star x.1) k = star (e x.1 k); rw [map_star]; rfl }
    exact ek.isSimpleCStarAlgebra_iff.mpr (hC k)
  · let _ := Classical.decEq (Fin r)
    let M : Fin r → Submodule ℂ K := fun k ↦ (piBlockIdeal e k).toTwoSidedIdeal.toSubmodule
    constructor
    · intro z₁ z₂ hz
      let z : ⨁ k, M k := z₁ - z₂
      have hz0 : DirectSum.coeAddMonoidHom M z = 0 := by
        dsimp [z]; rw [map_sub]; exact sub_eq_zero.mpr hz
      have hsum : ∑ k : Fin r, ((z k : _) : K) = 0 := by
        have hd_sum : ∑ k : Fin r, DirectSum.of (fun i ↦ M i) k (z k) = z :=
          DirectSum.sum_univ_of z
        have h1 : DirectSum.coeAddMonoidHom M z = ∑ k : Fin r, ((z k : _) : K) := by
          conv_lhs => rw [← hd_sum, map_sum]
          simp
        exact h1.symm.trans hz0
      have hz_eq : z = 0 := by
        ext j : 1
        rw [DirectSum.zero_apply]
        have hej : e ((z j : _) : K) j = 0 := by
          have h0 := congrFun (congrArg e hsum) j
          rw [map_sum, map_zero, Finset.sum_apply, Finset.sum_eq_single j] at h0
          · exact h0
          · intro k _ hkj
            exact (mem_piBlockIdeal e k ((z k : _) : K)).mp (z k).2 j hkj.symm
          · intro hj; exact absurd (Finset.mem_univ j) hj
        have hez : e ((z j : _) : K) = 0 := funext fun i ↦ by
          by_cases hij : i = j
          · subst hij; exact hej
          · exact (mem_piBlockIdeal e j ((z j : _) : K)).mp (z j).2 i hij
        refine Subtype.ext ?_
        exact e.injective (hez.trans (map_zero e).symm)
      exact sub_eq_zero.mp hz_eq
    · intro a
      let z : ⨁ k : Fin r, M k := ∑ k : Fin r, DirectSum.of (fun i ↦ M i) k
        ⟨e.symm (Pi.single k (e a k)), (mem_piBlockIdeal e k _).mpr fun j hjk ↦ by
          simp [Pi.single_eq_of_ne hjk]⟩
      refine ⟨z, ?_⟩
      change DirectSum.coeAddMonoidHom M z = a
      dsimp [z]
      rw [map_sum]
      simp only [DirectSum.coeAddMonoidHom_of]
      apply e.injective
      rw [map_sum]
      funext j
      rw [Finset.sum_apply, Finset.sum_eq_single j]
      · change e (e.symm (Pi.single j (e a j))) j = e a j
        rw [StarAlgEquiv.apply_symm_apply, Pi.single_eq_same]
      · intro k _ hkj
        change e (e.symm (Pi.single k (e a k))) j = 0
        rw [StarAlgEquiv.apply_symm_apply, Pi.single_eq_of_ne hkj.symm]
      · intro hj; exact absurd (Finset.mem_univ j) hj

/-- **Simple-summand decomposition existence:** every finite-dimensional unital complex
$C^*$-algebra `K` admits a simple-summand decomposition `S : Fin r → ClosedTwoSidedIdeal K`. -/
theorem exists_isSimpleSummandDecomp (K : Type*) [CStarAlgebra K] [FiniteDimensional ℂ K] :
    ∃ (r : ℕ) (S : Fin r → ClosedTwoSidedIdeal K), IsSimpleSummandDecomp S := by
  obtain ⟨r, d, hd, ⟨e⟩⟩ := exists_starAlgEquiv_multiMatrixCStar K
  exact ⟨r, piBlockIdeal e,
    isSimpleSummandDecomp_piBlockIdeal e fun k ↦ isSimpleCStarAlgebra_cstarMatrix (hd k)⟩

/-- Explicit simple-summand decomposition of the finite commutative $C^*$-algebra `Fin r → ℂ`
via the ideals generated by the standard idempotents `Pi.single k 1`. -/
theorem isSimpleSummandDecomp_pi_complex (r : ℕ) :
    IsSimpleSummandDecomp (K := Fin r → ℂ)
      (fun k : Fin r ↦ ClosedTwoSidedIdeal.closedIdealSpan {(Pi.single k 1 : Fin r → ℂ)}) := by
  let S (k : Fin r) : ClosedTwoSidedIdeal (Fin r → ℂ) :=
    ClosedTwoSidedIdeal.closedIdealSpan {(Pi.single k 1 : Fin r → ℂ)}
  let e := StarAlgEquiv.refl ℂ (Fin r → ℂ)
  have hS_eq : S = piBlockIdeal e := funext fun k ↦ by
    refine le_antisymm ?_ (fun x hx ↦ ?_)
    · refine ClosedTwoSidedIdeal.closedIdealSpan_le_iff.mpr (Set.singleton_subset_iff.mpr ?_)
      exact (mem_piBlockIdeal e k _).mpr fun j hjk ↦ Pi.single_eq_of_ne (M := fun _ ↦ ℂ) hjk 1
    · have hmul : x * Pi.single k (1 : ℂ) = x := funext fun j ↦ by
        by_cases hjk : j = k
        · subst hjk; simp
        · rw [Pi.mul_apply, Pi.single_eq_of_ne (M := fun _ ↦ ℂ) hjk, mul_zero]
          exact ((mem_piBlockIdeal e k x).mp hx j hjk).symm
      rw [← hmul]
      exact (S k).mul_mem_left x (ClosedTwoSidedIdeal.subset_closedIdealSpan _ rfl)
  change IsSimpleSummandDecomp S
  rw [hS_eq]
  exact isSimpleSummandDecomp_piBlockIdeal e fun _ ↦ isSimpleCStarAlgebra_complex

end SimpleSummandDecomp

/-! ### Section 3: AF Inductive Sequences, Lemma III.4.1, and Theorem III.4.2 -/

section AFAlgebras

/-- An increasing sequence `seq : ℕ+ → StarSubalgebra ℂ A` of finite-dimensional unital
$*$-subalgebras with dense union in a unital complex $C^*$-algebra `A` is an *AF inductive
sequence*. -/
@[expose] def IsAFInductiveSeq {A : Type*} [CStarAlgebra A]
    (seq : ℕ+ → StarSubalgebra ℂ A) : Prop :=
  (∀ n, FiniteDimensional ℂ (seq n)) ∧ Monotone seq ∧ Dense (⋃ n, (seq n : Set A))

/-- Definitional equality for `PaperLib.CStarAlgebra.IsAFInductiveSeq`. -/
theorem isAFInductiveSeq_def {A : Type*} [CStarAlgebra A] (seq : ℕ+ → StarSubalgebra ℂ A) :
    IsAFInductiveSeq seq =
      ((∀ n, FiniteDimensional ℂ (seq n)) ∧ Monotone seq ∧ Dense (⋃ n, (seq n : Set A))) :=
  rfl

/-- Characterization of `PaperLib.CStarAlgebra.IsAFInductiveSeq`. -/
@[grind =]
theorem isAFInductiveSeq_iff {A : Type*} [CStarAlgebra A] (seq : ℕ+ → StarSubalgebra ℂ A) :
    IsAFInductiveSeq seq ↔
      (∀ n, FiniteDimensional ℂ (seq n)) ∧ Monotone seq ∧ Dense (⋃ n, (seq n : Set A)) :=
  Iff.rfl

/-- Every stage `seq n` of an AF inductive sequence is norm-closed in `A`. -/
theorem IsAFInductiveSeq.isClosed {A : Type*} [CStarAlgebra A]
    {seq : ℕ+ → StarSubalgebra ℂ A} (hseq : IsAFInductiveSeq seq) (n : ℕ+) :
    IsClosed ((seq n : StarSubalgebra ℂ A) : Set A) := by
  have _ : FiniteDimensional ℂ (seq n).toSubalgebra.toSubmodule := hseq.1 n
  exact (seq n).toSubalgebra.toSubmodule.isClosed_of_finiteDimensional

/-- A unital complex $C^*$-algebra `A` is *approximately finite-dimensional* (*AF*) if it admits
an AF inductive sequence `seq : ℕ+ → StarSubalgebra ℂ A`. -/
@[expose] def IsAFAlgebra (A : Type*) [CStarAlgebra A] : Prop :=
  ∃ seq : ℕ+ → StarSubalgebra ℂ A, IsAFInductiveSeq seq

/-- Definitional equality for `PaperLib.CStarAlgebra.IsAFAlgebra`. -/
theorem isAFAlgebra_def (A : Type*) [CStarAlgebra A] :
    IsAFAlgebra A = ∃ seq : ℕ+ → StarSubalgebra ℂ A, IsAFInductiveSeq seq := rfl

/-- Characterization of `PaperLib.CStarAlgebra.IsAFAlgebra`. -/
@[grind =]
theorem isAFAlgebra_iff (A : Type*) [CStarAlgebra A] :
    IsAFAlgebra A ↔ ∃ seq : ℕ+ → StarSubalgebra ℂ A, IsAFInductiveSeq seq := Iff.rfl

private theorem isAFAlgebra_of_equiv {A B : Type*} [CStarAlgebra A] [CStarAlgebra B]
    (e : A ≃⋆ₐ[ℂ] B) (hA : IsAFAlgebra A) : IsAFAlgebra B := by
  obtain ⟨seq, hfin, hmono, hdense⟩ := hA
  let seq' : ℕ+ → StarSubalgebra ℂ B := fun n ↦ (seq n).map e.toStarAlgHom
  refine ⟨seq', fun n ↦ ?_, fun m n hmn x hx ↦ ?_, ?_⟩
  · have _ := hfin n
    let f : seq n →ₗ[ℂ] seq' n :=
      { toFun := fun x ↦ ⟨e x.1, ⟨x.1, x.2, rfl⟩⟩
        map_add' := fun _ _ ↦ Subtype.ext (map_add e _ _)
        map_smul' := fun _ _ ↦ Subtype.ext (map_smul e _ _) }
    have hf : f.range = ⊤ :=
      LinearMap.range_eq_top.mpr fun ⟨_, x, hx, hy⟩ ↦ ⟨⟨x, hx⟩, Subtype.ext hy⟩
    exact f.finiteDimensional_of_surjective hf
  · rcases hx with ⟨a, ha, rfl⟩
    exact ⟨a, hmono hmn ha, rfl⟩
  · have himg : (⋃ n : ℕ+, (seq' n : Set B)) = e '' (⋃ n : ℕ+, (seq n : Set A)) := by
      ext b
      simp only [Set.mem_iUnion, SetLike.mem_coe, Set.mem_image, seq', StarSubalgebra.mem_map]
      exact ⟨fun ⟨n, a, ha, hab⟩ ↦ ⟨a, ⟨n, ha⟩, hab⟩, fun ⟨a, ⟨n, ha⟩, hab⟩ ↦ ⟨n, a, ha, hab⟩⟩
    rw [himg, dense_iff_closure_eq, Set.eq_univ_iff_forall]
    intro b
    have hmem : e.symm b ∈ closure (⋃ n : ℕ+, (seq n : Set A)) := by
      rw [hdense.closure_eq]; trivial
    have hcl := image_closure_subset_closure_image (StarAlgEquiv.isometry e).continuous
      (Set.mem_image_of_mem e hmem)
    simpa using hcl

end AFAlgebras

end CStarAlgebra

namespace StarAlgEquiv

open _root_.CStarAlgebra _root_.PaperLib.CStarAlgebra

/-- Being an AF $C^*$-algebra is invariant under unital $*$-isomorphisms. -/
theorem isAFAlgebra_iff {A B : Type*} [CStarAlgebra A] [CStarAlgebra B]
    (e : A ≃⋆ₐ[ℂ] B) : IsAFAlgebra A ↔ IsAFAlgebra B :=
  ⟨CStarAlgebra.isAFAlgebra_of_equiv e, CStarAlgebra.isAFAlgebra_of_equiv e.symm⟩

end StarAlgEquiv

namespace CStarAlgebra

open _root_.CStarAlgebra

namespace ClosedTwoSidedIdeal

section DavidsonLemmaIII41

variable {A : Type*} [CStarAlgebra A]

private lemma norm_quotient_ker_apply {B C : Type*} [CStarAlgebra B] [CStarAlgebra C]
    (φ : B →⋆ₐ[ℂ] C) (a : B) :
    ‖TwoSidedIdeal.Quotient.mk (TwoSidedIdeal.ker φ) a‖ = ‖φ a‖ := by
  have _ : IsClosed ((TwoSidedIdeal.ker φ : TwoSidedIdeal B) : Set B) :=
    NonUnitalStarAlgHom.isClosed_ker φ.toNonUnitalStarAlgHom
  have h1 : ‖φ.quotientKerEquivRange (TwoSidedIdeal.Quotient.mk (TwoSidedIdeal.ker φ) a)‖ =
      ‖TwoSidedIdeal.Quotient.mk (TwoSidedIdeal.ker φ) a‖ :=
    _root_.StarAlgEquiv.norm_map φ.quotientKerEquivRange _
  rw [← h1, φ.quotientKerEquivRange_mk a]
  rfl

/-- **Davidson Lemma III.4.1:** for any AF inductive sequence `seq` in `A` and any closed
two-sided ideal `I` of `A`, `I` is the norm-closure of `⋃ n, I ∩ seq n`. -/
theorem coe_eq_closure_iUnion_inter {seq : ℕ+ → StarSubalgebra ℂ A}
    (hseq : IsAFInductiveSeq seq) (I : ClosedTwoSidedIdeal A) :
    (I : Set A) = closure (⋃ n : ℕ+, (I : Set A) ∩ (seq n : Set A)) := by
  refine Set.Subset.antisymm (fun x hxI ↦ ?_) (closure_minimal
    (Set.iUnion_subset fun _ ↦ Set.inter_subset_left) I.isClosed')
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨y₀, hy₀_mem, hy₀_dist⟩ := Metric.mem_closure_iff.mp
    (hseq.2.2.closure_eq ▸ Set.mem_univ x : x ∈ closure (⋃ n : ℕ+, (seq n : Set A)))
    (ε / 2) (half_pos hε)
  rw [Set.mem_iUnion] at hy₀_mem
  obtain ⟨n, hn⟩ := hy₀_mem
  have _ : IsClosed ((seq n : StarSubalgebra ℂ A) : Set A) := hseq.isClosed n
  let π : A →⋆ₐ[ℂ] A ⧸ I.toTwoSidedIdeal :=
    TwoSidedIdeal.Quotient.mkUnitalStarAlgHom I.toTwoSidedIdeal
  let πn : seq n →⋆ₐ[ℂ] A ⧸ I.toTwoSidedIdeal := π.comp (seq n).subtype
  let a : seq n := ⟨y₀, hn⟩
  have hπa_norm : ‖πn a‖ < ε / 2 := by
    have heq : πn a = TwoSidedIdeal.Quotient.mk I.toTwoSidedIdeal (y₀ - x) := by
      change π y₀ = TwoSidedIdeal.Quotient.mk I.toTwoSidedIdeal (y₀ - x)
      rw [map_sub, TwoSidedIdeal.Quotient.mkUnitalStarAlgHom_apply,
        TwoSidedIdeal.Quotient.eq_zero_iff_mem.mpr hxI, sub_zero]
    rw [heq]
    calc ‖TwoSidedIdeal.Quotient.mk I.toTwoSidedIdeal (y₀ - x)‖
        ≤ ‖y₀ - x‖ := TwoSidedIdeal.Quotient.norm_mk_le I.toTwoSidedIdeal (y₀ - x)
      _ = dist x y₀ := by rw [dist_comm, dist_eq_norm]
      _ < ε / 2 := hy₀_dist
  let q : seq n ⧸ TwoSidedIdeal.ker πn :=
    TwoSidedIdeal.Quotient.mk (TwoSidedIdeal.ker πn) a
  have hq_norm : ‖q‖ < ε / 2 := by
    have hnorm : ‖q‖ = ‖πn a‖ :=
      @norm_quotient_ker_apply (seq n) (A ⧸ I.toTwoSidedIdeal) _ _ πn a
    exact hnorm.symm ▸ hπa_norm
  obtain ⟨b, hb_mk, hb_norm⟩ := TwoSidedIdeal.Quotient.exists_norm_mk_lt q
    (sub_pos.mpr hq_norm)
  rw [add_sub_cancel] at hb_norm
  let y : seq n := a - b
  have hy_ker : πn y = 0 := by
    have hmk : TwoSidedIdeal.Quotient.mk (TwoSidedIdeal.ker πn) y = 0 := by
      change TwoSidedIdeal.Quotient.mk (TwoSidedIdeal.ker πn) (a - b) = 0
      rw [map_sub, hb_mk, sub_self]
    exact (TwoSidedIdeal.mem_ker πn.toNonUnitalStarAlgHom).mp
      (TwoSidedIdeal.Quotient.eq_zero_iff_mem.mp hmk)
  have hyI : (y : A) ∈ I := by
    change (y : A) ∈ I.toTwoSidedIdeal
    rw [← TwoSidedIdeal.Quotient.eq_zero_iff_mem]
    exact (TwoSidedIdeal.Quotient.mkUnitalStarAlgHom_apply I.toTwoSidedIdeal (y : A)).symm.trans
      hy_ker
  refine ⟨(y : A), Set.mem_iUnion.mpr ⟨n, hyI, y.2⟩, ?_⟩
  rw [dist_eq_norm]
  calc ‖x - (y : A)‖ = ‖(x - y₀) + (b : A)‖ := by congr 1; change x - (y₀ - b) = _; abel
    _ ≤ ‖x - y₀‖ + ‖(b : A)‖ := norm_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add (dist_eq_norm x y₀ ▸ hy₀_dist) hb_norm
    _ = ε := add_halves ε

/-- Every closed two-sided ideal `I` in an AF algebra is the lattice supremum of the closed ideals
generated by `I ∩ seq n`. -/
theorem eq_iSup_closedIdealSpan_inter {seq : ℕ+ → StarSubalgebra ℂ A}
    (hseq : IsAFInductiveSeq seq) (I : ClosedTwoSidedIdeal A) :
    I = ⨆ n : ℕ+, closedIdealSpan ((I : Set A) ∩ (seq n : Set A)) := by
  refine le_antisymm ?_ (iSup_le fun _ ↦ closedIdealSpan_le_iff.mpr Set.inter_subset_left)
  let J : ClosedTwoSidedIdeal A := ⨆ n : ℕ+, closedIdealSpan ((I : Set A) ∩ (seq n : Set A))
  have hsub : (⋃ n : ℕ+, (I : Set A) ∩ (seq n : Set A)) ⊆ (J : Set A) :=
    Set.iUnion_subset fun n ↦
      (subset_closedIdealSpan _).trans
        (le_iSup (fun m ↦ closedIdealSpan ((I : Set A) ∩ (seq m : Set A))) n)
  intro x hx
  have hcl : x ∈ closure (⋃ n : ℕ+, (I : Set A) ∩ (seq n : Set A)) :=
    coe_eq_closure_iUnion_inter hseq I ▸ hx
  exact closure_minimal hsub J.isClosed' hcl

/-- Two closed two-sided ideals in an AF algebra coincide whenever they have identical
intersections with every stage `seq n` of an AF inductive sequence. -/
theorem eq_of_forall_inter_eq {seq : ℕ+ → StarSubalgebra ℂ A}
    (hseq : IsAFInductiveSeq seq) {I J : ClosedTwoSidedIdeal A}
    (h : ∀ n : ℕ+, (I : Set A) ∩ (seq n : Set A) = (J : Set A) ∩ (seq n : Set A)) :
    I = J := by
  apply ClosedTwoSidedIdeal.ext
  apply TwoSidedIdeal.ext
  intro a
  change a ∈ (I : Set A) ↔ a ∈ (J : Set A)
  rw [coe_eq_closure_iUnion_inter hseq I, coe_eq_closure_iUnion_inter hseq J]
  simp only [h]

/-- Distinct closed two-sided ideals in an AF algebra must differ at some stage `seq n` of any AF
inductive sequence. -/
theorem exists_inter_ne_of_ne {seq : ℕ+ → StarSubalgebra ℂ A}
    (hseq : IsAFInductiveSeq seq) {I J : ClosedTwoSidedIdeal A} (hIJ : I ≠ J) :
    ∃ n : ℕ+, (I : Set A) ∩ (seq n : Set A) ≠ (J : Set A) ∩ (seq n : Set A) := by
  by_contra h
  push Not at h
  exact hIJ (eq_of_forall_inter_eq hseq h)

end DavidsonLemmaIII41

section DavidsonTheoremIII42

variable {A : Type*} [CStarAlgebra A]

/-- The finite set of 1-based simple-summand indices `k + 1 ∈ ℕ+` at stage `n` whose summand
`S n k` is contained in `I ∩ seq n`. -/
noncomputable def idealSummandIndices (seq : ℕ+ → StarSubalgebra ℂ A)
    [∀ n, IsClosed ((seq n : StarSubalgebra ℂ A) : Set A)]
    {r : ℕ+ → ℕ} (S : ∀ n : ℕ+, Fin (r n) → ClosedTwoSidedIdeal (seq n))
    (I : ClosedTwoSidedIdeal A) (n : ℕ+) : Finset ℕ+ :=
  let _ := Classical.decPred fun k : Fin (r n) ↦ S n k ≤ comapStarSubalgebra (seq n) I
  (Finset.univ.filter fun k : Fin (r n) ↦
    S n k ≤ comapStarSubalgebra (seq n) I).image (fun k ↦ Nat.succPNat k.1)

/-- Definitional unfolding of `PaperLib.CStarAlgebra.ClosedTwoSidedIdeal.idealSummandIndices`. -/
theorem idealSummandIndices_def (seq : ℕ+ → StarSubalgebra ℂ A)
    [∀ n, IsClosed ((seq n : StarSubalgebra ℂ A) : Set A)]
    {r : ℕ+ → ℕ} (S : ∀ n : ℕ+, Fin (r n) → ClosedTwoSidedIdeal (seq n))
    (I : ClosedTwoSidedIdeal A) (n : ℕ+) :
    idealSummandIndices seq S I n =
      let _ := Classical.decPred fun k : Fin (r n) ↦ S n k ≤ comapStarSubalgebra (seq n) I
      (Finset.univ.filter fun k : Fin (r n) ↦
        S n k ≤ comapStarSubalgebra (seq n) I).image (fun k ↦ Nat.succPNat k.1) := by
  rfl

/-- Membership characterization of
`PaperLib.CStarAlgebra.ClosedTwoSidedIdeal.idealSummandIndices`. -/
@[simp, grind =]
theorem mem_idealSummandIndices (seq : ℕ+ → StarSubalgebra ℂ A)
    [∀ n, IsClosed ((seq n : StarSubalgebra ℂ A) : Set A)]
    {r : ℕ+ → ℕ} (S : ∀ n : ℕ+, Fin (r n) → ClosedTwoSidedIdeal (seq n))
    (I : ClosedTwoSidedIdeal A) (n m : ℕ+) :
    m ∈ idealSummandIndices seq S I n ↔
      ∃ k : Fin (r n), S n k ≤ comapStarSubalgebra (seq n) I ∧ (k : ℕ) + 1 = m := by
  classical
  rw [idealSummandIndices_def]
  dsimp only
  rw [Finset.mem_image]
  refine ⟨fun ⟨k, hk, hkm⟩ ↦ ⟨k, (Finset.mem_filter.mp hk).2, ?_⟩,
    fun ⟨k, hk, hkm⟩ ↦ ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩, PNat.eq hkm⟩⟩
  simpa using congrArg PNat.val hkm

/-- When `0 < r n`, `idealSummandIndices seq S I n` is contained in the interval
`Finset.Icc 1 (Nat.toPNat (r n) hr)`. -/
theorem idealSummandIndices_subset_Icc (seq : ℕ+ → StarSubalgebra ℂ A)
    [∀ n, IsClosed ((seq n : StarSubalgebra ℂ A) : Set A)]
    {r : ℕ+ → ℕ} (S : ∀ n : ℕ+, Fin (r n) → ClosedTwoSidedIdeal (seq n))
    (I : ClosedTwoSidedIdeal A) (n : ℕ+) (hr : 0 < r n) :
    idealSummandIndices seq S I n ⊆ Finset.Icc 1 (Nat.toPNat (r n) hr) := by
  intro m hm
  obtain ⟨k, _, hkm⟩ := (mem_idealSummandIndices seq S I n m).mp hm
  rw [Finset.mem_Icc]
  refine ⟨one_le, ?_⟩
  change (m : ℕ) ≤ r n
  rw [← hkm]
  exact k.isLt

/-- The cardinality of `idealSummandIndices seq S I n` is at most `r n`. -/
theorem card_idealSummandIndices_le (seq : ℕ+ → StarSubalgebra ℂ A)
    [∀ n, IsClosed ((seq n : StarSubalgebra ℂ A) : Set A)]
    {r : ℕ+ → ℕ} (S : ∀ n : ℕ+, Fin (r n) → ClosedTwoSidedIdeal (seq n))
    (I : ClosedTwoSidedIdeal A) (n : ℕ+) :
    (idealSummandIndices seq S I n).card ≤ r n := by
  classical
  rw [idealSummandIndices_def]
  dsimp only
  refine Finset.card_image_le.trans ?_
  exact (Finset.card_filter_le _ _).trans (by simp)

/-- At each stage `n` carrying a simple-summand decomposition `S n`, the pullback ideal
`I ∩ seq n` equals the supremum of the simple summands indexed by `idealSummandIndices seq S I n`.
-/
theorem comapStarSubalgebra_eq_iSup_of_isSimpleSummandDecomp (seq : ℕ+ → StarSubalgebra ℂ A)
    [∀ n, IsClosed ((seq n : StarSubalgebra ℂ A) : Set A)]
    {r : ℕ+ → ℕ} (S : ∀ n : ℕ+, Fin (r n) → ClosedTwoSidedIdeal (seq n))
    {n : ℕ+} (hSn : IsSimpleSummandDecomp (S n)) (I : ClosedTwoSidedIdeal A) :
    comapStarSubalgebra (seq n) I =
      ⨆ (k : Fin (r n)) (_ : Nat.succPNat k.1 ∈ idealSummandIndices seq S I n), S n k := by
  classical
  rw [hSn.ideal_eq_iSup (comapStarSubalgebra (seq n) I)]
  refine iSup_congr fun k ↦ iSup_congr_Prop ?_ (fun _ ↦ rfl)
  rw [Finset.mem_filter, mem_idealSummandIndices]
  refine ⟨fun ⟨_, hk⟩ ↦ ⟨k, hk, rfl⟩, fun ⟨k', hk', hkk'⟩ ↦ ⟨Finset.mem_univ k, ?_⟩⟩
  have hk_eq : k' = k := Fin.ext (by simpa using hkk')
  exact hk_eq ▸ hk'

/-- **Davidson Theorem III.4.2 (first sentence, repaired):** in an AF algebra with stage
simple-summand decompositions `S n`, closed two-sided ideals `I` and `J` of `A` agree if and only
if their summand index sets `idealSummandIndices seq S I n` and `idealSummandIndices seq S J n`
coincide for every `n : ℕ+`. -/
theorem eq_iff_forall_idealSummandIndices {seq : ℕ+ → StarSubalgebra ℂ A}
    [∀ n, IsClosed ((seq n : StarSubalgebra ℂ A) : Set A)]
    (hseq : IsAFInductiveSeq seq)
    {r : ℕ+ → ℕ} (S : ∀ n : ℕ+, Fin (r n) → ClosedTwoSidedIdeal (seq n))
    (hS : ∀ n, IsSimpleSummandDecomp (S n))
    (I J : ClosedTwoSidedIdeal A) :
    I = J ↔ ∀ n : ℕ+, idealSummandIndices seq S I n = idealSummandIndices seq S J n := by
  refine ⟨fun h n ↦ by subst h; rfl, fun h ↦ eq_of_forall_inter_eq hseq fun n ↦ ?_⟩
  have hcomap : comapStarSubalgebra (seq n) I = comapStarSubalgebra (seq n) J := by
    rw [comapStarSubalgebra_eq_iSup_of_isSimpleSummandDecomp seq S (hS n) I,
      comapStarSubalgebra_eq_iSup_of_isSimpleSummandDecomp seq S (hS n) J]
    simp only [h n]
  ext a
  simp only [Set.mem_inter_iff, SetLike.mem_coe]
  refine ⟨fun ⟨haI, haS⟩ ↦ ?_, fun ⟨haJ, haS⟩ ↦ ?_⟩
  · have hmem : (⟨a, haS⟩ : seq n) ∈ comapStarSubalgebra (seq n) J :=
      hcomap ▸ (mem_comapStarSubalgebra (seq n)).mpr haI
    exact ⟨(mem_comapStarSubalgebra (seq n)).mp hmem, haS⟩
  · have hmem : (⟨a, haS⟩ : seq n) ∈ comapStarSubalgebra (seq n) I :=
      hcomap.symm ▸ (mem_comapStarSubalgebra (seq n)).mpr haJ
    exact ⟨(mem_comapStarSubalgebra (seq n)).mp hmem, haS⟩

end DavidsonTheoremIII42

end ClosedTwoSidedIdeal

/-! ### Section 4: Concrete AF Witnesses (Finite-Dimensional, `M₂(ℂ)`, and `C(ℕ ∪ {∞}, M₂(ℂ))`) -/

section ConcreteWitnesses

/-- Every finite-dimensional unital complex $C^*$-algebra is AF, witnessed by the constant
inductive sequence `fun _ ↦ ⊤`. -/
theorem isAFAlgebra_of_finiteDimensional (A : Type*) [CStarAlgebra A] [FiniteDimensional ℂ A] :
    IsAFAlgebra A := by
  refine ⟨fun _ ↦ ⊤, fun _ ↦ ?_, fun _ _ _ ↦ le_rfl, ?_⟩
  · let f : (⊤ : StarSubalgebra ℂ A) →ₗ[ℂ] A :=
      { toFun := Subtype.val
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    exact FiniteDimensional.of_injective f Subtype.val_injective
  · have huniv : (⋃ _ : ℕ+, ((⊤ : StarSubalgebra ℂ A) : Set A)) = Set.univ := by
      ext a; simp
    rw [huniv]
    exact dense_univ

/-- The finite-dimensional noncommutative simple $C^*$-algebra `CStarMatrix (Fin 2) (Fin 2) ℂ`
is AF. -/
theorem isAFAlgebra_cstarMatrix_two : IsAFAlgebra (CStarMatrix (Fin 2) (Fin 2) ℂ) := by
  have _ : FiniteDimensional ℂ (CStarMatrix (Fin 2) (Fin 2) ℂ) :=
    FiniteDimensional.of_injective (CStarMatrix.ofMatrixₗ (R := ℂ)).symm.toLinearMap
      (CStarMatrix.ofMatrixₗ (R := ℂ)).symm.injective
  exact isAFAlgebra_of_finiteDimensional (CStarMatrix (Fin 2) (Fin 2) ℂ)

/-- The finite-dimensional stage $*$-subalgebra of `C(OnePoint ℕ, CStarMatrix (Fin 2) (Fin 2) ℂ)`
consisting of continuous functions that are constant on `{∞} ∪ {some k | k ≥ n - 1}`. -/
def onePointMatrixAFSeq (n : ℕ+) :
    StarSubalgebra ℂ C(OnePoint ℕ, CStarMatrix (Fin 2) (Fin 2) ℂ) where
  carrier :=
    {f | ∀ x : OnePoint ℕ,
      (x = ∞ ∨ ∃ k ≥ (n : ℕ) - 1, x = OnePoint.some k) → f x = f ∞}
  mul_mem' {f g} hf hg x hx := by
    change f x * g x = f ∞ * g ∞
    rw [hf x hx, hg x hx]
  one_mem' _ _ := rfl
  add_mem' {f g} hf hg x hx := by
    change f x + g x = f ∞ + g ∞
    rw [hf x hx, hg x hx]
  zero_mem' _ _ := rfl
  algebraMap_mem' _ _ _ := rfl
  star_mem' {f} hf x hx := by
    change star (f x) = star (f ∞)
    rw [hf x hx]

/-- Definitional carrier characterization of `PaperLib.CStarAlgebra.onePointMatrixAFSeq`. -/
theorem onePointMatrixAFSeq_def (n : ℕ+) :
    (onePointMatrixAFSeq n : Set C(OnePoint ℕ, CStarMatrix (Fin 2) (Fin 2) ℂ)) =
      {f | ∀ x : OnePoint ℕ,
        (x = ∞ ∨ ∃ k ≥ (n : ℕ) - 1, x = OnePoint.some k) → f x = f ∞} := by
  rfl

/-- Membership characterization of `PaperLib.CStarAlgebra.onePointMatrixAFSeq`. -/
@[simp, grind =]
theorem mem_onePointMatrixAFSeq {n : ℕ+}
    {f : C(OnePoint ℕ, CStarMatrix (Fin 2) (Fin 2) ℂ)} :
    f ∈ onePointMatrixAFSeq n ↔
      ∀ x : OnePoint ℕ, (x = ∞ ∨ ∃ k ≥ (n : ℕ) - 1, x = OnePoint.some k) → f x = f ∞ := by
  rfl

/-- `PaperLib.CStarAlgebra.onePointMatrixAFSeq` is an AF inductive sequence inside
`C(OnePoint ℕ, CStarMatrix (Fin 2) (Fin 2) ℂ)`. -/
theorem isAFInductiveSeq_onePointMatrixAFSeq :
    IsAFInductiveSeq (A := C(OnePoint ℕ, CStarMatrix (Fin 2) (Fin 2) ℂ))
      onePointMatrixAFSeq := by
  refine ⟨fun n ↦ ?_, fun m n hmn f hf ↦ mem_onePointMatrixAFSeq.mpr fun x hx ↦ ?_, ?_⟩
  · have _ : FiniteDimensional ℂ (CStarMatrix (Fin 2) (Fin 2) ℂ) :=
      FiniteDimensional.of_injective (CStarMatrix.ofMatrixₗ (R := ℂ)).symm.toLinearMap
        (CStarMatrix.ofMatrixₗ (R := ℂ)).symm.injective
    let evalPt (i : Fin n) : OnePoint ℕ :=
      if i.1 < (n : ℕ) - 1 then OnePoint.some i.1 else ∞
    let Φ : onePointMatrixAFSeq n →ₗ[ℂ] Fin n → CStarMatrix (Fin 2) (Fin 2) ℂ :=
      { toFun := fun f i ↦ f.1 (evalPt i)
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    have hΦ_inj : Function.Injective Φ := by
      intro f g hfg
      apply Subtype.ext
      ext x : 1
      have hn : 0 < (n : ℕ) := n.pos
      have hinf : f.1 ∞ = g.1 ∞ := by
        have h := congrFun hfg ⟨(n : ℕ) - 1, by omega⟩
        dsimp [Φ, evalPt] at h
        simpa using h
      induction x using OnePoint.rec with
      | infty => exact hinf
      | coe k =>
        by_cases hk : k < (n : ℕ) - 1
        · have h := congrFun hfg ⟨k, by omega⟩
          dsimp [Φ, evalPt] at h
          simpa [hk] using h
        · have hkx : OnePoint.some k = ∞ ∨ ∃ j ≥ (n : ℕ) - 1, OnePoint.some k = OnePoint.some j :=
            Or.inr ⟨k, by omega, rfl⟩
          change f.1 (OnePoint.some k) = g.1 (OnePoint.some k)
          rw [(mem_onePointMatrixAFSeq.mp f.2) (OnePoint.some k) hkx,
            (mem_onePointMatrixAFSeq.mp g.2) (OnePoint.some k) hkx, hinf]
    exact Module.Finite.of_injective Φ hΦ_inj
  · rcases hx with rfl | ⟨k, hk, rfl⟩
    · rfl
    · exact mem_onePointMatrixAFSeq.mp hf (OnePoint.some k)
        (Or.inr ⟨k, le_trans (Nat.sub_le_sub_right hmn 1) hk, rfl⟩)
  · rw [dense_iff_closure_eq, Set.eq_univ_iff_forall]
    intro f
    rw [Metric.mem_closure_iff]
    intro ε hε
    have htend : Tendsto (fun k : ℕ ↦ f (OnePoint.some k)) atTop (𝓝 (f ∞)) :=
      (OnePoint.continuous_iff_from_nat f).mp f.continuous
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp htend ε hε
    let n : ℕ+ := ⟨N + 1, Nat.succ_pos N⟩
    let gFun : OnePoint ℕ → CStarMatrix (Fin 2) (Fin 2) ℂ := fun x ↦
      match x with
      | ∞ => f ∞
      | OnePoint.some k => if k < N then f (OnePoint.some k) else f ∞
    have hg_cont : Continuous gFun := by
      rw [OnePoint.continuous_iff_from_nat]
      refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨N, fun k hk ↦ ?_⟩)
      symm
      change (if k < N then f (OnePoint.some k) else f ∞) = f ∞
      simp [not_lt.mpr hk]
    let g : C(OnePoint ℕ, CStarMatrix (Fin 2) (Fin 2) ℂ) := ⟨gFun, hg_cont⟩
    have hg_mem : g ∈ onePointMatrixAFSeq n := by
      intro x hx
      rcases hx with rfl | ⟨k, hk, rfl⟩
      · rfl
      · change (if k < N then f (OnePoint.some k) else f ∞) = f ∞
        have hkN : N ≤ k := by simpa [n] using hk
        simp [not_lt.mpr hkN]
    have hg_dist : dist f g < ε := by
      rw [ContinuousMap.dist_lt_iff hε]
      intro x
      induction x using OnePoint.rec with
      | infty =>
        change dist (f ∞) (f ∞) < ε
        simpa using hε
      | coe k =>
        change dist (f (OnePoint.some k)) (if k < N then f (OnePoint.some k) else f ∞) < ε
        by_cases hk : k < N
        · simpa [hk] using hε
        · simp only [hk, ↓reduceIte]
          exact hN k (not_lt.mp hk)
    exact ⟨g, Set.mem_iUnion.mpr ⟨n, hg_mem⟩, hg_dist⟩

/-- The infinite-dimensional noncommutative $C^*$-algebra
`C(OnePoint ℕ, CStarMatrix (Fin 2) (Fin 2) ℂ)` is AF. -/
theorem isAFAlgebra_continuousMap_onePoint_nat_cstarMatrix_two :
    IsAFAlgebra C(OnePoint ℕ, CStarMatrix (Fin 2) (Fin 2) ℂ) :=
  ⟨onePointMatrixAFSeq, isAFInductiveSeq_onePointMatrixAFSeq⟩

/-- `C(OnePoint ℕ, CStarMatrix (Fin 2) (Fin 2) ℂ)` is infinite-dimensional over `ℂ`. -/
theorem not_finiteDimensional_continuousMap_onePoint_nat_cstarMatrix_two :
    ¬ FiniteDimensional ℂ C(OnePoint ℕ, CStarMatrix (Fin 2) (Fin 2) ℂ) := by
  intro hfin
  let δ (k : ℕ) : C(OnePoint ℕ, CStarMatrix (Fin 2) (Fin 2) ℂ) :=
    ⟨fun x ↦ match x with
        | ∞ => 0
        | OnePoint.some m => if m = k then 1 else 0, by
      rw [OnePoint.continuous_iff_from_nat]
      refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨k + 1, fun m hm ↦ ?_⟩)
      symm
      change (if m = k then (1 : CStarMatrix (Fin 2) (Fin 2) ℂ) else 0) = 0
      simp [show m ≠ k by omega]⟩
  let N := Module.finrank ℂ C(OnePoint ℕ, CStarMatrix (Fin 2) (Fin 2) ℂ) + 1
  have hli : LinearIndependent ℂ (fun k : Fin N ↦ δ k.1) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc k
    have hpt := congrArg (fun f : C(OnePoint ℕ, CStarMatrix (Fin 2) (Fin 2) ℂ) ↦
      f (OnePoint.some k.1)) hc
    rw [ContinuousMap.coe_sum, Finset.sum_apply, Finset.sum_eq_single k] at hpt
    · simp only [δ, ContinuousMap.coe_smul, Pi.smul_apply, ContinuousMap.coe_mk,
        ContinuousMap.zero_apply] at hpt
      have h00 := congrArg (fun M : CStarMatrix (Fin 2) (Fin 2) ℂ ↦ M 0 0) hpt
      simpa using h00
    · intro j _ hjk
      have hne : k.1 ≠ j.1 := fun h ↦ hjk (Fin.ext h.symm)
      simp [δ, hne]
    · intro hk; exact absurd (Finset.mem_univ k) hk
  have hcard := hli.fintype_card_le_finrank
  rw [Fintype.card_fin] at hcard
  omega

/-- `C(OnePoint ℕ, CStarMatrix (Fin 2) (Fin 2) ℂ)` is noncommutative. -/
theorem not_comm_continuousMap_onePoint_nat_cstarMatrix_two :
    ∃ f g : C(OnePoint ℕ, CStarMatrix (Fin 2) (Fin 2) ℂ), f * g ≠ g * f := by
  let A : CStarMatrix (Fin 2) (Fin 2) ℂ := CStarMatrix.stdBasis (0 : Fin 2) 1
  let B : CStarMatrix (Fin 2) (Fin 2) ℂ := CStarMatrix.stdBasis (1 : Fin 2) 0
  refine ⟨ContinuousMap.const (OnePoint ℕ) A, ContinuousMap.const (OnePoint ℕ) B, fun h ↦ ?_⟩
  have h00 := congrArg (fun f : C(OnePoint ℕ, CStarMatrix (Fin 2) (Fin 2) ℂ) ↦ f ∞ 0 0) h
  change (A * B) 0 0 = (B * A) 0 0 at h00
  simp [A, B, CStarMatrix.stdBasis_mul] at h00

end ConcreteWitnesses

end CStarAlgebra

end PaperLib
