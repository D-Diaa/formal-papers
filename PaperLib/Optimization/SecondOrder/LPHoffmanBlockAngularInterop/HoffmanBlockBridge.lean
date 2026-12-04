module

public import PaperLib.Optimization.LinearProgramming.BasicFeasible
public import PaperLib.Optimization.LinearProgramming.BasicSolutions
public import PaperLib.Optimization.LinearProgramming.BlockAngular
public import PaperLib.Optimization.Convex.HoffmanConstant

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sigma
import Mathlib.Data.Finset.Sum
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Interoperability Bridge: Row Bases, Hoffman Surjective Index Sets, and Block-Angular Systems

This module connects three linear-programming foundations inside
`namespace PaperLib.Optimization.LPBasisHoffmanBlockInterop`:

1. **Row bases and Hoffman surjective index sets**: every row basis `LinearProgramming.IsRowBasis`
   lies in Hoffman's surjective family `LinearProgramming.IsHoffmanSurjectiveIndexSet`, is maximal
   among linearly independent row subsets, extends by a non-basis row `p ∉ B` inside `𝒥(A)` iff
   some basis coordinate `hB.rowCoords (A p) i` is strictly positive, is inclusion-maximal in
   `𝒥(A)` iff all external row coordinates are nonpositive, and every maximal Hoffman-surjective
   set spans the full row space and contains a row basis under full column rank.
2. **Assembled block-angular matrix and Schur-complement basis / basic-solution split**: defines
   `blockAngularMatrix M B M₀` and `packBlockVec y y₀`, equates matrix-vector multiplication with
   `LinearProgramming.IsBlockAngularSol`, proves that full-matrix row-basis invertibility reduces
   to the Schur complement under `LinearProgramming.IsBlockInvertible`, lifts Schur-complement
   basic solutions and unique splits to `LinearProgramming.IsBasicSolution`, and decouples basic
   solutions when linking blocks vanish (`B = 0`).
3. **Decoupled and block-invertible Hoffman surjective sets and Hoffman constants**: characterizes
   `IsHoffmanSurjectiveIndexSet` on decoupled block-angular matrices as a Cartesian product across
   blocks and linking rows, establishes full Hoffman surjectivity for coupled invertible systems
   with nonsingular Schur complement, and proves exact Hoffman-constant bounds and the maximum
   formula in the decoupled regime.
4. **Concrete two-block simplex, sharpness, and negative witnesses**: constructs a coupled
   two-block nonnegative witness certifying all basis, Schur, basic-solution, and Hoffman
   predicates simultaneously, alongside sharp `Fin 2` separation witnesses.

All declarations are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

- Row bases & Hoffman surjective sets: `isRowBasis_isHoffmanSurjectiveIndexSet_simp`,
  `isRowBasis_maximal_linearIndependent_hoffmanSurjective`,
  `isRowBasis_insert_hoffmanSurjective_iff`, `isRowBasis_maximal_hoffmanSurjective_iff`,
  `isRowBasis_hoffmanSubsetModulus_pos`, `isRowBasis_inv_hoffmanSubsetModulus_le_hoffmanConstant`,
  `maximalHoffmanSurjective_span_eq`, `maximalHoffmanSurjective_contains_rowBasis`,
  `maximalHoffmanSurjective_contains_rowBasis_of_injective`,
  `exists_maximalHoffmanSurjective_superset`.
- Assembled block-angular matrix & Schur basis split: `blockAngularMatrix`, `packBlockVec`,
  `blockAngularMatrix_mulVec_packBlockVec_eq_iff`, `isRowBasis_univ_of_isBlockInvertible_block`,
  `isRowBasis_blockAngularMatrix_univ_iff`, `blockAngular_blockInvertible_basicSol_split`,
  `blockAngular_blockInvertible_isBasicSolution_of_schur`,
  `blockAngular_zeroLinking_isBasicSolution_iff`.
- Block-angular Hoffman surjectivity & constants: `blockAngular_decoupled_hoffmanSurjective_prod`,
  `blockAngular_decoupled_blockInvertible_hoffmanSurjective_iff`,
  `blockAngular_coupled_blockInvertible_hoffmanSurjective_of_schur`,
  `hoffmanConstant_blockAngular_zeroLinking_ge_block`,
  `hoffmanConstant_blockAngular_zeroLinking_ge_linking`,
  `hoffmanConstant_blockAngular_zeroLinking_le_of_bounds`,
  `hoffmanConstant_blockAngular_zeroLinking_eq_max`.
- Witnesses: `exists_isRowBasis_strictly_contained_in_hoffmanSurjective_fin2`,
  `exists_isRowBasis_maximal_hoffmanSurjective_fin2`,
  `exists_not_blockAngular_hoffmanSurjective_singularSchur_fin2`.
-/

public section

open scoped Matrix

namespace PaperLib.Optimization.LPBasisHoffmanBlockInterop

/-! ### 1. Row bases and Hoffman surjective index sets -/

section RowBasisHoffman

variable {m n : Type*} [Fintype n] {A : Matrix m n ℝ}

omit [Fintype n] in
private lemma sum_insert_subtype_smul [DecidableEq m] {S : Finset m} {p : m} (hp : p ∉ S)
    (v : ↥(insert p S) → ℝ) (f : m → (n → ℝ)) :
    (∑ j : ↥(insert p S), v j • f j.1) =
      v ⟨p, Finset.mem_insert_self p S⟩ • f p +
        ∑ i : S, v ⟨i.1, Finset.mem_insert_of_mem i.2⟩ • f i.1 := by
  let g : m → (n → ℝ) := fun x ↦ if hx : x ∈ insert p S then v ⟨x, hx⟩ • f x else 0
  have h1 : (∑ j : ↥(insert p S), v j • f j.1) = ∑ x ∈ insert p S, g x := by
    rw [← Finset.sum_attach (insert p S) g]
    exact Finset.sum_congr rfl fun j _ ↦ by dsimp only [g]; rw [dite_eq_left j.2]
  rw [h1, Finset.sum_insert hp]
  have hgp : g p = v ⟨p, Finset.mem_insert_self p S⟩ • f p := by simp [g]
  have hgS : ∑ x ∈ S, g x = ∑ i : S, v ⟨i.1, Finset.mem_insert_of_mem i.2⟩ • f i.1 := by
    rw [← Finset.sum_attach S g]
    exact Finset.sum_congr rfl fun i _ ↦ by
      dsimp only [g]; rw [dite_eq_left (Finset.mem_insert_of_mem i.2)]
  rw [hgp, hgS]

/-- Every row basis `B` of a real matrix `A` belongs to Hoffman's surjective family `𝒥(A)`. -/
theorem isRowBasis_isHoffmanSurjectiveIndexSet_simp {B : Finset m}
    (hB : LinearProgramming.IsRowBasis A B) :
    LinearProgramming.IsHoffmanSurjectiveIndexSet A B :=
  LinearProgramming.isHoffmanSurjectiveIndexSet_of_linearIndependent hB.linearIndependent

/-- A row basis `B` is inclusion-maximal among linearly independent row subsets of `A`. -/
theorem isRowBasis_maximal_linearIndependent_hoffmanSurjective {B J : Finset m}
    (hB : LinearProgramming.IsRowBasis A B) (hBJ : B ⊆ J)
    (hli : LinearIndependent ℝ (fun j : J ↦ A j.1)) : J = B := by
  have hcard : J.card ≤ B.card := by
    have h1 := hli.fintype_card_le_finrank
    rwa [Fintype.card_coe, Module.finrank_pi, ← hB.card_eq] at h1
  exact (Finset.eq_of_subset_of_card_le hBJ hcard).symm

/-- Adjoining a non-basis row `p ∉ B` to a row basis `B` stays in Hoffman's surjective family
`𝒥(A)` if and only if at least one basis coordinate `hB.rowCoords (A p) i` is strictly positive. -/
theorem isRowBasis_insert_hoffmanSurjective_iff [DecidableEq m] {B : Finset m}
    (hB : LinearProgramming.IsRowBasis A B) {p : m} (hp : p ∉ B) :
    LinearProgramming.IsHoffmanSurjectiveIndexSet A (insert p B) ↔
      ∃ i : B, 0 < hB.rowCoords (A p) i := by
  rw [LinearProgramming.isHoffmanSurjectiveIndexSet_iff_not_exists_dual]
  constructor
  · intro hno
    by_contra hle; push Not at hle
    let v : ↥(insert p B) → ℝ := fun j ↦
      if hj : j.1 = p then 1
      else -hB.rowCoords (A p) ⟨j.1, (Finset.mem_insert.mp j.2).resolve_left hj⟩
    refine hno ⟨v, fun j ↦ ?_, fun hz ↦ ?_, ?_⟩
    · dsimp only [v]; split_ifs with hj
      · exact zero_le_one
      · exact neg_nonneg.mpr (hle ⟨j.1, (Finset.mem_insert.mp j.2).resolve_left hj⟩)
    · have h1 := congrFun hz ⟨p, Finset.mem_insert_self p B⟩; simp [v] at h1
    · rw [sum_insert_subtype_smul hp v A]
      have hvp : v ⟨p, Finset.mem_insert_self p B⟩ = 1 := by simp [v]
      have hvB : (∑ i : B, v ⟨i.1, Finset.mem_insert_of_mem i.2⟩ • A i.1) =
          -∑ i : B, hB.rowCoords (A p) i • A i.1 := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hip : i.1 ≠ p := fun h ↦ hp (h ▸ i.2)
        simp [v, hip]
      rw [hvp, one_smul, hvB, hB.sum_rowCoords_smul (A p), add_neg_cancel]
  · rintro ⟨i₀, hi₀⟩ ⟨v, hv0, hvne, hvsum⟩
    let vp : ℝ := v ⟨p, Finset.mem_insert_self p B⟩
    let vB : B → ℝ := fun i ↦ v ⟨i.1, Finset.mem_insert_of_mem i.2⟩
    rw [sum_insert_subtype_smul hp v A] at hvsum
    have hAp : vp • A p = ∑ i : B, (vp * hB.rowCoords (A p) i) • A i.1 := by
      conv_lhs => rw [← hB.sum_rowCoords_smul (A p)]
      rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ smul_smul _ _ _
    have hcomb : ∑ i : B, (vp * hB.rowCoords (A p) i + vB i) • A i.1 = 0 := by
      change vp • A p + ∑ i : B, vB i • A i.1 = 0 at hvsum
      rw [hAp, ← Finset.sum_add_distrib] at hvsum
      simpa only [add_smul] using hvsum
    have hcoeff := Fintype.linearIndependent_iff.mp hB.linearIndependent _ hcomb
    have hvp0 : vp = 0 := by
      have hi := hcoeff i₀
      nlinarith [hv0 ⟨p, Finset.mem_insert_self p B⟩, hv0 ⟨i₀.1, Finset.mem_insert_of_mem i₀.2⟩]
    refine hvne (funext fun ⟨x, hx⟩ ↦ ?_)
    by_cases hxp : x = p
    · subst hxp; exact hvp0
    · have hi := hcoeff ⟨x, (Finset.mem_insert.mp hx).resolve_left hxp⟩
      rwa [hvp0, zero_mul, zero_add] at hi

/-- Inclusion-maximality characterization of a row basis `B` inside Hoffman's surjective family
`𝒥(A)`: `B` is maximal in `𝒥(A)` if and only if every external row `A p` (`p ∉ B`) has all
coordinates nonpositive in the row basis `B`. -/
theorem isRowBasis_maximal_hoffmanSurjective_iff {B : Finset m}
    (hB : LinearProgramming.IsRowBasis A B) :
    (∀ J : Finset m, B ⊆ J → LinearProgramming.IsHoffmanSurjectiveIndexSet A J → J = B) ↔
      ∀ p, p ∉ B → ∀ i : B, hB.rowCoords (A p) i ≤ 0 := by
  classical
  constructor
  · intro hmax p hp i
    by_contra hgt; push Not at hgt
    have heq := hmax (insert p B) (Finset.subset_insert p B)
      ((isRowBasis_insert_hoffmanSurjective_iff hB hp).mpr ⟨i, hgt⟩)
    exact hp (heq ▸ Finset.mem_insert_self p B)
  · intro hle J hBJ hJ
    refine Finset.Subset.antisymm (fun p hpJ ↦ by_contra fun hpB ↦ ?_) hBJ
    obtain ⟨i, hi⟩ := (isRowBasis_insert_hoffmanSurjective_iff hB hpB).mp
      (LinearProgramming.isHoffmanSurjectiveIndexSet_mono
        (Finset.insert_subset_iff.mpr ⟨hpJ, hBJ⟩) hJ)
    exact not_lt_of_ge (hle p hpB i) hi

/-- Every row basis of a matrix with nonempty column type has strictly positive Hoffman subset
modulus. -/
theorem isRowBasis_hoffmanSubsetModulus_pos [Nonempty n] {B : Finset m}
    (hB : LinearProgramming.IsRowBasis A B) :
    0 < LinearProgramming.hoffmanSubsetModulus A B :=
  LinearProgramming.hoffmanSubsetModulus_pos
    (Finset.card_pos.mp (hB.card_eq.symm ▸ Fintype.card_pos))
    (isRowBasis_isHoffmanSurjectiveIndexSet_simp hB)

/-- For a matrix with finite rows and nonempty columns, the reciprocal Hoffman subset modulus of
every row basis `B` is bounded above by the Hoffman constant `H(A)`. -/
theorem isRowBasis_inv_hoffmanSubsetModulus_le_hoffmanConstant [Fintype m] [Nonempty n]
    {B : Finset m} (hB : LinearProgramming.IsRowBasis A B) :
    (LinearProgramming.hoffmanSubsetModulus A B)⁻¹ ≤ LinearProgramming.hoffmanConstant A :=
  LinearProgramming.inv_hoffmanSubsetModulus_le_hoffmanConstant A
    (Finset.card_pos.mp (hB.card_eq.symm ▸ Fintype.card_pos))
    (isRowBasis_isHoffmanSurjectiveIndexSet_simp hB)

omit [Fintype n] in
private lemma mem_span_of_coeff_ne_zero {S : Finset m} {p : m} {vp : ℝ} {vS : S → ℝ}
    (hvp : vp ≠ 0) (hsum : vp • A p + ∑ j : S, vS j • A j.1 = 0) :
    A p ∈ Submodule.span ℝ (Set.range fun j : S ↦ A j.1) := by
  have hAp : A p = ∑ j : S, (-(vp⁻¹ * vS j)) • A j.1 := by
    have h1 : vp • A p = -∑ j : S, vS j • A j.1 := eq_neg_of_add_eq_zero_left hsum
    calc A p = vp⁻¹ • (vp • A p) := by rw [inv_smul_smul₀ hvp]
      _ = vp⁻¹ • (-∑ j : S, vS j • A j.1) := by rw [h1]
      _ = ∑ j : S, (-(vp⁻¹ * vS j)) • A j.1 := by
          rw [smul_neg, Finset.smul_sum, ← Finset.sum_neg_distrib]
          exact Finset.sum_congr rfl fun _ _ ↦ by rw [smul_smul, neg_smul]
  rw [hAp]
  exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

/-- Every inclusion-maximal Hoffman-surjective row-index subset `J ∈ 𝒥(A)` spans the entire row
space of `A`. -/
theorem maximalHoffmanSurjective_span_eq {J : Finset m}
    (hJ : LinearProgramming.IsHoffmanSurjectiveIndexSet A J)
    (hmax : ∀ J' : Finset m, J ⊆ J' →
      LinearProgramming.IsHoffmanSurjectiveIndexSet A J' → J' = J) :
    Submodule.span ℝ (Set.range fun j : J ↦ A j.1) =
      Submodule.span ℝ (Set.range fun i : m ↦ A i) := by
  classical
  refine le_antisymm
    (Submodule.span_mono (by rintro _ ⟨j, rfl⟩; exact ⟨j.1, rfl⟩))
    (Submodule.span_le.mpr ?_)
  rintro _ ⟨p, rfl⟩
  by_cases hp : p ∈ J
  · exact Submodule.subset_span ⟨⟨p, hp⟩, rfl⟩
  · have hnot : ¬ LinearProgramming.IsHoffmanSurjectiveIndexSet A (insert p J) := fun hins ↦
      hp (hmax (insert p J) (Finset.subset_insert p J) hins ▸ Finset.mem_insert_self p J)
    rw [LinearProgramming.isHoffmanSurjectiveIndexSet_iff_not_exists_dual] at hnot
    push Not at hnot
    obtain ⟨v, hv0, hvne, hvsum⟩ := hnot
    rw [sum_insert_subtype_smul hp v A] at hvsum
    let vp : ℝ := v ⟨p, Finset.mem_insert_self p J⟩
    let vJ : J → ℝ := fun j ↦ v ⟨j.1, Finset.mem_insert_of_mem j.2⟩
    have hvp_ne : vp ≠ 0 := fun hvp0 ↦ by
      have hvJ_ne : vJ ≠ 0 := fun hvJ0 ↦ hvne (funext fun ⟨x, hx⟩ ↦ by
        by_cases hxp : x = p
        · subst hxp; exact hvp0
        · exact congrFun hvJ0 ⟨x, (Finset.mem_insert.mp hx).resolve_left hxp⟩)
      have hvJ_sum : (∑ j : J, vJ j • A j.1) = 0 := by
        change vp • A p + ∑ j : J, vJ j • A j.1 = 0 at hvsum
        rwa [hvp0, zero_smul, zero_add] at hvsum
      exact (LinearProgramming.isHoffmanSurjectiveIndexSet_iff_not_exists_dual A J).mp hJ
        ⟨vJ, fun j ↦ hv0 ⟨j.1, Finset.mem_insert_of_mem j.2⟩, hvJ_ne, hvJ_sum⟩
    exact mem_span_of_coeff_ne_zero hvp_ne hvsum

omit [Fintype n] in
private lemma linearIndependent_insert_of_notMem_span [DecidableEq m] {B : Finset m} {p : m}
    (hli : LinearIndependent ℝ (fun i : B ↦ A i.1))
    (hp : A p ∉ Submodule.span ℝ (Set.range fun i : B ↦ A i.1)) :
    LinearIndependent ℝ (fun i : ↥(insert p B) ↦ A i.1) := by
  have hpB : p ∉ B := fun h ↦ hp (Submodule.subset_span ⟨⟨p, h⟩, rfl⟩)
  rw [Fintype.linearIndependent_iff]
  intro g hg
  rw [sum_insert_subtype_smul hpB g A] at hg
  let gp : ℝ := g ⟨p, Finset.mem_insert_self p B⟩
  let gB : B → ℝ := fun i ↦ g ⟨i.1, Finset.mem_insert_of_mem i.2⟩
  have hgp0 : gp = 0 := by_contra fun hne ↦ hp (mem_span_of_coeff_ne_zero hne hg)
  have hgB0 : ∀ i : B, gB i = 0 := by
    change gp • A p + ∑ i : B, gB i • A i.1 = 0 at hg
    rw [hgp0, zero_smul, zero_add] at hg
    exact Fintype.linearIndependent_iff.mp hli gB hg
  intro ⟨x, hx⟩
  by_cases hxp : x = p
  · subst hxp; exact hgp0
  · exact hgB0 ⟨x, (Finset.mem_insert.mp hx).resolve_left hxp⟩

/-- If `A` has full column rank (`Submodule.span ℝ (Set.range fun i : m ↦ A i) = ⊤`), then every
inclusion-maximal Hoffman-surjective row subset `J ∈ 𝒥(A)` contains a row basis `B ⊆ J`. -/
theorem maximalHoffmanSurjective_contains_rowBasis {J : Finset m}
    (hfull : Submodule.span ℝ (Set.range fun i : m ↦ A i) = ⊤)
    (hJ : LinearProgramming.IsHoffmanSurjectiveIndexSet A J)
    (hmax : ∀ J' : Finset m, J ⊆ J' →
      LinearProgramming.IsHoffmanSurjectiveIndexSet A J' → J' = J) :
    ∃ B : Finset m, B ⊆ J ∧ LinearProgramming.IsRowBasis A B := by
  classical
  have hspanJ : Submodule.span ℝ (Set.range fun j : J ↦ A j.1) = ⊤ :=
    (maximalHoffmanSurjective_span_eq hJ hmax).trans hfull
  let S : Finset (Finset m) :=
    J.powerset.filter fun B ↦ LinearIndependent ℝ (fun i : B ↦ A i.1)
  have hempty_mem : (∅ : Finset m) ∈ S :=
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset J),
      linearIndependent_empty_type⟩
  obtain ⟨B, hBS, hBmax⟩ := S.exists_max_image Finset.card ⟨∅, hempty_mem⟩
  obtain ⟨hBJ_pow, hBli⟩ := Finset.mem_filter.mp hBS
  have hBJ : B ⊆ J := Finset.mem_powerset.mp hBJ_pow
  have hspanB : Submodule.span ℝ (Set.range fun i : B ↦ A i.1) = ⊤ := by
    rw [← hspanJ]
    refine le_antisymm (Submodule.span_mono (by rintro _ ⟨i, rfl⟩; exact ⟨⟨i.1, hBJ i.2⟩, rfl⟩))
      (Submodule.span_le.mpr fun _ ⟨j, hj⟩ ↦ hj ▸ by_contra fun hnotmem ↦ ?_)
    have hjB : j.1 ∉ B := fun h ↦ hnotmem (Submodule.subset_span ⟨⟨j.1, h⟩, rfl⟩)
    have hle := hBmax (insert j.1 B) (Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (Finset.insert_subset_iff.mpr ⟨j.2, hBJ⟩),
        linearIndependent_insert_of_notMem_span hBli hnotmem⟩)
    rw [Finset.card_insert_of_notMem hjB] at hle; omega
  have hcard : B.card = Fintype.card n := by
    have h1 := Module.finrank_eq_card_basis (Module.Basis.mk hBli hspanB.ge)
    rw [Module.finrank_pi, Fintype.card_coe] at h1; exact h1.symm
  exact ⟨B, hBJ, hcard, hBli⟩

/-- Corollary of `maximalHoffmanSurjective_contains_rowBasis` when `A.mulVecLin` is injective:
every inclusion-maximal Hoffman-surjective row subset `J ∈ 𝒥(A)` contains a row basis `B ⊆ J`. -/
theorem maximalHoffmanSurjective_contains_rowBasis_of_injective {J : Finset m}
    (hinj : Function.Injective A.mulVecLin)
    (hJ : LinearProgramming.IsHoffmanSurjectiveIndexSet A J)
    (hmax : ∀ J' : Finset m, J ⊆ J' →
      LinearProgramming.IsHoffmanSurjectiveIndexSet A J' → J' = J) :
    ∃ B : Finset m, B ⊆ J ∧ LinearProgramming.IsRowBasis A B := by
  classical
  have hfull : Submodule.span ℝ (Set.range fun i : m ↦ A i) = ⊤ := by
    let S : Submodule ℝ (n → ℝ) := Submodule.span ℝ (Set.range fun i : m ↦ A i)
    by_contra hne
    obtain ⟨v, -, hvS⟩ := IsConcreteLE.exists_of_lt (lt_top_iff_ne_top.mpr hne)
    have hvq : S.mkQ v ≠ 0 := fun h0 ↦ hvS ((Submodule.Quotient.mk_eq_zero S).mp h0)
    obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_eq_one ℝ hvq
    let ψ : Module.Dual ℝ (n → ℝ) := φ.comp S.mkQ
    let x : n → ℝ := fun k ↦ ψ (Pi.single k 1)
    have hψ : ∀ u : n → ℝ, u ⬝ᵥ x = ψ u := fun u ↦ by
      conv_rhs => rw [pi_eq_sum_univ' u]
      simp [x, dotProduct]
    have hAx : A.mulVecLin x = 0 := funext fun i ↦ by
      change A i ⬝ᵥ x = 0
      rw [hψ (A i)]
      have hi : A i ∈ S := Submodule.subset_span ⟨i, rfl⟩
      simp only [ψ, LinearMap.comp_apply, Submodule.mkQ_apply,
        (Submodule.Quotient.mk_eq_zero S).mpr hi, map_zero]
    have hx0 : x = 0 := hinj (hAx.trans (map_zero A.mulVecLin).symm)
    have hv0 : ψ v = 0 := by rw [← hψ v, hx0, dotProduct_zero]
    have hv1 : ψ v = 1 := hφ
    linarith
  exact maximalHoffmanSurjective_contains_rowBasis hfull hJ hmax

/-- Over a finite row index type `m`, every Hoffman-surjective row subset `I ∈ 𝒥(A)` is contained
in an inclusion-maximal Hoffman-surjective row subset `J ∈ 𝒥(A)`. -/
theorem exists_maximalHoffmanSurjective_superset [Finite m] {I : Finset m}
    (hI : LinearProgramming.IsHoffmanSurjectiveIndexSet A I) :
    ∃ J : Finset m, I ⊆ J ∧ LinearProgramming.IsHoffmanSurjectiveIndexSet A J ∧
      ∀ J' : Finset m, J ⊆ J' →
        LinearProgramming.IsHoffmanSurjectiveIndexSet A J' → J' = J := by
  classical
  cases nonempty_fintype m
  let S : Finset (Finset m) :=
    Finset.univ.filter fun J : Finset m ↦
      I ⊆ J ∧ LinearProgramming.IsHoffmanSurjectiveIndexSet A J
  obtain ⟨J, hJS, hJmax⟩ := S.exists_max_image Finset.card
    ⟨I, Finset.mem_filter.mpr ⟨Finset.mem_univ I, Finset.Subset.rfl, hI⟩⟩
  obtain ⟨-, hIJ, hJ⟩ := Finset.mem_filter.mp hJS
  refine ⟨J, hIJ, hJ, fun J' hJJ' hJ' ↦ ?_⟩
  exact (Finset.eq_of_subset_of_card_le hJJ'
    (hJmax J' (Finset.mem_filter.mpr ⟨Finset.mem_univ J', hIJ.trans hJJ', hJ'⟩))).symm

end RowBasisHoffman

/-! ### 2. Assembled block-angular matrix and Schur-complement basis / basic-solution split -/

section BlockAngularAssembled

variable {κ m₀ R : Type*} {m : κ → Type*}

/-- The assembled symmetric-border block-angular matrix with diagonal blocks `M k`, linking
columns `B k`, transposed linking rows `(B k)ᵀ`, and bottom-right linking block `M₀`. -/
@[expose]
def blockAngularMatrix [DecidableEq κ] [Zero R]
    (M : ∀ k, Matrix (m k) (m k) R) (B : ∀ k, Matrix (m k) m₀ R) (M₀ : Matrix m₀ m₀ R) :
    Matrix ((Σ k, m k) ⊕ m₀) ((Σ k, m k) ⊕ m₀) R :=
  Matrix.of fun r c ↦
    match r, c with
    | .inl ⟨k₁, i₁⟩, .inl ⟨k₂, i₂⟩ =>
        if h : k₁ = k₂ then M k₁ i₁ (h ▸ i₂) else 0
    | .inl ⟨k, i⟩, .inr j => B k i j
    | .inr i, .inl ⟨k, j⟩ => B k j i
    | .inr i, .inr j => M₀ i j

/-- Definitional unfolding of `blockAngularMatrix`. -/
theorem blockAngularMatrix_def [DecidableEq κ] [Zero R]
    (M : ∀ k, Matrix (m k) (m k) R) (B : ∀ k, Matrix (m k) m₀ R) (M₀ : Matrix m₀ m₀ R) :
    blockAngularMatrix M B M₀ =
      Matrix.of fun r c ↦
        match r, c with
        | .inl ⟨k₁, i₁⟩, .inl ⟨k₂, i₂⟩ =>
            if h : k₁ = k₂ then M k₁ i₁ (h ▸ i₂) else 0
        | .inl ⟨k, i⟩, .inr j => B k i j
        | .inr i, .inl ⟨k, j⟩ => B k j i
        | .inr i, .inr j => M₀ i j := rfl

/-- Diagonal-block entry of `blockAngularMatrix M B M₀`. -/
@[simp, grind =]
theorem blockAngularMatrix_inl_inl_eq [DecidableEq κ] [Zero R]
    (M : ∀ k, Matrix (m k) (m k) R) (B : ∀ k, Matrix (m k) m₀ R) (M₀ : Matrix m₀ m₀ R)
    (k : κ) (i j : m k) :
    blockAngularMatrix M B M₀ (.inl ⟨k, i⟩) (.inl ⟨k, j⟩) = M k i j := by
  simp [blockAngularMatrix_def]

/-- Off-diagonal block entry of `blockAngularMatrix M B M₀` vanishes. -/
@[simp, grind =]
theorem blockAngularMatrix_inl_inl_ne [DecidableEq κ] [Zero R]
    (M : ∀ k, Matrix (m k) (m k) R) (B : ∀ k, Matrix (m k) m₀ R) (M₀ : Matrix m₀ m₀ R)
    {k₁ k₂ : κ} (h : k₁ ≠ k₂) (i : m k₁) (j : m k₂) :
    blockAngularMatrix M B M₀ (.inl ⟨k₁, i⟩) (.inl ⟨k₂, j⟩) = 0 := by
  simp [blockAngularMatrix_def, h]

/-- Upper-right linking entry of `blockAngularMatrix M B M₀`. -/
@[simp, grind =]
theorem blockAngularMatrix_inl_inr [DecidableEq κ] [Zero R]
    (M : ∀ k, Matrix (m k) (m k) R) (B : ∀ k, Matrix (m k) m₀ R) (M₀ : Matrix m₀ m₀ R)
    (k : κ) (i : m k) (j : m₀) :
    blockAngularMatrix M B M₀ (.inl ⟨k, i⟩) (.inr j) = B k i j := by
  simp [blockAngularMatrix_def]

/-- Lower-left transposed linking entry of `blockAngularMatrix M B M₀`. -/
@[simp, grind =]
theorem blockAngularMatrix_inr_inl [DecidableEq κ] [Zero R]
    (M : ∀ k, Matrix (m k) (m k) R) (B : ∀ k, Matrix (m k) m₀ R) (M₀ : Matrix m₀ m₀ R)
    (i : m₀) (k : κ) (j : m k) :
    blockAngularMatrix M B M₀ (.inr i) (.inl ⟨k, j⟩) = B k j i := by
  simp [blockAngularMatrix_def]

/-- Lower-right linking-block entry of `blockAngularMatrix M B M₀`. -/
@[simp, grind =]
theorem blockAngularMatrix_inr_inr [DecidableEq κ] [Zero R]
    (M : ∀ k, Matrix (m k) (m k) R) (B : ∀ k, Matrix (m k) m₀ R) (M₀ : Matrix m₀ m₀ R)
    (i j : m₀) :
    blockAngularMatrix M B M₀ (.inr i) (.inr j) = M₀ i j := by
  simp [blockAngularMatrix_def]

/-- Packing a dependent block family `y : ∀ k, m k → R` and a linking vector `y₀ : m₀ → R` into
a single vector on `(Σ k, m k) ⊕ m₀`. -/
@[expose]
def packBlockVec (y : ∀ k, m k → R) (y₀ : m₀ → R) : ((Σ k, m k) ⊕ m₀) → R
  | .inl ⟨k, i⟩ => y k i
  | .inr i => y₀ i

/-- Definitional unfolding of `packBlockVec`. -/
theorem packBlockVec_def (y : ∀ k, m k → R) (y₀ : m₀ → R) :
    packBlockVec y y₀ = fun x ↦
      match x with
      | .inl ⟨k, i⟩ => y k i
      | .inr i => y₀ i := rfl

/-- Evaluation of `packBlockVec` on a block coordinate `.inl ⟨k, i⟩`. -/
@[simp, grind =]
theorem packBlockVec_inl (y : ∀ k, m k → R) (y₀ : m₀ → R) (k : κ) (i : m k) :
    packBlockVec y y₀ (.inl ⟨k, i⟩) = y k i := rfl

/-- Evaluation of `packBlockVec` on a linking coordinate `.inr i`. -/
@[simp, grind =]
theorem packBlockVec_inr (y : ∀ k, m k → R) (y₀ : m₀ → R) (i : m₀) :
    packBlockVec y y₀ (.inr i) = y₀ i := rfl

/-- Injectivity of `packBlockVec`. -/
theorem packBlockVec_inj {y y' : ∀ k, m k → R} {y₀ y₀' : m₀ → R} :
    packBlockVec y y₀ = packBlockVec y' y₀' ↔ y = y' ∧ y₀ = y₀' :=
  ⟨fun h ↦ ⟨funext fun k ↦ funext fun i ↦ by simpa using congrFun h (.inl ⟨k, i⟩),
      funext fun i ↦ by simpa using congrFun h (.inr i)⟩,
   by rintro ⟨rfl, rfl⟩; rfl⟩

/-- Packing zero block and linking vectors yields the zero vector. -/
@[simp]
theorem packBlockVec_zero [Zero R] :
    packBlockVec (0 : ∀ k, m k → R) (0 : m₀ → R) = 0 := by
  funext x; rcases x with ⟨_, _⟩ | _ <;> rfl

private lemma unpack_packBlockVec (z : ((Σ k, m k) ⊕ m₀) → R) :
    packBlockVec (fun k i ↦ z (.inl ⟨k, i⟩)) (fun i ↦ z (.inr i)) = z := by
  funext x; rcases x with ⟨_, _⟩ | _ <;> rfl

private lemma blockAngularMatrix_mulVec_packBlockVec_inl [DecidableEq κ] [Fintype κ]
    [∀ k, Fintype (m k)] [Fintype m₀] [Semiring R]
    (M : ∀ k, Matrix (m k) (m k) R) (B : ∀ k, Matrix (m k) m₀ R) (M₀ : Matrix m₀ m₀ R)
    (y : ∀ k, m k → R) (y₀ : m₀ → R) (k : κ) (i : m k) :
    (blockAngularMatrix M B M₀ *ᵥ packBlockVec y y₀) (.inl ⟨k, i⟩) =
      (M k *ᵥ y k + B k *ᵥ y₀) i := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_sigma,
    Pi.add_apply, packBlockVec_inl, packBlockVec_inr, blockAngularMatrix_inl_inr]
  congr 1
  rw [Finset.sum_eq_single k]
  · exact Finset.sum_congr rfl fun _ _ ↦ by rw [blockAngularMatrix_inl_inl_eq]
  · intro _ _ hk'
    exact Finset.sum_eq_zero fun _ _ ↦ by
      rw [blockAngularMatrix_inl_inl_ne _ _ _ (Ne.symm hk'), zero_mul]
  · intro hk; exact absurd (Finset.mem_univ k) hk

private lemma blockAngularMatrix_mulVec_packBlockVec_inr [DecidableEq κ] [Fintype κ]
    [∀ k, Fintype (m k)] [Fintype m₀] [Semiring R]
    (M : ∀ k, Matrix (m k) (m k) R) (B : ∀ k, Matrix (m k) m₀ R) (M₀ : Matrix m₀ m₀ R)
    (y : ∀ k, m k → R) (y₀ : m₀ → R) (i : m₀) :
    (blockAngularMatrix M B M₀ *ᵥ packBlockVec y y₀) (.inr i) =
      ((∑ k, (B k)ᵀ *ᵥ y k) + M₀ *ᵥ y₀) i := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_sigma,
    Pi.add_apply, Finset.sum_apply, packBlockVec_inl, packBlockVec_inr,
    blockAngularMatrix_inr_inl, blockAngularMatrix_inr_inr, Matrix.transpose_apply]

/-- Matrix-vector multiplication by `blockAngularMatrix M B M₀` on packed vectors is equivalent to
the block-angular system predicate `LinearProgramming.IsBlockAngularSol`. -/
theorem blockAngularMatrix_mulVec_packBlockVec_eq_iff [DecidableEq κ] [Fintype κ]
    [∀ k, Fintype (m k)] [Fintype m₀] [Semiring R]
    {M : ∀ k, Matrix (m k) (m k) R} {B : ∀ k, Matrix (m k) m₀ R} {M₀ : Matrix m₀ m₀ R}
    {r : ∀ k, m k → R} {r₀ : m₀ → R} {y : ∀ k, m k → R} {y₀ : m₀ → R} :
    blockAngularMatrix M B M₀ *ᵥ packBlockVec y y₀ = packBlockVec r r₀ ↔
      LinearProgramming.IsBlockAngularSol M B M₀ r r₀ y y₀ := by
  rw [LinearProgramming.isBlockAngularSol_iff]
  constructor
  · intro h
    refine ⟨fun k ↦ funext fun i ↦ ?_, funext fun i ↦ ?_⟩
    · have hi := congrFun h (.inl ⟨k, i⟩)
      rwa [blockAngularMatrix_mulVec_packBlockVec_inl, packBlockVec_inl] at hi
    · have hi := congrFun h (.inr i)
      rwa [blockAngularMatrix_mulVec_packBlockVec_inr, packBlockVec_inr] at hi
  · rintro ⟨hblk, hlink⟩
    funext x
    rcases x with ⟨k, i⟩ | i
    · rw [blockAngularMatrix_mulVec_packBlockVec_inl, packBlockVec_inl, hblk k]
    · rw [blockAngularMatrix_mulVec_packBlockVec_inr, packBlockVec_inr, hlink]

private lemma isRowBasis_univ_iff_mulVec_injective {α K : Type*} [Fintype α] [Field K]
    {A : Matrix α α K} :
    LinearProgramming.IsRowBasis A Finset.univ ↔ Function.Injective A.mulVec := by
  classical
  constructor
  · intro hA x y hxy
    exact hA.bijective_mulVec.1 (funext fun i ↦ congrFun hxy i.1)
  · intro hinj
    have hsurj : Function.Surjective A.mulVecLin := LinearMap.injective_iff_surjective.mp hinj
    refine ⟨Finset.card_univ, Fintype.linearIndependent_iff.mpr fun g hg i ↦ ?_⟩
    obtain ⟨x, hx⟩ := hsurj (Pi.single i.1 1)
    let v : α → K := fun j ↦ g ⟨j, Finset.mem_univ j⟩
    have hvA : v ᵥ* A = 0 := funext fun k ↦ by
      have hk := congrFun hg k
      simp only [Matrix.vecMul, dotProduct, Pi.zero_apply, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul] at hk ⊢
      rw [← Finset.sum_coe_sort Finset.univ (fun j ↦ v j * A j k)]
      exact hk
    have hdot : v ⬝ᵥ (A *ᵥ x) = 0 := by rw [Matrix.dotProduct_mulVec, hvA, zero_dotProduct]
    have hsingle : v ⬝ᵥ (A *ᵥ x) = v i.1 := by
      change v ⬝ᵥ A.mulVecLin x = v i.1; rw [hx, dotProduct_single, mul_one]
    exact hsingle.symm.trans hdot

/-- Under blockwise invertibility over a field `K`, every diagonal block `M k` has `Finset.univ` as
a row basis. -/
theorem isRowBasis_univ_of_isBlockInvertible_block {K : Type*} [Field K]
    [∀ k, Fintype (m k)] [∀ k, DecidableEq (m k)]
    {M MInv : ∀ k, Matrix (m k) (m k) K}
    (hinv : LinearProgramming.IsBlockInvertible M MInv) :
    ∀ k, LinearProgramming.IsRowBasis (M k) Finset.univ := fun k ↦ by
  rw [isRowBasis_univ_iff_mulVec_injective]
  intro x y hxy
  calc x = (MInv k * M k) *ᵥ x := by rw [hinv.inv_mul k, Matrix.one_mulVec]
    _ = MInv k *ᵥ (M k *ᵥ x) := (Matrix.mulVec_mulVec _ _ _).symm
    _ = MInv k *ᵥ (M k *ᵥ y) := by rw [hxy]
    _ = (MInv k * M k) *ᵥ y := Matrix.mulVec_mulVec _ _ _
    _ = y := by rw [hinv.inv_mul k, Matrix.one_mulVec]

/-- Over a field `K`, under blockwise invertibility of the diagonal blocks, the assembled
block-angular matrix has `Finset.univ` as a row basis if and only if its Schur complement does. -/
theorem isRowBasis_blockAngularMatrix_univ_iff {K : Type*} [Field K]
    [DecidableEq κ] [Fintype κ] [∀ k, Fintype (m k)] [∀ k, DecidableEq (m k)] [Fintype m₀]
    {M MInv : ∀ k, Matrix (m k) (m k) K} {B : ∀ k, Matrix (m k) m₀ K} {M₀ : Matrix m₀ m₀ K}
    (hinv : LinearProgramming.IsBlockInvertible M MInv) :
    LinearProgramming.IsRowBasis (blockAngularMatrix M B M₀) Finset.univ ↔
      LinearProgramming.IsRowBasis (LinearProgramming.schurComplement M₀ B MInv) Finset.univ := by
  rw [isRowBasis_univ_iff_mulVec_injective, isRowBasis_univ_iff_mulVec_injective]
  constructor
  · intro hinj y₀ y₀' hy₀
    have hsol : LinearProgramming.IsBlockAngularSol M B M₀ 0 0
        (LinearProgramming.blockBackSub B MInv 0 (y₀ - y₀')) (y₀ - y₀') :=
      LinearProgramming.isBlockAngularSol_of_mulVec_schurComplement_eq_schurRhs hinv
        (by simp [LinearProgramming.schurRhs_def, Matrix.mulVec_sub, hy₀])
    have hz0 : packBlockVec (LinearProgramming.blockBackSub B MInv 0 (y₀ - y₀')) (y₀ - y₀') = 0 :=
      hinj (by
        rw [Matrix.mulVec_zero, ← packBlockVec_zero, blockAngularMatrix_mulVec_packBlockVec_eq_iff]
        exact hsol)
    rw [← packBlockVec_zero, packBlockVec_inj] at hz0
    exact sub_eq_zero.mp hz0.2
  · intro hinj z₁ z₂ hz
    have hdiff : blockAngularMatrix M B M₀ *ᵥ (z₁ - z₂) = 0 := by
      rw [Matrix.mulVec_sub, hz, sub_self]
    let u : ∀ k, m k → K := fun k i ↦ (z₁ - z₂) (.inl ⟨k, i⟩)
    let u₀ : m₀ → K := fun i ↦ (z₁ - z₂) (.inr i)
    have hpack : packBlockVec u u₀ = z₁ - z₂ := unpack_packBlockVec (z₁ - z₂)
    rw [← hpack, ← packBlockVec_zero, blockAngularMatrix_mulVec_packBlockVec_eq_iff] at hdiff
    have hschur := (LinearProgramming.schurComplement_system_iff hinv).mp hdiff
    have hu₀ : u₀ = 0 := hinj (by
      rw [Matrix.mulVec_zero]; simpa [LinearProgramming.schurRhs_def] using hschur.1)
    have hu : u = 0 := by
      rw [hschur.2, hu₀]; funext k; simp [LinearProgramming.blockBackSub_def]
    exact sub_eq_zero.mp (by rw [← hpack, hu, hu₀, packBlockVec_zero])

/-- **Block-angular Schur-complement basic-solution split.** Over a field `K`, given blockwise
invertibility `IsBlockInvertible M MInv` and a nonsingular Schur complement
`hS : IsRowBasis (schurComplement M₀ B MInv) Finset.univ`:
1. `(y, y₀)` solves the block-angular system if and only if `y₀` is the unique Schur basic solution
   and `y` is recovered by `blockBackSub`;
2. the assembled matrix `blockAngularMatrix M B M₀` has `Finset.univ` as a row basis;
3. the packed Schur-lifted solution is a basic solution of `blockAngularMatrix M B M₀`. -/
theorem blockAngular_blockInvertible_basicSol_split {K : Type*} [Field K]
    [DecidableEq κ] [Fintype κ] [∀ k, Fintype (m k)] [∀ k, DecidableEq (m k)] [Fintype m₀]
    {M MInv : ∀ k, Matrix (m k) (m k) K} {B : ∀ k, Matrix (m k) m₀ K} {M₀ : Matrix m₀ m₀ K}
    {r : ∀ k, m k → K} {r₀ : m₀ → K} {y : ∀ k, m k → K} {y₀ : m₀ → K}
    (hinv : LinearProgramming.IsBlockInvertible M MInv)
    (hS : LinearProgramming.IsRowBasis (LinearProgramming.schurComplement M₀ B MInv) Finset.univ) :
    (LinearProgramming.IsBlockAngularSol M B M₀ r r₀ y y₀ ↔
        y₀ = hS.basicSol (LinearProgramming.schurRhs B MInv r r₀) ∧
          y = LinearProgramming.blockBackSub B MInv r y₀) ∧
      LinearProgramming.IsRowBasis (blockAngularMatrix M B M₀) Finset.univ ∧
      LinearProgramming.IsBasicSolution (blockAngularMatrix M B M₀) (packBlockVec r r₀)
        (packBlockVec
          (LinearProgramming.blockBackSub B MInv r
            (hS.basicSol (LinearProgramming.schurRhs B MInv r r₀)))
          (hS.basicSol (LinearProgramming.schurRhs B MInv r r₀))) := by
  have hS_eq : ∀ v : m₀ → K,
      LinearProgramming.schurComplement M₀ B MInv *ᵥ v =
        LinearProgramming.schurRhs B MInv r r₀ ↔
      v = hS.basicSol (LinearProgramming.schurRhs B MInv r r₀) := fun v ↦
    ⟨fun hv ↦ hS.basicSol_eq_of_forall_eq fun i _ ↦ congrFun hv i,
     fun hv ↦ hv ▸ funext fun i ↦ hS.basicSol_spec _ (Finset.mem_univ i)⟩
  have hfullBasis : LinearProgramming.IsRowBasis (blockAngularMatrix M B M₀) Finset.univ :=
    (isRowBasis_blockAngularMatrix_univ_iff hinv).mpr hS
  refine ⟨by rw [LinearProgramming.schurComplement_system_iff hinv, hS_eq], hfullBasis, ?_⟩
  rw [LinearProgramming.isBasicSolution_iff_eq_zero_of_mulVec_eq_zero]
  refine ⟨?_, fun z hz _ ↦
    isRowBasis_univ_iff_mulVec_injective.mp hfullBasis (hz.trans (Matrix.mulVec_zero _).symm)⟩
  rw [blockAngularMatrix_mulVec_packBlockVec_eq_iff,
    LinearProgramming.schurComplement_system_iff hinv]
  exact ⟨(hS_eq _).mpr rfl, rfl⟩

/-- Lifting a basic solution of the Schur complement system over any commutative ring `R` via
`blockBackSub` yields both a block-angular solution and a basic solution of the assembled matrix
`blockAngularMatrix M B M₀`. -/
theorem blockAngular_blockInvertible_isBasicSolution_of_schur
    [DecidableEq κ] [Fintype κ] [∀ k, Fintype (m k)] [∀ k, DecidableEq (m k)] [Fintype m₀]
    [CommRing R]
    {M MInv : ∀ k, Matrix (m k) (m k) R} {B : ∀ k, Matrix (m k) m₀ R} {M₀ : Matrix m₀ m₀ R}
    {r : ∀ k, m k → R} {r₀ : m₀ → R} {y₀ : m₀ → R}
    (hinv : LinearProgramming.IsBlockInvertible M MInv)
    (hS : LinearProgramming.IsBasicSolution (LinearProgramming.schurComplement M₀ B MInv)
      (LinearProgramming.schurRhs B MInv r r₀) y₀) :
    LinearProgramming.IsBlockAngularSol M B M₀ r r₀
        (LinearProgramming.blockBackSub B MInv r y₀) y₀ ∧
      LinearProgramming.IsBasicSolution (blockAngularMatrix M B M₀) (packBlockVec r r₀)
        (packBlockVec (LinearProgramming.blockBackSub B MInv r y₀) y₀) := by
  have hsol := LinearProgramming.isBlockAngularSol_of_mulVec_schurComplement_eq_schurRhs hinv
    hS.mulVec_eq
  refine ⟨hsol, ?_⟩
  rw [LinearProgramming.isBasicSolution_iff_eq_zero_of_mulVec_eq_zero]
  refine ⟨blockAngularMatrix_mulVec_packBlockVec_eq_iff.mpr hsol, fun z hz hsupp ↦ ?_⟩
  let u : ∀ k, m k → R := fun k i ↦ z (.inl ⟨k, i⟩)
  let u₀ : m₀ → R := fun i ↦ z (.inr i)
  have hpack : packBlockVec u u₀ = z := unpack_packBlockVec z
  rw [← hpack, ← packBlockVec_zero, blockAngularMatrix_mulVec_packBlockVec_eq_iff] at hz
  have hschur := (LinearProgramming.schurComplement_system_iff hinv).mp hz
  have hu₀ : u₀ = 0 :=
    (LinearProgramming.isBasicSolution_iff_eq_zero_of_mulVec_eq_zero.mp hS).2 u₀
      (by simpa [LinearProgramming.schurRhs_def] using hschur.1)
      fun j hj ↦ by simpa [u₀] using hsupp (.inr j) hj
  have hu : u = 0 := by
    rw [hschur.2, hu₀]; funext k; simp [LinearProgramming.blockBackSub_def]
  rw [← hpack, hu, hu₀, packBlockVec_zero]

/-- Exact basic-solution decoupling when all linking blocks vanish (`B = 0`) over any commutative
ring `R`. -/
theorem blockAngular_zeroLinking_isBasicSolution_iff
    [DecidableEq κ] [Fintype κ] [∀ k, Fintype (m k)] [Fintype m₀] [CommRing R]
    {M : ∀ k, Matrix (m k) (m k) R} {M₀ : Matrix m₀ m₀ R}
    {r : ∀ k, m k → R} {r₀ : m₀ → R} {y : ∀ k, m k → R} {y₀ : m₀ → R} :
    LinearProgramming.IsBasicSolution
        (blockAngularMatrix M (0 : ∀ k, Matrix (m k) m₀ R) M₀)
        (packBlockVec r r₀) (packBlockVec y y₀) ↔
      (∀ k, LinearProgramming.IsBasicSolution (M k) (r k) (y k)) ∧
        LinearProgramming.IsBasicSolution M₀ r₀ y₀ := by
  simp only [LinearProgramming.isBasicSolution_iff_eq_zero_of_mulVec_eq_zero,
    blockAngularMatrix_mulVec_packBlockVec_eq_iff,
    LinearProgramming.isBlockAngularSol_zero_linking_iff]
  constructor
  · rintro ⟨⟨hblk, hlink⟩, hnull⟩
    refine ⟨fun k ↦ ⟨hblk k, fun u hu hsupp ↦ ?_⟩, ⟨hlink, fun u₀ hu₀ hsupp ↦ ?_⟩⟩
    · let z := packBlockVec (fun k' ↦ if h : k' = k then h ▸ u else 0) (0 : m₀ → R)
      have hz0 : z = 0 := hnull z (by
        rw [← packBlockVec_zero, blockAngularMatrix_mulVec_packBlockVec_eq_iff,
          LinearProgramming.isBlockAngularSol_zero_linking_iff]
        refine ⟨fun k' ↦ ?_, Matrix.mulVec_zero _⟩
        split_ifs with h
        · subst h; exact hu
        · exact Matrix.mulVec_zero _)
        (fun x hx ↦ by
          rcases x with ⟨k', i⟩ | i
          · simp only [z, packBlockVec_inl] at hx ⊢
            split_ifs at hx with h
            · subst h; exact hsupp i hx
            · exact absurd rfl hx
          · simp [z] at hx)
      exact funext fun i ↦ by simpa [z] using congrFun hz0 (.inl ⟨k, i⟩)
    · let z := packBlockVec (0 : ∀ k, m k → R) u₀
      have hz0 : z = 0 := hnull z (by
        rw [← packBlockVec_zero, blockAngularMatrix_mulVec_packBlockVec_eq_iff,
          LinearProgramming.isBlockAngularSol_zero_linking_iff]
        exact ⟨fun _ ↦ Matrix.mulVec_zero _, hu₀⟩)
        (fun x hx ↦ by
          rcases x with ⟨_, _⟩ | i
          · simp [z] at hx
          · exact hsupp i hx)
      exact funext fun i ↦ by simpa [z] using congrFun hz0 (.inr i)
  · rintro ⟨hblk, hlink⟩
    refine ⟨⟨fun k ↦ (hblk k).1, hlink.1⟩, fun z hz hsupp ↦ ?_⟩
    let u : ∀ k, m k → R := fun k i ↦ z (.inl ⟨k, i⟩)
    let u₀ : m₀ → R := fun i ↦ z (.inr i)
    have hpack : packBlockVec u u₀ = z := unpack_packBlockVec z
    rw [← hpack, ← packBlockVec_zero, blockAngularMatrix_mulVec_packBlockVec_eq_iff,
      LinearProgramming.isBlockAngularSol_zero_linking_iff] at hz
    have hu : u = 0 := funext fun k ↦
      (hblk k).2 (u k) (hz.1 k) fun i hi ↦ by simpa [u] using hsupp (.inl ⟨k, i⟩) hi
    have hu₀ : u₀ = 0 := hlink.2 u₀ hz.2 fun i hi ↦ by simpa [u₀] using hsupp (.inr i) hi
    rw [← hpack, hu, hu₀, packBlockVec_zero]

end BlockAngularAssembled

/-! ### 3. Decoupled and block-invertible Hoffman surjective index sets and Hoffman constants -/

section BlockAngularHoffman

variable {κ m₀ : Type*} {m : κ → Type*} [DecidableEq κ] [Fintype κ]
  [∀ k, Fintype (m k)] [Fintype m₀]

/-- **Product characterization of Hoffman surjective index sets for decoupled block-angular
matrices.** When `B = 0`, a product row subset `disjSum (univ.sigma J) J₀` belongs to `𝒥` of the
assembled matrix if and only if each block subset `J k` lies in `𝒥(M k)` and `J₀` lies in
`𝒥(M₀)`. -/
theorem blockAngular_decoupled_hoffmanSurjective_prod
    (M : ∀ k, Matrix (m k) (m k) ℝ) (M₀ : Matrix m₀ m₀ ℝ)
    (J : ∀ k, Finset (m k)) (J₀ : Finset m₀) :
    LinearProgramming.IsHoffmanSurjectiveIndexSet
        (blockAngularMatrix M (0 : ∀ k, Matrix (m k) m₀ ℝ) M₀)
        (Finset.disjSum (Finset.univ.sigma J) J₀) ↔
      (∀ k, LinearProgramming.IsHoffmanSurjectiveIndexSet (M k) (J k)) ∧
        LinearProgramming.IsHoffmanSurjectiveIndexSet M₀ J₀ := by
  let S : Finset ((Σ k, m k) ⊕ m₀) := Finset.disjSum (Finset.univ.sigma J) J₀
  constructor
  · intro hS
    refine ⟨fun k rhs ↦ ?_, fun rhs₀ ↦ ?_⟩
    · let rhsS : S → ℝ := fun
        | ⟨.inl ⟨k', i⟩, hs⟩ =>
            if h : k' = k then
              have hi : i ∈ J k' := (Finset.mem_sigma.mp (Finset.inl_mem_disjSum.mp hs)).2
              rhs ⟨h ▸ i, by subst h; exact hi⟩
            else 0
        | ⟨.inr _, _⟩ => 0
      obtain ⟨x, hx⟩ := hS rhsS
      refine ⟨fun i ↦ x (.inl ⟨k, i⟩), fun i ↦ ?_⟩
      have hxi := hx ⟨.inl ⟨k, i.1⟩,
        Finset.inl_mem_disjSum.mpr (Finset.mem_sigma.mpr ⟨Finset.mem_univ k, i.2⟩)⟩
      rw [← unpack_packBlockVec x, blockAngularMatrix_mulVec_packBlockVec_inl] at hxi
      simpa [rhsS] using hxi
    · let rhsS : S → ℝ := fun
        | ⟨.inl _, _⟩ => 0
        | ⟨.inr i, hs⟩ => rhs₀ ⟨i, Finset.inr_mem_disjSum.mp hs⟩
      obtain ⟨x, hx⟩ := hS rhsS
      refine ⟨fun i ↦ x (.inr i), fun i ↦ ?_⟩
      have hxi := hx ⟨.inr i.1, Finset.inr_mem_disjSum.mpr i.2⟩
      rw [← unpack_packBlockVec x, blockAngularMatrix_mulVec_packBlockVec_inr] at hxi
      simpa [rhsS] using hxi
  · rintro ⟨hM, hM₀⟩ rhs
    choose y hy using fun k ↦ hM k fun i ↦
      rhs ⟨.inl ⟨k, i.1⟩,
        Finset.inl_mem_disjSum.mpr (Finset.mem_sigma.mpr ⟨Finset.mem_univ k, i.2⟩)⟩
    obtain ⟨y₀, hy₀⟩ := hM₀ fun i ↦ rhs ⟨.inr i.1, Finset.inr_mem_disjSum.mpr i.2⟩
    refine ⟨packBlockVec y y₀, fun ⟨x, hs⟩ ↦ ?_⟩
    rcases x with ⟨k, i⟩ | i
    · rw [blockAngularMatrix_mulVec_packBlockVec_inl]
      simpa using hy k ⟨i, (Finset.mem_sigma.mp (Finset.inl_mem_disjSum.mp hs)).2⟩
    · rw [blockAngularMatrix_mulVec_packBlockVec_inr]
      simpa using hy₀ ⟨i, Finset.inr_mem_disjSum.mp hs⟩

/-- Under blockwise invertibility of the diagonal blocks, Hoffman surjectivity of a product row
subset of the decoupled block-angular matrix reduces directly to `M₀` on `J₀`. -/
theorem blockAngular_decoupled_blockInvertible_hoffmanSurjective_iff
    [∀ k, DecidableEq (m k)]
    {M MInv : ∀ k, Matrix (m k) (m k) ℝ} (M₀ : Matrix m₀ m₀ ℝ)
    (J : ∀ k, Finset (m k)) (J₀ : Finset m₀)
    (hinv : LinearProgramming.IsBlockInvertible M MInv) :
    LinearProgramming.IsHoffmanSurjectiveIndexSet
        (blockAngularMatrix M (0 : ∀ k, Matrix (m k) m₀ ℝ) M₀)
        (Finset.disjSum (Finset.univ.sigma J) J₀) ↔
      LinearProgramming.IsHoffmanSurjectiveIndexSet M₀ J₀ := by
  rw [blockAngular_decoupled_hoffmanSurjective_prod]
  exact and_iff_right_iff_imp.mpr fun _ k ↦
    LinearProgramming.isHoffmanSurjectiveIndexSet_mono (Finset.subset_univ (J k))
      (isRowBasis_isHoffmanSurjectiveIndexSet_simp
        (isRowBasis_univ_of_isBlockInvertible_block hinv k))

/-- Under blockwise invertibility and a nonsingular Schur complement, every row subset of the
coupled assembled block-angular matrix `blockAngularMatrix M B M₀` is Hoffman-surjective. -/
theorem blockAngular_coupled_blockInvertible_hoffmanSurjective_of_schur
    [∀ k, DecidableEq (m k)]
    {M MInv : ∀ k, Matrix (m k) (m k) ℝ} {B : ∀ k, Matrix (m k) m₀ ℝ} {M₀ : Matrix m₀ m₀ ℝ}
    (hinv : LinearProgramming.IsBlockInvertible M MInv)
    (hS : LinearProgramming.IsRowBasis (LinearProgramming.schurComplement M₀ B MInv) Finset.univ)
    (J : Finset ((Σ k, m k) ⊕ m₀)) :
    LinearProgramming.IsHoffmanSurjectiveIndexSet (blockAngularMatrix M B M₀) J :=
  LinearProgramming.isHoffmanSurjectiveIndexSet_mono (Finset.subset_univ J)
    (isRowBasis_isHoffmanSurjectiveIndexSet_simp
      ((isRowBasis_blockAngularMatrix_univ_iff hinv).mpr hS))

omit [DecidableEq κ] [∀ k, Fintype (m k)] [Fintype m₀] in
private lemma sum_disjSum_subtype (J : ∀ k, Finset (m k)) (J₀ : Finset m₀)
    (f : ↥(Finset.disjSum (Finset.univ.sigma J) J₀) → ℝ) :
    (∑ s : ↥(Finset.disjSum (Finset.univ.sigma J) J₀), f s) =
      (∑ k : κ, ∑ j : J k, f ⟨.inl ⟨k, j.1⟩,
          Finset.inl_mem_disjSum.mpr (Finset.mem_sigma.mpr ⟨Finset.mem_univ k, j.2⟩)⟩) +
        ∑ j : J₀, f ⟨.inr j.1, Finset.inr_mem_disjSum.mpr j.2⟩ := by
  classical
  let S : Finset ((Σ k, m k) ⊕ m₀) := Finset.disjSum (Finset.univ.sigma J) J₀
  let g : ((Σ k, m k) ⊕ m₀) → ℝ := fun x ↦ if hx : x ∈ S then f ⟨x, hx⟩ else 0
  have h1 : (∑ s : S, f s) = ∑ x ∈ S, g x := by
    rw [← Finset.sum_attach S g]; exact Finset.sum_congr rfl fun s _ ↦ by simp [g, s.2]
  rw [h1, Finset.sum_disjSum, Finset.sum_sigma]
  congr 1
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Finset.sum_attach (J k) (fun i ↦ g (.inl ⟨k, i⟩))]
    exact Finset.sum_congr rfl fun j _ ↦ by
      have hm : (.inl ⟨k, j.1⟩ : (Σ k', m k') ⊕ m₀) ∈ S :=
        Finset.inl_mem_disjSum.mpr (Finset.mem_sigma.mpr ⟨Finset.mem_univ k, j.2⟩)
      simp [g, hm]
  · rw [← Finset.sum_attach J₀ (fun i ↦ g (.inr i))]
    exact Finset.sum_congr rfl fun j _ ↦ by
      have hm : (.inr j.1 : (Σ k', m k') ⊕ m₀) ∈ S := Finset.inr_mem_disjSum.mpr j.2
      simp [g, hm]

private lemma sum_sq_zeroLinking_eq (M : ∀ k, Matrix (m k) (m k) ℝ) (M₀ : Matrix m₀ m₀ ℝ)
    (J : ∀ k, Finset (m k)) (J₀ : Finset m₀)
    (v : ↥(Finset.disjSum (Finset.univ.sigma J) J₀) → ℝ) :
    let S : Finset ((Σ k, m k) ⊕ m₀) := Finset.disjSum (Finset.univ.sigma J) J₀
    let A := blockAngularMatrix M (0 : ∀ k, Matrix (m k) m₀ ℝ) M₀
    let vBlk : ∀ k, J k → ℝ := fun k j ↦
      v ⟨.inl ⟨k, j.1⟩,
        Finset.inl_mem_disjSum.mpr (Finset.mem_sigma.mpr ⟨Finset.mem_univ k, j.2⟩)⟩
    let vLnk : J₀ → ℝ := fun j ↦ v ⟨.inr j.1, Finset.inr_mem_disjSum.mpr j.2⟩
    (∑ c : (Σ k, m k) ⊕ m₀, (∑ s : S, v s * A s.1 c) ^ 2) =
      (∑ k : κ, ∑ c : m k, (∑ j : J k, vBlk k j * M k j.1 c) ^ 2) +
        ∑ c : m₀, (∑ j : J₀, vLnk j * M₀ j.1 c) ^ 2 := by
  intro S A vBlk vLnk
  rw [Fintype.sum_sum_type, Fintype.sum_sigma]
  congr 1
  · refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun c _ ↦ congrArg (· ^ 2) ?_
    rw [sum_disjSum_subtype J J₀ (fun s ↦ v s * A s.1 (.inl ⟨k, c⟩))]
    have hlnk0 : (∑ j : J₀, vLnk j * A (.inr j.1) (.inl ⟨k, c⟩)) = 0 :=
      Finset.sum_eq_zero fun _ _ ↦ by simp [A]
    rw [hlnk0, add_zero, Finset.sum_eq_single k]
    · exact Finset.sum_congr rfl fun _ _ ↦ by simp [A, vBlk]
    · intro k' _ hk'
      exact Finset.sum_eq_zero fun _ _ ↦ by
        rw [show A (.inl ⟨k', _⟩) (.inl ⟨k, c⟩) = 0 from
          blockAngularMatrix_inl_inl_ne _ _ _ hk' _ _, mul_zero]
    · intro hk; exact absurd (Finset.mem_univ k) hk
  · refine Finset.sum_congr rfl fun c _ ↦ congrArg (· ^ 2) ?_
    rw [sum_disjSum_subtype J J₀ (fun s ↦ v s * A s.1 (.inr c))]
    have hblk0 : (∑ k : κ, ∑ j : J k, vBlk k j * A (.inl ⟨k, j.1⟩) (.inr c)) = 0 :=
      Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [A]
    rw [hblk0, zero_add]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp [A, vLnk]

private lemma hoffman_sq_lower_of_const {α : Type*} [Fintype α] {M : Matrix α α ℝ}
    {J : Finset α} {c : ℝ} (hc_pos : 0 < c)
    (hH : LinearProgramming.hoffmanConstant M ≤ c)
    (hJsurj : LinearProgramming.IsHoffmanSurjectiveIndexSet M J)
    (v : J → ℝ) (hv0 : ∀ j, 0 ≤ v j) :
    (c⁻¹) ^ 2 * (∑ j : J, (v j) ^ 2) ≤ ∑ col : α, (∑ j : J, v j * M j.1 col) ^ 2 := by
  by_cases hJne : J.Nonempty
  · have hmod_pos := LinearProgramming.hoffmanSubsetModulus_pos hJne hJsurj
    have hcinv_le : c⁻¹ ≤ LinearProgramming.hoffmanSubsetModulus M J := by
      have h1 := (LinearProgramming.inv_hoffmanSubsetModulus_le_hoffmanConstant M hJne
        hJsurj).trans hH
      simpa using inv_anti₀ (inv_pos.mpr hmod_pos) h1
    have hlin : c⁻¹ * Real.sqrt (∑ j : J, (v j) ^ 2) ≤
        Real.sqrt (∑ col : α, (∑ j : J, v j * M j.1 col) ^ 2) :=
      (mul_le_mul_of_nonneg_right hcinv_le (Real.sqrt_nonneg _)).trans
        (LinearProgramming.hoffmanSubsetModulus_le_mul M J hJne hJsurj v hv0)
    have hsq := pow_le_pow_left₀
      (mul_nonneg (inv_nonneg.mpr hc_pos.le) (Real.sqrt_nonneg _)) hlin 2
    rwa [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)] at hsq
  · rw [Finset.not_nonempty_iff_eq_empty] at hJne
    have h0 : (∑ j : J, (v j) ^ 2) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ False.elim (by simpa [hJne] using j.2)
    rw [h0, mul_zero]; exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- In the decoupled regime (`B = 0`), the Hoffman constant of the assembled block-angular matrix
dominates the Hoffman constant of every diagonal block `M k`. -/
theorem hoffmanConstant_blockAngular_zeroLinking_ge_block
    (M : ∀ k, Matrix (m k) (m k) ℝ) (M₀ : Matrix m₀ m₀ ℝ) (k : κ) :
    LinearProgramming.hoffmanConstant (M k) ≤
      LinearProgramming.hoffmanConstant
        (blockAngularMatrix M (0 : ∀ k', Matrix (m k') m₀ ℝ) M₀) := by
  classical
  rw [LinearProgramming.hoffmanConstant_le_iff]
  refine ⟨LinearProgramming.hoffmanConstant_nonneg _, fun Jk hJne hJsurj ↦ ?_⟩
  let J : ∀ k', Finset (m k') := fun k' ↦ if h : k' = k then h ▸ Jk else ∅
  let S : Finset ((Σ k', m k') ⊕ m₀) := Finset.disjSum (Finset.univ.sigma J) ∅
  have hS_ne : S.Nonempty := by
    obtain ⟨i, hi⟩ := hJne
    refine ⟨.inl ⟨k, i⟩, Finset.inl_mem_disjSum.mpr (Finset.mem_sigma.mpr ⟨Finset.mem_univ k, ?_⟩)⟩
    simpa [J] using hi
  have hS_surj : LinearProgramming.IsHoffmanSurjectiveIndexSet
      (blockAngularMatrix M (0 : ∀ k', Matrix (m k') m₀ ℝ) M₀) S := by
    rw [blockAngular_decoupled_hoffmanSurjective_prod]
    refine ⟨fun k' ↦ ?_, LinearProgramming.isHoffmanSurjectiveIndexSet_empty M₀⟩
    by_cases h : k' = k
    · subst h; simpa [J] using hJsurj
    · simp [J, h]
  have hmod_le : LinearProgramming.hoffmanSubsetModulus
        (blockAngularMatrix M (0 : ∀ k', Matrix (m k') m₀ ℝ) M₀) S ≤
      LinearProgramming.hoffmanSubsetModulus (M k) Jk := by
    obtain ⟨v, hv0, hv1, hveq⟩ :=
      LinearProgramming.exists_unit_nonneg_eq_hoffmanSubsetModulus (M k) hJne hJsurj
    let w : S → ℝ := fun
      | ⟨.inl ⟨k', i⟩, hs⟩ =>
          if h : k' = k then
            v ⟨h ▸ i, by
              have hi := (Finset.mem_sigma.mp (Finset.inl_mem_disjSum.mp hs)).2
              subst h; simpa [J] using hi⟩
          else 0
      | ⟨.inr _, _⟩ => 0
    have hw0 : ∀ s : S, 0 ≤ w s := fun ⟨x, _⟩ ↦ by
      rcases x with ⟨k', i⟩ | i
      · dsimp only [w]
        split_ifs
        · exact hv0 _
        · exact le_rfl
      · exact le_rfl
    have hJk_eq : J k = Jk := by simp [J]
    have hw1 : ∑ s : S, (w s) ^ 2 = 1 := by
      rw [sum_disjSum_subtype J ∅ (fun s ↦ (w s) ^ 2)]
      simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero]
      rw [Finset.sum_eq_single k]
      · rw [← hv1]
        refine Finset.sum_bij (fun j _ ↦ ⟨j.1, hJk_eq ▸ j.2⟩) (fun _ _ ↦ Finset.mem_univ _)
          (fun _ _ _ _ h ↦ Subtype.ext (Subtype.mk.inj h))
          (fun j _ ↦ ⟨⟨j.1, hJk_eq.symm ▸ j.2⟩, Finset.mem_univ _, rfl⟩)
          (fun j _ ↦ by simp [w])
      · intro k' _ hk'
        have hJ0 : J k' = ∅ := by simp [J, hk']
        exact Finset.sum_eq_zero fun j _ ↦ False.elim (by simpa [hJ0] using j.2)
      · intro hk; exact absurd (Finset.mem_univ k) hk
    have hnorm_eq :
        Real.sqrt (∑ c : (Σ k', m k') ⊕ m₀,
            (∑ s : S, w s * blockAngularMatrix M (0 : ∀ k', Matrix (m k') m₀ ℝ) M₀ s.1 c) ^ 2) =
          Real.sqrt (∑ c : m k, (∑ j : Jk, v j * M k j.1 c) ^ 2) := by
      congr 1
      rw [sum_sq_zeroLinking_eq M M₀ J ∅ w]
      simp only [Finset.univ_eq_empty, Finset.sum_empty, zero_pow two_ne_zero,
        Finset.sum_const_zero, add_zero]
      rw [Finset.sum_eq_single k]
      · refine Finset.sum_congr rfl fun c _ ↦ congrArg (· ^ 2) ?_
        refine Finset.sum_bij (fun j _ ↦ ⟨j.1, hJk_eq ▸ j.2⟩) (fun _ _ ↦ Finset.mem_univ _)
          (fun _ _ _ _ h ↦ Subtype.ext (Subtype.mk.inj h))
          (fun j _ ↦ ⟨⟨j.1, hJk_eq.symm ▸ j.2⟩, Finset.mem_univ _, rfl⟩)
          (fun j _ ↦ by simp [w])
      · intro k' _ hk'
        have hJ0 : J k' = ∅ := by simp [J, hk']
        exact Finset.sum_eq_zero fun c _ ↦ by
          have : (∑ j : J k', w ⟨.inl ⟨k', j.1⟩, Finset.inl_mem_disjSum.mpr
              (Finset.mem_sigma.mpr ⟨Finset.mem_univ k', j.2⟩)⟩ * M k' j.1 c) = 0 :=
            Finset.sum_eq_zero fun j _ ↦ False.elim (by simpa [hJ0] using j.2)
          rw [this, zero_pow two_ne_zero]
      · intro hk; exact absurd (Finset.mem_univ k) hk
    have hmul := LinearProgramming.hoffmanSubsetModulus_le_mul _ S hS_ne hS_surj w hw0
    rwa [hw1, Real.sqrt_one, mul_one, hnorm_eq, hveq] at hmul
  exact (inv_anti₀ (LinearProgramming.hoffmanSubsetModulus_pos hS_ne hS_surj) hmod_le).trans
    (LinearProgramming.inv_hoffmanSubsetModulus_le_hoffmanConstant _ hS_ne hS_surj)

/-- In the decoupled regime (`B = 0`), the Hoffman constant of the assembled block-angular matrix
dominates the Hoffman constant of the linking block `M₀`. -/
theorem hoffmanConstant_blockAngular_zeroLinking_ge_linking
    (M : ∀ k, Matrix (m k) (m k) ℝ) (M₀ : Matrix m₀ m₀ ℝ) :
    LinearProgramming.hoffmanConstant M₀ ≤
      LinearProgramming.hoffmanConstant
        (blockAngularMatrix M (0 : ∀ k, Matrix (m k) m₀ ℝ) M₀) := by
  classical
  rw [LinearProgramming.hoffmanConstant_le_iff]
  refine ⟨LinearProgramming.hoffmanConstant_nonneg _, fun J₀ hJne hJsurj ↦ ?_⟩
  let S : Finset ((Σ k, m k) ⊕ m₀) :=
    Finset.disjSum (Finset.univ.sigma fun _ : κ ↦ (∅ : Finset _)) J₀
  have hS_ne : S.Nonempty := by
    obtain ⟨i, hi⟩ := hJne; exact ⟨.inr i, Finset.inr_mem_disjSum.mpr hi⟩
  have hS_surj : LinearProgramming.IsHoffmanSurjectiveIndexSet
      (blockAngularMatrix M (0 : ∀ k, Matrix (m k) m₀ ℝ) M₀) S :=
    (blockAngular_decoupled_hoffmanSurjective_prod M M₀ (fun _ ↦ ∅) J₀).mpr
      ⟨fun k ↦ LinearProgramming.isHoffmanSurjectiveIndexSet_empty (M k), hJsurj⟩
  have hmod_le : LinearProgramming.hoffmanSubsetModulus
        (blockAngularMatrix M (0 : ∀ k, Matrix (m k) m₀ ℝ) M₀) S ≤
      LinearProgramming.hoffmanSubsetModulus M₀ J₀ := by
    obtain ⟨v, hv0, hv1, hveq⟩ :=
      LinearProgramming.exists_unit_nonneg_eq_hoffmanSubsetModulus M₀ hJne hJsurj
    let w : S → ℝ := fun
      | ⟨.inl _, _⟩ => 0
      | ⟨.inr i, hs⟩ => v ⟨i, Finset.inr_mem_disjSum.mp hs⟩
    have hw0 : ∀ s : S, 0 ≤ w s := fun ⟨x, _⟩ ↦ by
      rcases x with ⟨_, _⟩ | _
      · exact le_rfl
      · exact hv0 _
    have hw1 : ∑ s : S, (w s) ^ 2 = 1 := by
      rw [sum_disjSum_subtype (fun _ ↦ ∅) J₀ (fun s ↦ (w s) ^ 2)]
      simpa [w] using hv1
    have hnorm_eq :
        Real.sqrt (∑ c : (Σ k, m k) ⊕ m₀,
            (∑ s : S, w s * blockAngularMatrix M (0 : ∀ k, Matrix (m k) m₀ ℝ) M₀ s.1 c) ^ 2) =
          Real.sqrt (∑ c : m₀, (∑ j : J₀, v j * M₀ j.1 c) ^ 2) := by
      congr 1; rw [sum_sq_zeroLinking_eq M M₀ (fun _ ↦ ∅) J₀ w]; simp [w]
    have hmul := LinearProgramming.hoffmanSubsetModulus_le_mul _ S hS_ne hS_surj w hw0
    rwa [hw1, Real.sqrt_one, mul_one, hnorm_eq, hveq] at hmul
  exact (inv_anti₀ (LinearProgramming.hoffmanSubsetModulus_pos hS_ne hS_surj) hmod_le).trans
    (LinearProgramming.inv_hoffmanSubsetModulus_le_hoffmanConstant _ hS_ne hS_surj)

/-- Upper bound for the Hoffman constant of a decoupled (`B = 0`) block-angular matrix from uniform
upper bounds on all block Hoffman constants `H(M k)` and the linking Hoffman constant `H(M₀)`. -/
theorem hoffmanConstant_blockAngular_zeroLinking_le_of_bounds
    (M : ∀ k, Matrix (m k) (m k) ℝ) (M₀ : Matrix m₀ m₀ ℝ) {c : ℝ}
    (hc0 : 0 ≤ c)
    (hM : ∀ k, LinearProgramming.hoffmanConstant (M k) ≤ c)
    (hM₀ : LinearProgramming.hoffmanConstant M₀ ≤ c) :
    LinearProgramming.hoffmanConstant
        (blockAngularMatrix M (0 : ∀ k, Matrix (m k) m₀ ℝ) M₀) ≤ c := by
  classical
  rw [LinearProgramming.hoffmanConstant_le_iff]
  refine ⟨hc0, fun S hSne hSsurj ↦ ?_⟩
  let J : ∀ k, Finset (m k) :=
    fun k ↦ Finset.univ.filter fun i ↦ (.inl ⟨k, i⟩ : (Σ k', m k') ⊕ m₀) ∈ S
  let J₀ : Finset m₀ := Finset.univ.filter fun i ↦ (.inr i : (Σ k', m k') ⊕ m₀) ∈ S
  have hS_eq : S = Finset.disjSum (Finset.univ.sigma J) J₀ := by
    ext x; rcases x with ⟨k, i⟩ | i <;> simp [J, J₀]
  have hSne' : (Finset.disjSum (Finset.univ.sigma J) J₀).Nonempty := hS_eq ▸ hSne
  have hSsurj' : LinearProgramming.IsHoffmanSurjectiveIndexSet
      (blockAngularMatrix M (0 : ∀ k, Matrix (m k) m₀ ℝ) M₀)
      (Finset.disjSum (Finset.univ.sigma J) J₀) := hS_eq ▸ hSsurj
  rw [hS_eq]
  obtain ⟨hJ_surj, hJ₀_surj⟩ :=
    (blockAngular_decoupled_hoffmanSurjective_prod M M₀ J J₀).mp hSsurj'
  rcases hc0.eq_or_lt with rfl | hc_pos
  · have hM0 : ∀ k, M k = 0 := fun k ↦ LinearProgramming.hoffmanConstant_eq_zero_iff.mp
      (le_antisymm (hM k) (LinearProgramming.hoffmanConstant_nonneg _))
    have hM₀0 : M₀ = 0 := LinearProgramming.hoffmanConstant_eq_zero_iff.mp
      (le_antisymm hM₀ (LinearProgramming.hoffmanConstant_nonneg _))
    have hA0 : blockAngularMatrix M (0 : ∀ k, Matrix (m k) m₀ ℝ) M₀ = 0 := by
      ext r c; rcases r with ⟨k₁, i₁⟩ | i₁ <;> rcases c with ⟨k₂, i₂⟩ | i₂
      · by_cases hk : k₁ = k₂
        · subst hk; simp [hM0 k₁]
        · simp [hk]
      · simp
      · simp
      · simp [hM₀0]
    exact (LinearProgramming.inv_hoffmanSubsetModulus_le_hoffmanConstant _ hSne' hSsurj').trans
      (by rw [hA0, LinearProgramming.hoffmanConstant_zero])
  · obtain ⟨v, hv0, hv1, hveq⟩ := LinearProgramming.exists_unit_nonneg_eq_hoffmanSubsetModulus
      (blockAngularMatrix M (0 : ∀ k, Matrix (m k) m₀ ℝ) M₀) hSne' hSsurj'
    let vBlk : ∀ k, J k → ℝ := fun k j ↦
      v ⟨.inl ⟨k, j.1⟩,
        Finset.inl_mem_disjSum.mpr (Finset.mem_sigma.mpr ⟨Finset.mem_univ k, j.2⟩)⟩
    let vLnk : J₀ → ℝ := fun j ↦ v ⟨.inr j.1, Finset.inr_mem_disjSum.mpr j.2⟩
    have hsq_total :
        (c⁻¹) ^ 2 ≤
          ∑ col : (Σ k, m k) ⊕ m₀,
            (∑ s : ↥(Finset.disjSum (Finset.univ.sigma J) J₀),
              v s * blockAngularMatrix M (0 : ∀ k, Matrix (m k) m₀ ℝ) M₀ s.1 col) ^ 2 := by
      rw [sum_sq_zeroLinking_eq M M₀ J J₀ v]
      have hv_split := sum_disjSum_subtype J J₀ (fun s ↦ (v s) ^ 2)
      rw [hv1] at hv_split
      calc (c⁻¹) ^ 2 = (c⁻¹) ^ 2 * 1 := (mul_one _).symm
        _ = (c⁻¹) ^ 2 * ((∑ k : κ, ∑ j : J k, (vBlk k j) ^ 2) + ∑ j : J₀, (vLnk j) ^ 2) := by
            rw [hv_split]
        _ = (∑ k : κ, (c⁻¹) ^ 2 * ∑ j : J k, (vBlk k j) ^ 2) +
              (c⁻¹) ^ 2 * ∑ j : J₀, (vLnk j) ^ 2 := by rw [mul_add, Finset.mul_sum]
        _ ≤ (∑ k : κ, ∑ col : m k, (∑ j : J k, vBlk k j * M k j.1 col) ^ 2) +
              ∑ col : m₀, (∑ j : J₀, vLnk j * M₀ j.1 col) ^ 2 :=
            add_le_add
              (Finset.sum_le_sum fun k _ ↦
                hoffman_sq_lower_of_const hc_pos (hM k) (hJ_surj k) (vBlk k) fun _ ↦ hv0 _)
              (hoffman_sq_lower_of_const hc_pos hM₀ hJ₀_surj vLnk fun _ ↦ hv0 _)
    have hmod_ge : c⁻¹ ≤ LinearProgramming.hoffmanSubsetModulus
        (blockAngularMatrix M (0 : ∀ k, Matrix (m k) m₀ ℝ) M₀)
        (Finset.disjSum (Finset.univ.sigma J) J₀) := by
      rw [← hveq, ← Real.sqrt_sq (inv_nonneg.mpr hc_pos.le)]
      exact Real.sqrt_le_sqrt hsq_total
    simpa using inv_anti₀ (inv_pos.mpr hc_pos) hmod_ge

/-- Exact maximum formula for the Hoffman constant of a decoupled (`B = 0`) block-angular matrix
with nonempty block index type `κ`. -/
theorem hoffmanConstant_blockAngular_zeroLinking_eq_max [Nonempty κ]
    (M : ∀ k, Matrix (m k) (m k) ℝ) (M₀ : Matrix m₀ m₀ ℝ) :
    LinearProgramming.hoffmanConstant
        (blockAngularMatrix M (0 : ∀ k, Matrix (m k) m₀ ℝ) M₀) =
      max (Finset.univ.sup' Finset.univ_nonempty fun k ↦ LinearProgramming.hoffmanConstant (M k))
        (LinearProgramming.hoffmanConstant M₀) := by
  refine le_antisymm ?_ (max_le (Finset.sup'_le _ _ fun k _ ↦
      hoffmanConstant_blockAngular_zeroLinking_ge_block M M₀ k)
    (hoffmanConstant_blockAngular_zeroLinking_ge_linking M M₀))
  exact hoffmanConstant_blockAngular_zeroLinking_le_of_bounds M M₀
    (le_trans (LinearProgramming.hoffmanConstant_nonneg M₀) (le_max_right _ _))
    (fun k ↦ (Finset.le_sup' (fun k' ↦ LinearProgramming.hoffmanConstant (M k'))
      (Finset.mem_univ k)).trans (le_max_left _ _))
    (le_max_right _ _)

end BlockAngularHoffman

/-! ### 4. Two-block simplex witness and sharpness / negative witnesses -/

section Witnesses

private lemma isRowBasis_fin3_std_pair (a b : ℝ) :
    LinearProgramming.IsRowBasis (!![1, 0; 0, 1; a, b] : Matrix (Fin 3) (Fin 2) ℝ)
      ({0, 1} : Finset (Fin 3)) := by
  let A : Matrix (Fin 3) (Fin 2) ℝ := !![1, 0; 0, 1; a, b]
  let B : Finset (Fin 3) := {0, 1}
  refine ⟨by decide, Fintype.linearIndependent_iff.mpr fun g hg ⟨x, hx⟩ ↦ ?_⟩
  have hsum : ∀ k : Fin 2, (∑ i : B, g i • A i.1) k =
      g ⟨0, by simp⟩ * A 0 k + g ⟨1, by simp⟩ * A 1 k := fun k ↦ by
    let f : Fin 3 → ℝ := fun i ↦ if hi : i ∈ B then g ⟨i, hi⟩ * A i k else 0
    have h1 : (∑ i : B, g i • A i.1) k = ∑ i ∈ B, f i := by
      rw [Finset.sum_apply, ← Finset.sum_attach B f]
      exact Finset.sum_congr rfl fun i _ ↦ by simp [f, i.2]
    rw [h1, Finset.sum_pair (by decide : (0 : Fin 3) ≠ 1)]
    simp [f, B]
  have h0 := congrFun hg 0; rw [hsum 0] at h0; norm_num [A] at h0
  have h1 := congrFun hg 1; rw [hsum 1] at h1; norm_num [A] at h1
  fin_cases x
  · exact h0
  · exact h1
  · exfalso; simp at hx

/-- Concrete nontrivial two-block coupled witness (`κ = Fin 2`, `m = fun _ ↦ Fin 2`, `m₀ = Fin 1`)
with nonzero coupling blocks `B`, invertible triangular diagonal blocks `M` & `MInv`, invertible
Schur complement, and nonnegative solution `(y, y₀)` simultaneously certifying block invertibility,
Schur-complement row basis, block-angular solvability, full-matrix row basis, full Hoffman
surjectivity, and basic-solution status. -/
private theorem twoBlockSimplex_hoffmanBasis_witness :
    ∃ (M MInv : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ)
      (B : Fin 2 → Matrix (Fin 2) (Fin 1) ℝ) (M₀ : Matrix (Fin 1) (Fin 1) ℝ)
      (r : Fin 2 → Fin 2 → ℝ) (r₀ : Fin 1 → ℝ)
      (y : Fin 2 → Fin 2 → ℝ) (y₀ : Fin 1 → ℝ),
      B ≠ 0 ∧
      (∀ k i, 0 ≤ y k i) ∧
      (∀ i, 0 ≤ y₀ i) ∧
      LinearProgramming.IsBlockInvertible M MInv ∧
      LinearProgramming.IsRowBasis (LinearProgramming.schurComplement M₀ B MInv) Finset.univ ∧
      LinearProgramming.IsBlockAngularSol M B M₀ r r₀ y y₀ ∧
      LinearProgramming.IsRowBasis (blockAngularMatrix M B M₀) Finset.univ ∧
      LinearProgramming.IsHoffmanSurjectiveIndexSet (blockAngularMatrix M B M₀) Finset.univ ∧
      LinearProgramming.IsBasicSolution (blockAngularMatrix M B M₀)
        (packBlockVec r r₀) (packBlockVec y y₀) := by
  let M : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ
    | 0 => !![1, 1; 0, 1]
    | 1 => !![1, 0; 1, 1]
  let MInv : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ
    | 0 => !![1, -1; 0, 1]
    | 1 => !![1, 0; -1, 1]
  let B : Fin 2 → Matrix (Fin 2) (Fin 1) ℝ
    | 0 => !![1; 0]
    | 1 => !![0; 1]
  let M₀ : Matrix (Fin 1) (Fin 1) ℝ := !![5]
  let r : Fin 2 → Fin 2 → ℝ
    | 0 => ![4, 2]
    | 1 => ![2, 4]
  let r₀ : Fin 1 → ℝ := ![7]
  let y : Fin 2 → Fin 2 → ℝ
    | 0 => ![1, 2]
    | 1 => ![2, 1]
  let y₀ : Fin 1 → ℝ := ![1]
  have hBne : B ≠ 0 := fun h ↦ by
    have h0 := congrFun (congrFun (congrFun h 0) 0) 0; norm_num [B] at h0
  have hinv : LinearProgramming.IsBlockInvertible M MInv := fun k ↦ by
    fin_cases k <;> constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
      norm_num [M, MInv, Matrix.mul_apply, Fin.sum_univ_two]
  have hSchur_eq : LinearProgramming.schurComplement M₀ B MInv = !![3] := by
    ext i j; fin_cases i; fin_cases j
    norm_num [LinearProgramming.schurComplement_apply, M₀, B, MInv, Matrix.mul_apply,
      Fin.sum_univ_two]
  have hS : LinearProgramming.IsRowBasis (LinearProgramming.schurComplement M₀ B MInv)
      Finset.univ := by
    rw [hSchur_eq, isRowBasis_univ_iff_mulVec_injective]
    intro u v huv; ext i; rw [Fin.eq_zero i]
    have h0 := congrFun huv 0
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_one, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero] at h0
    linarith
  have hsol : LinearProgramming.IsBlockAngularSol M B M₀ r r₀ y y₀ :=
    ⟨fun k ↦ by fin_cases k <;> ext i <;> fin_cases i <;>
        norm_num [M, B, r, y, y₀, Matrix.mulVec, dotProduct, Fin.sum_univ_two],
     by ext i; fin_cases i
        norm_num [B, M₀, r₀, y, y₀, Matrix.mulVec, dotProduct, Fin.sum_univ_two]⟩
  have hsplit := blockAngular_blockInvertible_basicSol_split
    (r := r) (r₀ := r₀) (y := y) (y₀ := y₀) hinv hS
  obtain ⟨hy₀_eq, hy_eq⟩ := hsplit.1.mp hsol
  have hbasic : LinearProgramming.IsBasicSolution (blockAngularMatrix M B M₀)
      (packBlockVec r r₀) (packBlockVec y y₀) := by
    have h := hsplit.2.2; rwa [← hy₀_eq, ← hy_eq] at h
  exact ⟨M, MInv, B, M₀, r, r₀, y, y₀, hBne,
    fun k i ↦ by fin_cases k <;> fin_cases i <;> norm_num [y],
    fun i ↦ by fin_cases i; norm_num [y₀],
    hinv, hS, hsol, hsplit.2.1, isRowBasis_isHoffmanSurjectiveIndexSet_simp hsplit.2.1, hbasic⟩

/-- Sharpness witness on `Fin 2`: a row basis strictly contained in a larger Hoffman-surjective
row-index set. -/
theorem exists_isRowBasis_strictly_contained_in_hoffmanSurjective_fin2 :
    ∃ (A : Matrix (Fin 3) (Fin 2) ℝ) (B J : Finset (Fin 3)),
      LinearProgramming.IsRowBasis A B ∧ B ⊂ J ∧
        LinearProgramming.IsHoffmanSurjectiveIndexSet A J := by
  let A : Matrix (Fin 3) (Fin 2) ℝ := !![1, 0; 0, 1; 1, 1]
  let B : Finset (Fin 3) := {0, 1}
  have hB : LinearProgramming.IsRowBasis A B := isRowBasis_fin3_std_pair 1 1
  have h2B : (2 : Fin 3) ∉ B := by decide
  have hcoords : hB.rowCoords (A 2) = fun _ : B ↦ (1 : ℝ) := by
    symm; refine hB.rowCoords_unique (funext fun k ↦ ?_)
    rw [Finset.sum_apply, Finset.sum_coe_sort B (fun i ↦ ((1 : ℝ) • A i) k)]
    fin_cases k <;> norm_num [A, B]
  refine ⟨A, B, insert 2 B, hB,
    Finset.ssubset_iff_subset_ne.mpr
      ⟨Finset.subset_insert 2 B, fun h ↦ h2B (h.symm ▸ Finset.mem_insert_self 2 B)⟩,
    (isRowBasis_insert_hoffmanSurjective_iff hB h2B).mpr
      ⟨⟨0, by simp [B]⟩, by rw [hcoords]; norm_num⟩⟩

/-- Sharpness witness on `Fin 2`: a proper row subset that is a row basis and is inclusion-maximal
inside Hoffman's surjective family `𝒥(A)`. -/
theorem exists_isRowBasis_maximal_hoffmanSurjective_fin2 :
    ∃ (A : Matrix (Fin 3) (Fin 2) ℝ) (B : Finset (Fin 3)),
      LinearProgramming.IsRowBasis A B ∧ B ≠ Finset.univ ∧
        ∀ J : Finset (Fin 3), B ⊆ J →
          LinearProgramming.IsHoffmanSurjectiveIndexSet A J → J = B := by
  let A : Matrix (Fin 3) (Fin 2) ℝ := !![1, 0; 0, 1; -1, -1]
  let B : Finset (Fin 3) := {0, 1}
  have hB : LinearProgramming.IsRowBasis A B := isRowBasis_fin3_std_pair (-1) (-1)
  have hcoords : hB.rowCoords (A 2) = fun _ : B ↦ (-1 : ℝ) := by
    symm; refine hB.rowCoords_unique (funext fun k ↦ ?_)
    rw [Finset.sum_apply, Finset.sum_coe_sort B (fun i ↦ ((-1 : ℝ) • A i) k)]
    fin_cases k <;> norm_num [A, B]
  refine ⟨A, B, hB, by decide, (isRowBasis_maximal_hoffmanSurjective_iff hB).mpr fun p hp _ ↦ ?_⟩
  fin_cases p
  · exact absurd (by simp [B]) hp
  · exact absurd (by simp [B]) hp
  · change hB.rowCoords (A 2) _ ≤ 0
    rw [hcoords]; norm_num

/-- Negative witness on `Fin 2`: block-invertible diagonal blocks coupled with a singular Schur
complement fail Hoffman surjectivity on `Finset.univ`. -/
theorem exists_not_blockAngular_hoffmanSurjective_singularSchur_fin2 :
    ∃ (M MInv : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ)
      (B : Fin 2 → Matrix (Fin 2) (Fin 1) ℝ) (M₀ : Matrix (Fin 1) (Fin 1) ℝ),
      B ≠ 0 ∧
      LinearProgramming.IsBlockInvertible M MInv ∧
      ¬ LinearProgramming.IsRowBasis (LinearProgramming.schurComplement M₀ B MInv) Finset.univ ∧
      ¬ LinearProgramming.IsHoffmanSurjectiveIndexSet (blockAngularMatrix M B M₀) Finset.univ := by
  let M : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 1
  let MInv : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 1
  let B : Fin 2 → Matrix (Fin 2) (Fin 1) ℝ
    | 0 => !![-1; 0]
    | 1 => !![0; -1]
  let M₀ : Matrix (Fin 1) (Fin 1) ℝ := !![2]
  have hBne : B ≠ 0 := fun h ↦ by
    have h0 := congrFun (congrFun (congrFun h 0) 0) 0; norm_num [B] at h0
  have hinv : LinearProgramming.IsBlockInvertible M MInv :=
    fun _ ↦ ⟨Matrix.mul_one 1, Matrix.mul_one 1⟩
  have hSchur0 : LinearProgramming.schurComplement M₀ B MInv = 0 := by
    ext i j; fin_cases i; fin_cases j
    norm_num [LinearProgramming.schurComplement_apply, M₀, B, MInv, Matrix.mul_apply,
      Fin.sum_univ_two]
  have hnotS : ¬ LinearProgramming.IsRowBasis
      (LinearProgramming.schurComplement M₀ B MInv) Finset.univ := by
    rw [hSchur0, isRowBasis_univ_iff_mulVec_injective]
    intro hinj
    have h01 := hinj (show (0 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ (fun _ ↦ 1) =
      (0 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ 0 by simp)
    have h := congrFun h01 0; norm_num at h
  have hnotH : ¬ LinearProgramming.IsHoffmanSurjectiveIndexSet
      (blockAngularMatrix M B M₀) Finset.univ := by
    rw [LinearProgramming.isHoffmanSurjectiveIndexSet_iff_not_exists_dual]
    push Not
    let y : Fin 2 → Fin 2 → ℝ
      | 0 => ![1, 0]
      | 1 => ![0, 1]
    let y₀ : Fin 1 → ℝ := ![1]
    let v : ↥(Finset.univ : Finset ((Σ _ : Fin 2, Fin 2) ⊕ Fin 1)) → ℝ :=
      fun j ↦ packBlockVec y y₀ j.1
    refine ⟨v, fun ⟨x, _⟩ ↦ ?_, fun hv0 ↦ ?_, ?_⟩
    · rcases x with ⟨k, i⟩ | i
      · fin_cases k <;> fin_cases i <;> norm_num [v, y]
      · fin_cases i; norm_num [v, y₀]
    · have h := congrFun hv0 ⟨.inr 0, Finset.mem_univ _⟩; norm_num [v, y₀] at h
    · have hAsymm : ∀ r c : (Σ _ : Fin 2, Fin 2) ⊕ Fin 1,
          blockAngularMatrix M B M₀ r c = blockAngularMatrix M B M₀ c r := fun r c ↦ by
        rcases r with ⟨k₁, i₁⟩ | i₁ <;> rcases c with ⟨k₂, i₂⟩ | i₂
        · by_cases hk : k₁ = k₂
          · subst hk; simp only [blockAngularMatrix_inl_inl_eq, M, Matrix.one_apply, eq_comm]
          · simp [hk, Ne.symm hk]
        · simp
        · simp
        · fin_cases i₁; fin_cases i₂; rfl
      have hsol : blockAngularMatrix M B M₀ *ᵥ packBlockVec y y₀ = 0 := by
        rw [← packBlockVec_zero, blockAngularMatrix_mulVec_packBlockVec_eq_iff]
        exact ⟨fun k ↦ by fin_cases k <;> ext i <;> fin_cases i <;>
            norm_num [M, B, y, y₀, Matrix.mulVec, dotProduct, Fin.sum_univ_two],
          by ext i; fin_cases i
             norm_num [B, M₀, y, y₀, Matrix.mulVec, dotProduct, Fin.sum_univ_two]⟩
      ext c
      have hc := congrFun hsol c
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at hc
      rw [Finset.sum_apply, Pi.zero_apply, ← hc, Finset.sum_coe_sort Finset.univ
        (fun j : (Σ _ : Fin 2, Fin 2) ⊕ Fin 1 ↦
          (packBlockVec y y₀ j • blockAngularMatrix M B M₀ j) c)]
      exact Finset.sum_congr rfl fun j _ ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, hAsymm j c, mul_comm]
  exact ⟨M, MInv, B, M₀, hBne, hinv, hnotS, hnotH⟩

end Witnesses

end PaperLib.Optimization.LPBasisHoffmanBlockInterop
