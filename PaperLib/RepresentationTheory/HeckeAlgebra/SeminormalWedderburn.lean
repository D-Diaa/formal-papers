/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RepresentationTheory.HeckeAlgebra.Cyclotomic
public import PaperLib.RepresentationTheory.HeckeAlgebra.YoungCompositionSubgroup
public import TauCeti.Algebra.TypeAHeckeAlgebra.Finite

import PaperLib.Algebra.Algebra.TypeAHeckeAlgebra.Basic
import PaperLib.RepresentationTheory.HeckeAlgebra.GenericSemisimplicity

/-!
# Seminormal Wedderburn Equivalence for Generic Type-A Hecke Algebras

Identifies the type-A Iwahori–Hecke algebra `TauCeti.TypeAHeckeAlgebra F q r` with the level-1
cyclotomic Hecke algebra `CyclotomicHeckeAlgebra F 1 r ((q : F) ^ 2) (fun _ ↦ 1)`, constructs the
canonical row-reading and column-reading standard tableaux for every partition of `r`, and
establishes the split Wedderburn algebra isomorphism for `(TauCeti.TypeAHeckeAlgebra F q r)ᵐᵒᵖ`
over any characteristic-zero field `F` with `q : Fˣ` transcendental over `ℚ`, together with explicit
eigenvalue formulas on the row-reading and column-reading basis vectors, entirely under standard
Lean axioms.

## Main definitions

* `PaperLib.RepresentationTheory.HeckeAlgebra.typeAHeckeEquivCyclotomic`: canonical `F`-algebra
  isomorphism from `TauCeti.TypeAHeckeAlgebra F q r` to
  `CyclotomicHeckeAlgebra F 1 r ((q : F) ^ 2) (fun _ ↦ 1)`.
* `PaperLib.RepresentationTheory.HeckeAlgebra.partitionEquivSizedMultiPartition`: canonical
  bijection between `r.Partition` and `SizedMultiPartition 1 r`.
* `PaperLib.RepresentationTheory.HeckeAlgebra.rowReadingTableau`: canonical row-reading standard
  multi-tableau of a partition `lam : r.Partition`.
* `PaperLib.RepresentationTheory.HeckeAlgebra.colReadingTableau`: canonical column-reading standard
  multi-tableau of a partition `lam : r.Partition`.
* `PaperLib.RepresentationTheory.HeckeAlgebra.typeAHeckeOpWedderburnEquiv`: split Wedderburn
  `F`-algebra isomorphism from `(TauCeti.TypeAHeckeAlgebra F q r)ᵐᵒᵖ` onto the product of
  endomorphism algebras of the seminormal Specht modules indexed by `r.Partition`.

## Main results

* `PaperLib.RepresentationTheory.HeckeAlgebra.isSemisimpleParam_sq_one`: semisimplicity of the
  level-1 cyclotomic parameter pair `((q : F) ^ 2, fun _ ↦ 1)` when `q` is transcendental over `ℚ`.
* `PaperLib.RepresentationTheory.HeckeAlgebra.typeAHeckeEquivCyclotomic_T`,
  `PaperLib.RepresentationTheory.HeckeAlgebra.typeAHeckeEquivCyclotomic_symm_T0`,
  `PaperLib.RepresentationTheory.HeckeAlgebra.typeAHeckeEquivCyclotomic_symm_T`: generator formulas
  for `typeAHeckeEquivCyclotomic`.
* `PaperLib.RepresentationTheory.HeckeAlgebra.rowReadingTableau_apply_val`,
  `PaperLib.RepresentationTheory.HeckeAlgebra.rowReadingTableau_apply_val_eq_youngPartialSum`,
  `PaperLib.RepresentationTheory.HeckeAlgebra.rowReadingTableau_same_row_of_mem_youngParabolicSet`:
  explicit cell labels and parabolic adjacency for `rowReadingTableau`.
* `PaperLib.RepresentationTheory.HeckeAlgebra.colReadingTableau_apply_firstCol`,
  `PaperLib.RepresentationTheory.HeckeAlgebra.colReadingTableau_same_col_of_lt`: first-column
  labels and adjacency for `colReadingTableau`.
* `PaperLib.RepresentationTheory.HeckeAlgebra.typeAHeckeOpWedderburnEquiv_op_T`,
  `PaperLib.RepresentationTheory.HeckeAlgebra.typeAHeckeOpWedderburnEquiv_op_T_rowReading`,
  `PaperLib.RepresentationTheory.HeckeAlgebra.typeAHeckeOpWedderburnEquiv_op_T_colReading`:
  generator action and eigenvalues on row-reading and column-reading basis vectors.

## References

* S. Ariki and K. Koike, *A Hecke algebra of $(\mathbb{Z}/r\mathbb{Z}) \wr \mathfrak{S}_n$ and
  construction of its irreducible representations*, Adv. Math. **106** (1994), 216–243,
  doi:10.1006/aima.1994.1057.
* R. Dipper and G. James, *Representations of Hecke algebras of general linear groups*,
  Proc. London Math. Soc. (3) **52** (1986), 20–52, doi:10.1112/plms/s3-52.1.20.
* A. Mathas, *Iwahori–Hecke Algebras and Schur Algebras of the Symmetric Group*, University Lecture
  Series 15, American Mathematical Society (1999), ISBN 9781470421649, doi:10.1090/ulect/015.
* A. Ram, *Seminormal representations of Weyl groups and Iwahori–Hecke algebras*,
  Proc. London Math. Soc. **75** (1997), 99–133, doi:10.1112/s0024611597000282.

## Tags

Iwahori–Hecke algebra, cyclotomic Hecke algebra, seminormal representation, Wedderburn theorem
-/

public section

open MulOpposite TauCeti HeckeAlgebra

namespace PaperLib.RepresentationTheory.HeckeAlgebra

universe u

/-! ### 1. Semisimple parameters for transcendental `q` -/

/-- For a transcendental unit `q : Fˣ` over `ℚ` in a characteristic-zero field `F`, the level-1
cyclotomic parameter pair `(q ^ 2, fun _ : Fin 1 ↦ 1)` is semisimple for every `r : ℕ`. -/
theorem isSemisimpleParam_sq_one {F : Type*} [Field F] [CharZero F] {q : Fˣ}
    (hq : Transcendental ℚ (q : F)) (r : ℕ) :
    CyclotomicHeckeAlgebra.IsSemisimpleParam ((q : F) ^ 2) (fun _ : Fin 1 ↦ (1 : F)) r := by
  rw [CyclotomicHeckeAlgebra.isSemisimpleParam_def]
  refine ⟨pow_ne_zero 2 q.ne_zero, fun _ ↦ one_ne_zero, ?_,
    fun r₁ r₂ h ↦ absurd (Subsingleton.elim r₁ r₂) h⟩
  intro c hc _ hpow
  have hpow_nat : (q : F) ^ (2 * c.natAbs) - (q : F) ^ 0 = 0 := by
    have hz : ((q : F) ^ 2) ^ (c.natAbs : ℤ) = 1 := by
      rcases le_or_gt 0 c with h0 | h0
      · rwa [Int.natAbs_of_nonneg h0]
      · have hneg : (c.natAbs : ℤ) = -c := by omega
        rw [hneg, zpow_neg, hpow, inv_one]
    rw [zpow_natCast, ← pow_mul] at hz
    simpa [pow_zero] using sub_eq_zero.mpr hz
  exact pow_sub_pow_ne_zero_of_transcendental hq (by omega : 2 * c.natAbs ≠ 0) hpow_nat

/-! ### 2. Identification of type-A and level-1 cyclotomic Hecke algebras -/

private theorem cyclotomic_T0_eq_one (F : Type*) [Field F] (q : F) (r : ℕ) :
    CyclotomicHeckeAlgebra.T0 F 1 r q (fun _ ↦ 1) = 1 := by
  have h := CyclotomicHeckeAlgebra.T0_cyclotomic (R := F) (d := 1) (n := r) (q := q)
    (u := fun _ ↦ 1)
  have hfin : List.finRange 1 = [(0 : Fin 1)] := by decide
  rw [hfin] at h
  simpa [map_one, sub_eq_zero] using h

private noncomputable def toCyclotomicHom (F : Type*) [Field F] (q : Fˣ) (r : ℕ) :
    TauCeti.TypeAHeckeAlgebra F q r →ₐ[F]
      CyclotomicHeckeAlgebra F 1 r ((q : F) ^ 2) (fun _ ↦ 1) :=
  TauCeti.TypeAHeckeAlgebra.lift
    (fun i ↦ ((q⁻¹ : Fˣ) : F) • CyclotomicHeckeAlgebra.T F 1 r ((q : F) ^ 2) (fun _ ↦ 1) i)
    (fun i ↦ by
      rw [smul_mul_smul_comm, CyclotomicHeckeAlgebra.T_mul_self, smul_add, smul_smul, smul_smul,
        Algebra.algebraMap_eq_smul_one, smul_smul]
      have h1 : ((q⁻¹ : Fˣ) : F) * ((q⁻¹ : Fˣ) : F) * ((q : F) ^ 2 - 1) =
          ((q : F) - ((q⁻¹ : Fˣ) : F)) * ((q⁻¹ : Fˣ) : F) := by
        have hq : (q : F) ≠ 0 := q.ne_zero
        simp only [Units.val_inv_eq_inv_val]
        field_simp
      have h2 : ((q⁻¹ : Fˣ) : F) * ((q⁻¹ : Fˣ) : F) * (q : F) ^ 2 = 1 := by
        have hq : (q : F) ≠ 0 := q.ne_zero
        simp only [Units.val_inv_eq_inv_val]
        field_simp
      rw [h1, h2, one_smul])
    (fun {i j} hij ↦ by
      have hi : i.val + 1 < r - 1 := by omega
      have hj : j = ⟨i.val + 1, hi⟩ := Fin.ext hij.symm
      rw [hj]
      simp only [smul_mul_assoc, mul_smul_comm]
      rw [CyclotomicHeckeAlgebra.T_braid i hi])
    (fun {i j} hij ↦ by
      simp only [smul_mul_assoc, mul_smul_comm]
      rw [CyclotomicHeckeAlgebra.T_comm i j (Or.inl hij)])

private noncomputable def ofCyclotomicHom (F : Type*) [Field F] (q : Fˣ) (r : ℕ) :
    CyclotomicHeckeAlgebra F 1 r ((q : F) ^ 2) (fun _ ↦ 1) →ₐ[F]
      TauCeti.TypeAHeckeAlgebra F q r :=
  CyclotomicHeckeAlgebra.lift (1 : TauCeti.TypeAHeckeAlgebra F q r)
    (fun i ↦ (q : F) • TauCeti.TypeAHeckeAlgebra.T q i)
    (by
      have hfin : List.finRange 1 = [(0 : Fin 1)] := by decide
      rw [hfin]
      simp)
    (fun i ↦ by
      rw [smul_mul_smul_comm, TauCeti.TypeAHeckeAlgebra.T_mul_self, smul_add, smul_smul,
        smul_smul, Algebra.algebraMap_eq_smul_one]
      have h1 : (q : F) * (q : F) * ((q : F) - ((q⁻¹ : Fˣ) : F)) =
          ((q : F) ^ 2 - 1) * (q : F) := by
        have hq : (q : F) ≠ 0 := q.ne_zero
        simp only [Units.val_inv_eq_inv_val]
        field_simp
      rw [h1, sq])
    (fun _ ↦ by simp)
    (fun _ _ ↦ by simp)
    (fun i hi ↦ by
      simp only [smul_mul_assoc, mul_smul_comm]
      rw [TauCeti.TypeAHeckeAlgebra.T_braid (q := q) (Or.inl rfl)])
    (fun i j hij ↦ by
      simp only [smul_mul_assoc, mul_smul_comm]
      rw [(TauCeti.TypeAHeckeAlgebra.commute_T (q := q) hij).eq])

/-- Canonical `F`-algebra isomorphism between the type-A Iwahori–Hecke algebra
`TauCeti.TypeAHeckeAlgebra F q r` and the level-1 cyclotomic Hecke algebra
`CyclotomicHeckeAlgebra F 1 r ((q : F) ^ 2) (fun _ ↦ 1)`. -/
noncomputable def typeAHeckeEquivCyclotomic (F : Type*) [Field F] (q : Fˣ) (r : ℕ) :
    TauCeti.TypeAHeckeAlgebra F q r ≃ₐ[F]
      CyclotomicHeckeAlgebra F 1 r ((q : F) ^ 2) (fun _ ↦ 1) :=
  AlgEquiv.ofAlgHom (toCyclotomicHom F q r) (ofCyclotomicHom F q r)
    (CyclotomicHeckeAlgebra.hom_ext
      (by
        simp [AlgHom.comp_apply, ofCyclotomicHom, cyclotomic_T0_eq_one])
      (fun i ↦ by
        simp [AlgHom.comp_apply, toCyclotomicHom, ofCyclotomicHom, smul_smul]))
    (TauCeti.TypeAHeckeAlgebra.hom_ext fun i ↦ by
      simp [AlgHom.comp_apply, toCyclotomicHom, ofCyclotomicHom, smul_smul])

@[simp]
theorem typeAHeckeEquivCyclotomic_T (F : Type*) [Field F] (q : Fˣ) (r : ℕ) (i : Fin (r - 1)) :
    typeAHeckeEquivCyclotomic F q r (TauCeti.TypeAHeckeAlgebra.T q i) =
      ((q⁻¹ : Fˣ) : F) • CyclotomicHeckeAlgebra.T F 1 r ((q : F) ^ 2) (fun _ ↦ 1) i := by
  simp [typeAHeckeEquivCyclotomic, toCyclotomicHom]

@[simp]
theorem typeAHeckeEquivCyclotomic_symm_T0 (F : Type*) [Field F] (q : Fˣ) (r : ℕ) :
    (typeAHeckeEquivCyclotomic F q r).symm
      (CyclotomicHeckeAlgebra.T0 F 1 r ((q : F) ^ 2) (fun _ ↦ 1)) = 1 := by
  simp [typeAHeckeEquivCyclotomic, ofCyclotomicHom]

@[simp]
theorem typeAHeckeEquivCyclotomic_symm_T (F : Type*) [Field F] (q : Fˣ) (r : ℕ)
    (i : Fin (r - 1)) :
    (typeAHeckeEquivCyclotomic F q r).symm
      (CyclotomicHeckeAlgebra.T F 1 r ((q : F) ^ 2) (fun _ ↦ 1) i) =
      (q : F) • TauCeti.TypeAHeckeAlgebra.T q i := by
  simp [typeAHeckeEquivCyclotomic, ofCyclotomicHom]

/-! ### 3. Partitions and level-1 sized multi-partitions -/

/-- Canonical bijection between integer partitions of `r` and level-1 multi-partitions of
size `r`. -/
@[expose]
def partitionEquivSizedMultiPartition (r : ℕ) : r.Partition ≃ SizedMultiPartition 1 r where
  toFun lam := ⟨fun _ ↦ YoungDiagram.ofPartition lam, by
    simp [MultiPartition.size_def, YoungDiagram.card_ofPartition]⟩
  invFun mp := (mp.1 0).toPartition (by simpa [MultiPartition.size_def] using mp.2)
  left_inv lam := YoungDiagram.toPartition_ofPartition
  right_inv mp := Subtype.ext <| funext fun i ↦ by
    rw [Subsingleton.elim i 0]
    exact YoungDiagram.ofPartition_toPartition _

@[simp]
theorem partitionEquivSizedMultiPartition_apply_val (r : ℕ) (lam : r.Partition) (i : Fin 1) :
    (partitionEquivSizedMultiPartition r lam).1 i = YoungDiagram.ofPartition lam := rfl

/-! ### 4. Canonical row-reading and column-reading standard multi-tableaux -/

private noncomputable def partitionWeakComp {n r : ℕ} (lam : r.Partition)
    (hcard : lam.parts.card ≤ n) : WeakComposition n r :=
  ((antitoneWeakCompositionEquivPartitionBounded n r).symm ⟨lam, hcard⟩).1

private theorem partitionWeakComp_apply {n r : ℕ} (lam : r.Partition)
    (hcard : lam.parts.card ≤ n) (i : Fin n) :
    (partitionWeakComp lam hcard).1 i = (YoungDiagram.ofPartition lam).rowLen i := by
  rw [partitionWeakComp, antitoneWeakCompositionEquivPartitionBounded_symm_apply,
    YoungDiagram.rowLen_ofPartition]

private theorem rowLen_ofPartition_eq_zero_of_le {r : ℕ} (lam : r.Partition) {k : ℕ}
    (hk : lam.parts.card ≤ k) : (YoungDiagram.ofPartition lam).rowLen k = 0 := by
  rw [YoungDiagram.rowLen_ofPartition, List.getD_eq_default]
  simpa [Multiset.length_sort] using hk

private theorem youngPartialSum_partitionWeakComp_eq_sum {n r : ℕ} (lam : r.Partition)
    (hcard : lam.parts.card ≤ n) (k : ℕ) :
    youngPartialSum (partitionWeakComp lam hcard) k =
      ∑ a : Fin k, (YoungDiagram.ofPartition lam).rowLen a := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [youngPartialSum_succ, ih, Fin.sum_univ_castSucc]
    congr 1
    simp only [Fin.val_last]
    by_cases hk : k < n
    · simp only [hk, ↓reduceDIte, partitionWeakComp_apply]
    · simp only [hk, ↓reduceDIte]
      exact (rowLen_ofPartition_eq_zero_of_le lam (by omega)).symm

private theorem fst_lt_parts_card_of_mem_ofPartition {r : ℕ} {lam : r.Partition} {i j : ℕ}
    (h : (i, j) ∈ YoungDiagram.ofPartition lam) : i < lam.parts.card := by
  have h0 : (i, 0) ∈ YoungDiagram.ofPartition lam :=
    (YoungDiagram.ofPartition lam).up_left_mem le_rfl (Nat.zero_le j) h
  simpa [YoungDiagram.mem_iff_lt_colLen, YoungDiagram.colLen_zero_ofPartition] using h0

private noncomputable def rowCellsEquiv {r : ℕ} (lam : r.Partition) :
    (Σ c : Fin 1, ↥((partitionEquivSizedMultiPartition r lam).1 c).cells) ≃
      (Σ i : Fin lam.parts.card, Fin ((partitionWeakComp lam le_rfl).1 i)) where
  toFun x :=
    ⟨⟨x.2.1.1, fst_lt_parts_card_of_mem_ofPartition x.2.2⟩,
      ⟨x.2.1.2, by
        rw [partitionWeakComp_apply]
        exact YoungDiagram.mem_iff_lt_rowLen.mp x.2.2⟩⟩
  invFun p :=
    ⟨0, ⟨(p.1.val, p.2.val), by
      rw [partitionEquivSizedMultiPartition_apply_val, YoungDiagram.mem_cells,
        YoungDiagram.mem_iff_lt_rowLen]
      exact lt_of_lt_of_eq p.2.2 (partitionWeakComp_apply lam le_rfl p.1)⟩⟩
  left_inv x := by
    rcases x with ⟨c, ⟨⟨i, j⟩, h⟩⟩
    have hc : c = 0 := Subsingleton.elim c 0
    subst hc
    rfl
  right_inv p := by
    rcases p with ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
    rfl

private noncomputable def rowReadingEquiv {r : ℕ} (lam : r.Partition) :
    (Σ c : Fin 1, ↥((partitionEquivSizedMultiPartition r lam).1 c).cells) ≃
      Fin (partitionEquivSizedMultiPartition r lam).1.size :=
  (rowCellsEquiv lam).trans
    ((youngBlocksEquiv (partitionWeakComp lam le_rfl)).trans
      (finCongr (partitionEquivSizedMultiPartition r lam).2.symm))

private theorem rowReadingEquiv_apply_val {r : ℕ} (lam : r.Partition) {i j : ℕ}
    (h : (i, j) ∈ YoungDiagram.ofPartition lam) :
    (rowReadingEquiv lam ⟨0, ⟨(i, j), h⟩⟩ : ℕ) =
      youngPartialSum (partitionWeakComp lam le_rfl) i + j := by
  rw [rowReadingEquiv, Equiv.trans_apply, Equiv.trans_apply, finCongr_apply, Fin.val_cast]
  exact youngBlocksEquiv_apply_val (partitionWeakComp lam le_rfl)
    ⟨i, fst_lt_parts_card_of_mem_ofPartition h⟩
    ⟨j, by rw [partitionWeakComp_apply]; exact YoungDiagram.mem_iff_lt_rowLen.mp h⟩

/-- The canonical row-reading standard multi-tableau of a partition `lam : r.Partition`, filling
cells row by row from top to bottom and left to right. -/
noncomputable def rowReadingTableau {r : ℕ} (lam : r.Partition) :
    StandardMultiTableau (partitionEquivSizedMultiPartition r lam).1 where
  equiv := rowReadingEquiv lam
  row_strict' := by
    intro c i j₁ j₂ hj h₂
    have hc : c = 0 := Subsingleton.elim c 0
    subst hc
    have h₁ : (i, j₁) ∈ YoungDiagram.ofPartition lam :=
      (YoungDiagram.ofPartition lam).up_left_mem le_rfl hj.le h₂
    rw [Fin.lt_def, rowReadingEquiv_apply_val lam h₁, rowReadingEquiv_apply_val lam h₂]
    omega
  col_strict' := by
    intro c i₁ i₂ j hi h₂
    have hc : c = 0 := Subsingleton.elim c 0
    subst hc
    have h₁ : (i₁, j) ∈ YoungDiagram.ofPartition lam :=
      (YoungDiagram.ofPartition lam).up_left_mem hi.le le_rfl h₂
    rw [Fin.lt_def, rowReadingEquiv_apply_val lam h₁, rowReadingEquiv_apply_val lam h₂]
    have hi₁ : i₁ < lam.parts.card := fst_lt_parts_card_of_mem_ofPartition h₁
    have hj : j < (partitionWeakComp lam le_rfl).1 ⟨i₁, hi₁⟩ := by
      rw [partitionWeakComp_apply]
      exact YoungDiagram.mem_iff_lt_rowLen.mp h₁
    have hsucc : youngPartialSum (partitionWeakComp lam le_rfl) (i₁ + 1) =
        youngPartialSum (partitionWeakComp lam le_rfl) i₁ +
          (partitionWeakComp lam le_rfl).1 ⟨i₁, hi₁⟩ := by
      rw [youngPartialSum_succ]
      simp only [hi₁, ↓reduceDIte]
    have hmono := monotone_youngPartialSum (partitionWeakComp lam le_rfl) (by omega : i₁ + 1 ≤ i₂)
    omega

/-- In `rowReadingTableau lam`, the cell `(i, j)` receives label
`(∑ a : Fin i, (YoungDiagram.ofPartition lam).rowLen a) + j`. -/
theorem rowReadingTableau_apply_val {r : ℕ} (lam : r.Partition) {i j : ℕ}
    (h : (i, j) ∈ YoungDiagram.ofPartition lam) :
    ((rowReadingTableau lam) ⟨0, ⟨(i, j), h⟩⟩ : ℕ) =
      (∑ a : Fin i, (YoungDiagram.ofPartition lam).rowLen a) + j := by
  change (rowReadingEquiv lam ⟨0, ⟨(i, j), h⟩⟩ : ℕ) = _
  rw [rowReadingEquiv_apply_val, youngPartialSum_partitionWeakComp_eq_sum]

/-- Equivalent form of `rowReadingTableau_apply_val` expressed in terms of `youngPartialSum` for
any weak composition of length `n ≥ lam.parts.card` corresponding to `lam`. -/
theorem rowReadingTableau_apply_val_eq_youngPartialSum {n r : ℕ} (lam : r.Partition)
    (hcard : lam.parts.card ≤ n) {i j : ℕ} (h : (i, j) ∈ YoungDiagram.ofPartition lam) :
    ((rowReadingTableau lam) ⟨0, ⟨(i, j), h⟩⟩ : ℕ) =
      youngPartialSum ((antitoneWeakCompositionEquivPartitionBounded n r).symm ⟨lam, hcard⟩).1 i +
        j := by
  rw [rowReadingTableau_apply_val, ← youngPartialSum_partitionWeakComp_eq_sum lam hcard i]
  rfl

private theorem youngBlock_of_rowReadingTableau_boxCoord {n r : ℕ} (lam : r.Partition)
    (hcard : lam.parts.card ≤ n) (x : Fin r) :
    let t := rowReadingTableau lam
    let c := t.boxCoord (x.cast (partitionEquivSizedMultiPartition r lam).2.symm)
    (youngBlock ((antitoneWeakCompositionEquivPartitionBounded n r).symm ⟨lam, hcard⟩).1 x : ℕ) =
      c.2.1 ∧
      (x : ℕ) =
        youngPartialSum ((antitoneWeakCompositionEquivPartitionBounded n r).symm ⟨lam, hcard⟩).1
          c.2.1 + c.2.2 := by
  set t := rowReadingTableau lam
  set μ := ((antitoneWeakCompositionEquivPartitionBounded n r).symm ⟨lam, hcard⟩).1
  set y : Fin (partitionEquivSizedMultiPartition r lam).1.size :=
    x.cast (partitionEquivSizedMultiPartition r lam).2.symm
  rcases hcell : t.cellAt y with ⟨u, ⟨⟨i, j⟩, hmem⟩⟩
  have hu : u = 0 := Subsingleton.elim u 0
  subst hu
  have hty_fin : t ⟨0, ⟨(i, j), hmem⟩⟩ = y := by
    rw [← hcell, t.apply_cellAt]
  have hbox : t.boxCoord y = (0, i, j) := by
    rw [← hty_fin]
    exact t.boxCoord_apply 0 ⟨(i, j), hmem⟩
  have hval : (x : ℕ) = youngPartialSum μ i + j := by
    have hty : (t ⟨0, ⟨(i, j), hmem⟩⟩ : ℕ) = (x : ℕ) := by
      simpa [y] using congrArg Fin.val hty_fin
    rw [← hty, rowReadingTableau_apply_val_eq_youngPartialSum lam hcard hmem]
  have hi_card : i < lam.parts.card := fst_lt_parts_card_of_mem_ofPartition hmem
  have hi_n : i < n := lt_of_lt_of_le hi_card hcard
  have hj : j < μ.1 ⟨i, hi_n⟩ := by
    have := partitionWeakComp_apply lam hcard ⟨i, hi_n⟩
    change μ.1 ⟨i, hi_n⟩ = (YoungDiagram.ofPartition lam).rowLen i at this
    rw [this]
    exact YoungDiagram.mem_iff_lt_rowLen.mp hmem
  have hblk : youngBlock μ x = ⟨i, hi_n⟩ := by
    rw [youngBlock_eq_iff, youngPartialSum_succ]
    simp only [hi_n, ↓reduceDIte]
    omega
  dsimp only
  rw [hbox, hblk]
  exact ⟨rfl, hval⟩

/-- If `k` lies in the Young parabolic generator set of `lam`, then in `rowReadingTableau lam`, the
labels `k` and `k + 1` occupy adjacent cells in the same row, so swapping them is non-admissible
and increases content by `1`. -/
theorem rowReadingTableau_same_row_of_mem_youngParabolicSet {n r : ℕ} (lam : r.Partition)
    (hcard : lam.parts.card ≤ n) (k : Fin (r - 1))
    (hk : k ∈ youngParabolicSet
      ((antitoneWeakCompositionEquivPartitionBounded n r).symm ⟨lam, hcard⟩).1) :
    ¬ (rowReadingTableau lam).IsAdmissibleSwap k.val
        (by rw [(partitionEquivSizedMultiPartition r lam).2]; omega) ∧
      ((((rowReadingTableau lam).boxCoord
          ((⟨k.val + 1, by omega⟩ : Fin r).cast
            (partitionEquivSizedMultiPartition r lam).2.symm)).2.2 : ℤ) -
        (((rowReadingTableau lam).boxCoord
          ((⟨k.val + 1, by omega⟩ : Fin r).cast
            (partitionEquivSizedMultiPartition r lam).2.symm)).2.1 : ℤ)) =
      ((((rowReadingTableau lam).boxCoord
          ((⟨k.val, by omega⟩ : Fin r).cast
            (partitionEquivSizedMultiPartition r lam).2.symm)).2.2 : ℤ) -
        (((rowReadingTableau lam).boxCoord
          ((⟨k.val, by omega⟩ : Fin r).cast
            (partitionEquivSizedMultiPartition r lam).2.symm)).2.1 : ℤ)) + 1 := by
  set t := rowReadingTableau lam
  set μ := ((antitoneWeakCompositionEquivPartitionBounded n r).symm ⟨lam, hcard⟩).1
  have hblk_eq : youngBlock μ (BraidGroup.strand k) = youngBlock μ (BraidGroup.strandSucc k) :=
    (mem_youngParabolicSet_iff μ k).mp hk
  have hs0 : BraidGroup.strand k = ⟨k.val, by omega⟩ := Fin.ext (BraidGroup.val_strand k)
  have hs1 : BraidGroup.strandSucc k = ⟨k.val + 1, by omega⟩ :=
    Fin.ext (BraidGroup.val_strandSucc k)
  rw [hs0, hs1] at hblk_eq
  obtain ⟨hb0, hv0⟩ := youngBlock_of_rowReadingTableau_boxCoord lam hcard ⟨k.val, by omega⟩
  obtain ⟨hb1, hv1⟩ := youngBlock_of_rowReadingTableau_boxCoord lam hcard ⟨k.val + 1, by omega⟩
  dsimp only at hb0 hb1 hv0 hv1
  have hrow : (t.boxCoord ((⟨k.val, by omega⟩ : Fin r).cast
      (partitionEquivSizedMultiPartition r lam).2.symm)).2.1 =
      (t.boxCoord ((⟨k.val + 1, by omega⟩ : Fin r).cast
        (partitionEquivSizedMultiPartition r lam).2.symm)).2.1 := by
    change ((rowReadingTableau lam).boxCoord _).2.1 = ((rowReadingTableau lam).boxCoord _).2.1
    rw [← hb0, ← hb1, hblk_eq]
  have hcol : (t.boxCoord ((⟨k.val + 1, by omega⟩ : Fin r).cast
      (partitionEquivSizedMultiPartition r lam).2.symm)).2.2 =
      (t.boxCoord ((⟨k.val, by omega⟩ : Fin r).cast
        (partitionEquivSizedMultiPartition r lam).2.symm)).2.2 + 1 := by
    change ((rowReadingTableau lam).boxCoord _).2.2 =
      ((rowReadingTableau lam).boxCoord _).2.2 + 1
    have hrow' : ((rowReadingTableau lam).boxCoord ((⟨k.val, by omega⟩ : Fin r).cast
        (partitionEquivSizedMultiPartition r lam).2.symm)).2.1 =
        ((rowReadingTableau lam).boxCoord ((⟨k.val + 1, by omega⟩ : Fin r).cast
          (partitionEquivSizedMultiPartition r lam).2.symm)).2.1 := hrow
    rw [← hrow'] at hv1
    omega
  refine ⟨?_, by omega⟩
  rw [StandardMultiTableau.not_isAdmissibleSwap_iff]
  have hc0 : (⟨k.val, by rw [(partitionEquivSizedMultiPartition r lam).2]; omega⟩ :
      Fin (partitionEquivSizedMultiPartition r lam).1.size) =
      ((⟨k.val, by omega⟩ : Fin r).cast (partitionEquivSizedMultiPartition r lam).2.symm) := rfl
  have hc1 : (⟨k.val + 1, by rw [(partitionEquivSizedMultiPartition r lam).2]; omega⟩ :
      Fin (partitionEquivSizedMultiPartition r lam).1.size) =
      ((⟨k.val + 1, by omega⟩ : Fin r).cast (partitionEquivSizedMultiPartition r lam).2.symm) := rfl
  rw [hc0, hc1]
  exact ⟨Subsingleton.elim _ _, Or.inl ⟨hrow, hcol⟩⟩

private noncomputable def transposeCellsEquiv {r : ℕ} (lam : r.Partition) :
    (Σ c : Fin 1, ↥((partitionEquivSizedMultiPartition r lam).1 c).cells) ≃
      (Σ c : Fin 1, ↥((partitionEquivSizedMultiPartition r lam.conjugate).1 c).cells) where
  toFun x :=
    ⟨x.1, ⟨x.2.1.swap, by
      rw [partitionEquivSizedMultiPartition_apply_val, YoungDiagram.mem_cells,
        YoungDiagram.ofPartition_conjugate, YoungDiagram.mem_transpose, Prod.swap_swap]
      exact x.2.2⟩⟩
  invFun y :=
    ⟨y.1, ⟨y.2.1.swap, by
      rcases y with ⟨c, ⟨p, hp⟩⟩
      rw [partitionEquivSizedMultiPartition_apply_val, YoungDiagram.mem_cells]
      rw [partitionEquivSizedMultiPartition_apply_val, YoungDiagram.mem_cells,
        YoungDiagram.ofPartition_conjugate, YoungDiagram.mem_transpose] at hp
      exact hp⟩⟩
  left_inv x := by
    rcases x with ⟨c, ⟨⟨i, j⟩, h⟩⟩
    rfl
  right_inv y := by
    rcases y with ⟨c, ⟨⟨i, j⟩, h⟩⟩
    rfl

private noncomputable def colReadingEquiv {r : ℕ} (lam : r.Partition) :
    (Σ c : Fin 1, ↥((partitionEquivSizedMultiPartition r lam).1 c).cells) ≃
      Fin (partitionEquivSizedMultiPartition r lam).1.size :=
  (transposeCellsEquiv lam).trans
    ((rowReadingTableau lam.conjugate).equiv.trans
      (finCongr (by
        rw [(partitionEquivSizedMultiPartition r lam.conjugate).2,
          (partitionEquivSizedMultiPartition r lam).2])))

private theorem colReadingEquiv_apply_val {r : ℕ} (lam : r.Partition) {c : Fin 1} {i j : ℕ}
    (h : (i, j) ∈ (partitionEquivSizedMultiPartition r lam).1 c)
    (h' : (j, i) ∈ (partitionEquivSizedMultiPartition r lam.conjugate).1 c) :
    (colReadingEquiv lam ⟨c, ⟨(i, j), h⟩⟩ : ℕ) =
      ((rowReadingTableau lam.conjugate) ⟨c, ⟨(j, i), h'⟩⟩ : ℕ) := by
  rw [colReadingEquiv, Equiv.trans_apply, Equiv.trans_apply, finCongr_apply, Fin.val_cast,
    StandardMultiTableau.equiv_apply]
  rfl

/-- The canonical column-reading standard multi-tableau of a partition `lam : r.Partition`,
obtained by transposing `rowReadingTableau lam.conjugate`. -/
noncomputable def colReadingTableau {r : ℕ} (lam : r.Partition) :
    StandardMultiTableau (partitionEquivSizedMultiPartition r lam).1 where
  equiv := colReadingEquiv lam
  row_strict' := by
    intro c i j₁ j₂ hj h₂
    have h₁ : (i, j₁) ∈ (partitionEquivSizedMultiPartition r lam).1 c :=
      ((partitionEquivSizedMultiPartition r lam).1 c).up_left_mem le_rfl hj.le h₂
    have h₁' : (j₁, i) ∈ (partitionEquivSizedMultiPartition r lam.conjugate).1 c := by
      rw [partitionEquivSizedMultiPartition_apply_val, YoungDiagram.ofPartition_conjugate,
        YoungDiagram.mem_transpose]
      exact h₁
    have h₂' : (j₂, i) ∈ (partitionEquivSizedMultiPartition r lam.conjugate).1 c := by
      rw [partitionEquivSizedMultiPartition_apply_val, YoungDiagram.ofPartition_conjugate,
        YoungDiagram.mem_transpose]
      exact h₂
    rw [Fin.lt_def, colReadingEquiv_apply_val lam h₁ h₁', colReadingEquiv_apply_val lam h₂ h₂']
    exact Fin.lt_def.mp ((rowReadingTableau lam.conjugate).col_strict hj h₁' h₂')
  col_strict' := by
    intro c i₁ i₂ j hi h₂
    have h₁ : (i₁, j) ∈ (partitionEquivSizedMultiPartition r lam).1 c :=
      ((partitionEquivSizedMultiPartition r lam).1 c).up_left_mem hi.le le_rfl h₂
    have h₁' : (j, i₁) ∈ (partitionEquivSizedMultiPartition r lam.conjugate).1 c := by
      rw [partitionEquivSizedMultiPartition_apply_val, YoungDiagram.ofPartition_conjugate,
        YoungDiagram.mem_transpose]
      exact h₁
    have h₂' : (j, i₂) ∈ (partitionEquivSizedMultiPartition r lam.conjugate).1 c := by
      rw [partitionEquivSizedMultiPartition_apply_val, YoungDiagram.ofPartition_conjugate,
        YoungDiagram.mem_transpose]
      exact h₂
    rw [Fin.lt_def, colReadingEquiv_apply_val lam h₁ h₁', colReadingEquiv_apply_val lam h₂ h₂']
    exact Fin.lt_def.mp ((rowReadingTableau lam.conjugate).row_strict hi h₁' h₂')

/-- In `colReadingTableau lam`, the first-column cell `(i, 0)` receives label `i`. -/
theorem colReadingTableau_apply_firstCol {r : ℕ} (lam : r.Partition) {i : ℕ}
    (hi : (i, 0) ∈ YoungDiagram.ofPartition lam) :
    ((colReadingTableau lam) ⟨0, ⟨(i, 0), hi⟩⟩ : ℕ) = i := by
  have hi' : (0, i) ∈ YoungDiagram.ofPartition lam.conjugate := by
    rw [YoungDiagram.ofPartition_conjugate, YoungDiagram.mem_transpose]
    exact hi
  change (colReadingEquiv lam ⟨0, ⟨(i, 0), hi⟩⟩ : ℕ) = i
  rw [colReadingEquiv_apply_val lam hi hi', rowReadingTableau_apply_val lam.conjugate hi']
  simp

/-- For every `k` with `k.val + 1 < lam.parts.card`, in `colReadingTableau lam`, the labels `k` and
`k + 1` occupy adjacent cells in the first column, so swapping them is non-admissible and decreases
content by `1`. -/
theorem colReadingTableau_same_col_of_lt {r : ℕ} (lam : r.Partition) (k : Fin (r - 1))
    (hk : k.val + 1 < lam.parts.card) :
    ¬ (colReadingTableau lam).IsAdmissibleSwap k.val
        (by rw [(partitionEquivSizedMultiPartition r lam).2]; omega) ∧
      ((((colReadingTableau lam).boxCoord
          ((⟨k.val + 1, by omega⟩ : Fin r).cast
            (partitionEquivSizedMultiPartition r lam).2.symm)).2.2 : ℤ) -
        (((colReadingTableau lam).boxCoord
          ((⟨k.val + 1, by omega⟩ : Fin r).cast
            (partitionEquivSizedMultiPartition r lam).2.symm)).2.1 : ℤ)) =
      ((((colReadingTableau lam).boxCoord
          ((⟨k.val, by omega⟩ : Fin r).cast
            (partitionEquivSizedMultiPartition r lam).2.symm)).2.2 : ℤ) -
        (((colReadingTableau lam).boxCoord
          ((⟨k.val, by omega⟩ : Fin r).cast
            (partitionEquivSizedMultiPartition r lam).2.symm)).2.1 : ℤ)) - 1 := by
  set t := colReadingTableau lam
  have h0_mem : (k.val, 0) ∈ YoungDiagram.ofPartition lam := by
    rw [YoungDiagram.mem_iff_lt_colLen, YoungDiagram.colLen_zero_ofPartition]
    omega
  have h1_mem : (k.val + 1, 0) ∈ YoungDiagram.ofPartition lam := by
    rw [YoungDiagram.mem_iff_lt_colLen, YoungDiagram.colLen_zero_ofPartition]
    exact hk
  have ht0 : t ⟨0, ⟨(k.val, 0), h0_mem⟩⟩ =
      ((⟨k.val, by omega⟩ : Fin r).cast (partitionEquivSizedMultiPartition r lam).2.symm) :=
    Fin.ext (colReadingTableau_apply_firstCol lam h0_mem)
  have ht1 : t ⟨0, ⟨(k.val + 1, 0), h1_mem⟩⟩ =
      ((⟨k.val + 1, by omega⟩ : Fin r).cast (partitionEquivSizedMultiPartition r lam).2.symm) :=
    Fin.ext (colReadingTableau_apply_firstCol lam h1_mem)
  have hbox0 : t.boxCoord
      ((⟨k.val, by omega⟩ : Fin r).cast (partitionEquivSizedMultiPartition r lam).2.symm) =
      (0, k.val, 0) := by
    rw [← ht0]
    exact t.boxCoord_apply 0 ⟨(k.val, 0), h0_mem⟩
  have hbox1 : t.boxCoord
      ((⟨k.val + 1, by omega⟩ : Fin r).cast (partitionEquivSizedMultiPartition r lam).2.symm) =
      (0, k.val + 1, 0) := by
    rw [← ht1]
    exact t.boxCoord_apply 0 ⟨(k.val + 1, 0), h1_mem⟩
  refine ⟨?_, by rw [hbox0, hbox1]; dsimp only; omega⟩
  rw [StandardMultiTableau.not_isAdmissibleSwap_iff]
  have hc0 : (⟨k.val, by rw [(partitionEquivSizedMultiPartition r lam).2]; omega⟩ :
      Fin (partitionEquivSizedMultiPartition r lam).1.size) =
      ((⟨k.val, by omega⟩ : Fin r).cast (partitionEquivSizedMultiPartition r lam).2.symm) := rfl
  have hc1 : (⟨k.val + 1, by rw [(partitionEquivSizedMultiPartition r lam).2]; omega⟩ :
      Fin (partitionEquivSizedMultiPartition r lam).1.size) =
      ((⟨k.val + 1, by omega⟩ : Fin r).cast (partitionEquivSizedMultiPartition r lam).2.symm) := rfl
  rw [hc0, hc1, hbox0, hbox1]
  exact ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩

/-! ### 5. Split Wedderburn isomorphism for `(TauCeti.TypeAHeckeAlgebra F q r)ᵐᵒᵖ` -/

private noncomputable def reindexSeminormalAlgEquiv (F : Type u) [Field F] (r : ℕ) :
    (∀ mp : SizedMultiPartition 1 r, Module.End F (StandardMultiTableau mp.1 → F)) ≃ₐ[F]
      ∀ lam : r.Partition,
        Module.End F (StandardMultiTableau (partitionEquivSizedMultiPartition r lam).1 → F) :=
  { Equiv.piCongrLeft'
      (fun mp : SizedMultiPartition 1 r ↦ Module.End F (StandardMultiTableau mp.1 → F))
      (partitionEquivSizedMultiPartition r).symm with
    map_mul' := fun _ _ ↦ rfl
    map_add' := fun _ _ ↦ rfl
    commutes' := fun _ ↦ rfl }

private noncomputable def typeAHeckeOpWedderburnHom
    {F : Type u} [Field F] [CharZero F] {q : Fˣ} (hq : Transcendental ℚ (q : F))
    {r : ℕ} (hr : 1 ≤ r) :
    (TauCeti.TypeAHeckeAlgebra F q r)ᵐᵒᵖ →ₐ[F]
      ∀ lam : r.Partition,
        Module.End F (StandardMultiTableau (partitionEquivSizedMultiPartition r lam).1 → F) :=
  (reindexSeminormalAlgEquiv F r).toAlgHom.comp
    ((CyclotomicHeckeAlgebra.seminormalProductRep (isSemisimpleParam_sq_one hq r) hr).comp
      ((typeAHeckeEquivCyclotomic F q r).toAlgHom.comp
        (PaperLib.TypeAHeckeAlgebra.reverseOpEquiv q r).symm.toAlgHom))

private theorem typeAHeckeOpWedderburnHom_bijective
    {F : Type u} [Field F] [CharZero F] {q : Fˣ} (hq : Transcendental ℚ (q : F))
    {r : ℕ} (hr : 1 ≤ r) :
    Function.Bijective (typeAHeckeOpWedderburnHom hq hr) := by
  have hsurj : Function.Surjective (typeAHeckeOpWedderburnHom hq hr) :=
    (reindexSeminormalAlgEquiv F r).surjective.comp
      ((CyclotomicHeckeAlgebra.seminormalProductRep_surjective
        (isSemisimpleParam_sq_one hq r) hr).comp
        ((typeAHeckeEquivCyclotomic F q r).surjective.comp
          (PaperLib.TypeAHeckeAlgebra.reverseOpEquiv q r).symm.surjective))
  have : FiniteDimensional F (TauCeti.TypeAHeckeAlgebra F q r) :=
    Module.Finite.of_basis (TauCeti.TypeAHeckeAlgebra.basisTw q (TauCeti.permCoxeterSystem r))
  have : FiniteDimensional F (TauCeti.TypeAHeckeAlgebra F q r)ᵐᵒᵖ :=
    (PaperLib.TypeAHeckeAlgebra.reverseOpEquiv q r).toLinearEquiv.finiteDimensional
  have hdom : Module.finrank F (TauCeti.TypeAHeckeAlgebra F q r)ᵐᵒᵖ = r.factorial := by
    rw [← (PaperLib.TypeAHeckeAlgebra.reverseOpEquiv q r).toLinearEquiv.finrank_eq,
      TauCeti.TypeAHeckeAlgebra.finrank_eq_natCard (cs := TauCeti.permCoxeterSystem r),
      Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
  have hcod :
      Module.finrank F
        (∀ lam : r.Partition,
          Module.End F (StandardMultiTableau (partitionEquivSizedMultiPartition r lam).1 → F)) =
        r.factorial := by
    rw [Module.finrank_pi_fintype]
    have hterm : ∀ lam : r.Partition,
        Module.finrank F
          (Module.End F (StandardMultiTableau (partitionEquivSizedMultiPartition r lam).1 → F)) =
        Fintype.card (StandardMultiTableau (partitionEquivSizedMultiPartition r lam).1) ^ 2 := by
      intro lam
      rw [Module.finrank_linearMap, Module.finrank_pi, sq]
    simp_rw [hterm]
    rw [Fintype.sum_equiv (partitionEquivSizedMultiPartition r) _
      (fun mp : SizedMultiPartition 1 r ↦ Fintype.card (StandardMultiTableau mp.1) ^ 2)
      (fun _ ↦ rfl)]
    simpa [one_pow] using StandardMultiTableau.sum_card_standardMultiTableau_sq 1 r
  have hinj : Function.Injective (typeAHeckeOpWedderburnHom hq hr) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := (typeAHeckeOpWedderburnHom hq hr).toLinearMap) (hdom.trans hcod.symm)).mpr hsurj
  exact ⟨hinj, hsurj⟩

/-- Split Wedderburn algebra isomorphism from `(TauCeti.TypeAHeckeAlgebra F q r)ᵐᵒᵖ` onto the
product of endomorphism algebras of the seminormal Specht modules indexed by `r.Partition`, for
any characteristic-zero field `F`, transcendental `q : Fˣ`, and `1 ≤ r`. -/
noncomputable def typeAHeckeOpWedderburnEquiv
    {F : Type u} [Field F] [CharZero F] {q : Fˣ} (hq : Transcendental ℚ (q : F))
    {r : ℕ} (hr : 1 ≤ r) :
    (TauCeti.TypeAHeckeAlgebra F q r)ᵐᵒᵖ ≃ₐ[F]
      ∀ lam : r.Partition,
        Module.End F (StandardMultiTableau (partitionEquivSizedMultiPartition r lam).1 → F) :=
  AlgEquiv.ofBijective (typeAHeckeOpWedderburnHom hq hr)
    (typeAHeckeOpWedderburnHom_bijective hq hr)

/-- Explicit action of `typeAHeckeOpWedderburnEquiv` on the opposite Hecke generator
`op (T q k)`. -/
@[simp]
theorem typeAHeckeOpWedderburnEquiv_op_T
    {F : Type u} [Field F] [CharZero F] {q : Fˣ} (hq : Transcendental ℚ (q : F))
    {r : ℕ} (hr : 1 ≤ r) (k : Fin (r - 1)) (lam : r.Partition) :
    typeAHeckeOpWedderburnEquiv hq hr (MulOpposite.op (TauCeti.TypeAHeckeAlgebra.T q k)) lam =
      ((q⁻¹ : Fˣ) : F) •
        CyclotomicHeckeAlgebra.snT ((q : F) ^ 2) (fun _ : Fin 1 ↦ (1 : F)) k := by
  change (reindexSeminormalAlgEquiv F r)
    (CyclotomicHeckeAlgebra.seminormalProductRep (isSemisimpleParam_sq_one hq r) hr
      (typeAHeckeEquivCyclotomic F q r
        ((PaperLib.TypeAHeckeAlgebra.reverseOpEquiv q r).symm
          (MulOpposite.op (TauCeti.TypeAHeckeAlgebra.T q k))))) lam = _
  rw [PaperLib.TypeAHeckeAlgebra.reverseOpEquiv_symm_apply, MulOpposite.unop_op,
    PaperLib.TypeAHeckeAlgebra.reverse_T, typeAHeckeEquivCyclotomic_T, map_smul]
  change ((q⁻¹ : Fˣ) : F) •
    CyclotomicHeckeAlgebra.seminormalProductRep (isSemisimpleParam_sq_one hq r) hr
      (CyclotomicHeckeAlgebra.T F 1 r ((q : F) ^ 2) (fun _ ↦ 1) k)
      (partitionEquivSizedMultiPartition r lam) = _
  rw [CyclotomicHeckeAlgebra.seminormalProductRep_apply, CyclotomicHeckeAlgebra.seminormalRep_T]

private theorem sq_sub_one_ne_zero_of_transcendental {F : Type*} [Field F] [CharZero F] {q : Fˣ}
    (hq : Transcendental ℚ (q : F)) : (q : F) ^ 2 - 1 ≠ 0 := by
  simpa using pow_sub_pow_ne_zero_of_transcendental hq (by decide : (2 : ℕ) ≠ 0)

/-- For every parabolic generator `k ∈ youngParabolicSet μ` of `lam`, the opposite Hecke generator
`op (T q k)` acts on the row-reading basis vector of `lam` by the scalar `q`. -/
theorem typeAHeckeOpWedderburnEquiv_op_T_rowReading
    {F : Type u} [Field F] [CharZero F] {q : Fˣ} (hq : Transcendental ℚ (q : F))
    {n r : ℕ} (hr : 1 ≤ r) (lam : r.Partition) (hcard : lam.parts.card ≤ n) (k : Fin (r - 1))
    (hk : k ∈ youngParabolicSet
      ((antitoneWeakCompositionEquivPartitionBounded n r).symm ⟨lam, hcard⟩).1) :
    typeAHeckeOpWedderburnEquiv hq hr (MulOpposite.op (TauCeti.TypeAHeckeAlgebra.T q k)) lam
      (Pi.single (rowReadingTableau lam) (1 : F)) =
      (q : F) • Pi.single (rowReadingTableau lam) (1 : F) := by
  rw [typeAHeckeOpWedderburnEquiv_op_T, LinearMap.smul_apply, CyclotomicHeckeAlgebra.snT_single]
  obtain ⟨hnot, hdiff⟩ := rowReadingTableau_same_row_of_mem_youngParabolicSet lam hcard k hk
  simp only [hnot, ↓reduceDIte, add_zero, smul_smul]
  set Q : F := (q : F) ^ 2
  set c₀ : ℤ :=
    (((rowReadingTableau lam).boxCoord
      ((⟨k.val, by omega⟩ : Fin r).cast
        (partitionEquivSizedMultiPartition r lam).2.symm)).2.2 : ℤ) -
    (((rowReadingTableau lam).boxCoord
      ((⟨k.val, by omega⟩ : Fin r).cast
        (partitionEquivSizedMultiPartition r lam).2.symm)).2.1 : ℤ)
  have hres0 : CyclotomicHeckeAlgebra.tableauRes Q (fun _ : Fin 1 ↦ (1 : F))
      (rowReadingTableau lam) ⟨k.val, by omega⟩ = Q ^ c₀ := by
    simp [CyclotomicHeckeAlgebra.tableauRes_def, c₀]
  have hres1 : CyclotomicHeckeAlgebra.tableauRes Q (fun _ : Fin 1 ↦ (1 : F))
      (rowReadingTableau lam) ⟨k.val + 1, by omega⟩ = Q * Q ^ c₀ := by
    rw [CyclotomicHeckeAlgebra.tableauRes_def, one_mul, hdiff,
      zpow_add_one₀ (pow_ne_zero 2 q.ne_zero),
      mul_comm]
  rw [hres0, hres1]
  congr 1
  have hQ_ne : Q ≠ 0 := pow_ne_zero 2 q.ne_zero
  have hQc_ne : Q ^ c₀ ≠ 0 := zpow_ne_zero c₀ hQ_ne
  have hQ_sub : Q - 1 ≠ 0 := sq_sub_one_ne_zero_of_transcendental hq
  have hden : Q * Q ^ c₀ - Q ^ c₀ ≠ 0 := by
    have : Q * Q ^ c₀ - Q ^ c₀ = (Q - 1) * Q ^ c₀ := by ring
    rw [this]
    exact mul_ne_zero hQ_sub hQc_ne
  have hq_ne : (q : F) ≠ 0 := q.ne_zero
  simp only [Units.val_inv_eq_inv_val]
  field_simp [hden, hq_ne]
  rfl

/-- For every `k` with `k.val + 1 < lam.parts.card`, the opposite Hecke generator `op (T q k)`
acts on the column-reading basis vector of `lam` by the scalar `-q⁻¹`. -/
theorem typeAHeckeOpWedderburnEquiv_op_T_colReading
    {F : Type u} [Field F] [CharZero F] {q : Fˣ} (hq : Transcendental ℚ (q : F))
    {r : ℕ} (hr : 1 ≤ r) (lam : r.Partition) (k : Fin (r - 1))
    (hk : k.val + 1 < lam.parts.card) :
    typeAHeckeOpWedderburnEquiv hq hr (MulOpposite.op (TauCeti.TypeAHeckeAlgebra.T q k)) lam
      (Pi.single (colReadingTableau lam) (1 : F)) =
      (-((q⁻¹ : Fˣ) : F)) • Pi.single (colReadingTableau lam) (1 : F) := by
  rw [typeAHeckeOpWedderburnEquiv_op_T, LinearMap.smul_apply, CyclotomicHeckeAlgebra.snT_single]
  obtain ⟨hnot, hdiff⟩ := colReadingTableau_same_col_of_lt lam k hk
  simp only [hnot, ↓reduceDIte, add_zero, smul_smul]
  set Q : F := (q : F) ^ 2
  set c₁ : ℤ :=
    (((colReadingTableau lam).boxCoord
      ((⟨k.val + 1, by omega⟩ : Fin r).cast
        (partitionEquivSizedMultiPartition r lam).2.symm)).2.2 : ℤ) -
    (((colReadingTableau lam).boxCoord
      ((⟨k.val + 1, by omega⟩ : Fin r).cast
        (partitionEquivSizedMultiPartition r lam).2.symm)).2.1 : ℤ)
  have hres1 : CyclotomicHeckeAlgebra.tableauRes Q (fun _ : Fin 1 ↦ (1 : F))
      (colReadingTableau lam) ⟨k.val + 1, by omega⟩ = Q ^ c₁ := by
    simp [CyclotomicHeckeAlgebra.tableauRes_def, c₁]
  have hres0 : CyclotomicHeckeAlgebra.tableauRes Q (fun _ : Fin 1 ↦ (1 : F))
      (colReadingTableau lam) ⟨k.val, by omega⟩ = Q * Q ^ c₁ := by
    have hc0 :
        (((colReadingTableau lam).boxCoord
          ((⟨k.val, by omega⟩ : Fin r).cast
            (partitionEquivSizedMultiPartition r lam).2.symm)).2.2 : ℤ) -
        (((colReadingTableau lam).boxCoord
          ((⟨k.val, by omega⟩ : Fin r).cast
            (partitionEquivSizedMultiPartition r lam).2.symm)).2.1 : ℤ) = c₁ + 1 := by
      dsimp only [c₁]
      omega
    rw [CyclotomicHeckeAlgebra.tableauRes_def, one_mul, hc0,
      zpow_add_one₀ (pow_ne_zero 2 q.ne_zero),
      mul_comm]
  rw [hres0, hres1]
  congr 1
  have hQ_ne : Q ≠ 0 := pow_ne_zero 2 q.ne_zero
  have hQc_ne : Q ^ c₁ ≠ 0 := zpow_ne_zero c₁ hQ_ne
  have hQ_sub : Q - 1 ≠ 0 := sq_sub_one_ne_zero_of_transcendental hq
  have h1Q : 1 - Q ≠ 0 := neg_sub Q 1 ▸ neg_ne_zero.mpr hQ_sub
  have hden : Q ^ c₁ - Q * Q ^ c₁ ≠ 0 := by
    have : Q ^ c₁ - Q * Q ^ c₁ = -((Q - 1) * Q ^ c₁) := by ring
    rw [this]
    exact neg_ne_zero.mpr (mul_ne_zero hQ_sub hQc_ne)
  field_simp [hden, h1Q]
  ring

end PaperLib.RepresentationTheory.HeckeAlgebra
