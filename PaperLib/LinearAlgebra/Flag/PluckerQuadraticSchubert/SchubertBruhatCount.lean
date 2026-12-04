module

public import PaperLib.AlgebraicGeometry.FlagVarieties.GrassmannianCell
public import PaperLib.AlgebraicGeometry.FlagVarieties.ParabolicBruhat
public import PaperLib.LinearAlgebra.FiniteDimensional.GaussianBinomial
public import PaperLib.LinearAlgebra.Grassmannian.Basic
public import PaperLib.RingTheory.HabiroRing.QAnalogue
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Data.Fintype.Card
public import TauCeti.GroupTheory.Perm.Coxeter
public import TauCeti.GroupTheory.Perm.Inversion

import PaperLib.Combinatorics.Enumerative.Mahonian.Basic
import PaperLib.LinearAlgebra.FiniteDimensional.SubspaceCount
import PaperLib.LinearAlgebra.Flag.BruhatSchubert.CompleteFlagBruhat
import PaperLib.LinearAlgebra.Grassmannian.FiniteCard
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Perm
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Logic.Equiv.Defs
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.Ring
import TauCeti.GroupTheory.Perm.Poincare

/-!
# Grassmannian Schubert Cell Partitions, Gaussian Binomial Counts, and Complete-Flag Bruhat Cells

This module develops the cellular affine pavings and finite-field `q`-analogue counts for
Grassmannians and complete flag varieties.

## Main definitions

- `PaperLib.LinearAlgebra.Flag.grassmannianSchubertCellSub`: the Grassmannian Schubert cell
  `Ω_λ^∘(b)` lifted from `Submodule K V` to `Grassmannian K k V`.
- `PaperLib.LinearAlgebra.Flag.grassmannianSchubertCellSubEquiv`,
  `PaperLib.LinearAlgebra.Flag.grassmannianSchubertCellSubEquivFun`: canonical and affine
  coordinate equivalences `Ω_λ^∘(b) ≃ (Fin (k * m - |λ|) → K)`.
- `PaperLib.LinearAlgebra.Flag.grassmannianEquivSigmaSchubertCell`,
  `PaperLib.LinearAlgebra.Flag.grassmannianEquivSigmaAffine`: cellular disjoint-union
  decompositions of `Grassmannian K k V`.

## Main results

- `PaperLib.LinearAlgebra.Flag.sum_pow_card_boxDiagram_eq_qBinom`,
  `PaperLib.LinearAlgebra.Flag.sum_pow_codim_boxDiagram_eq_qBinom`: box-diagram `q`-binomial
  generating identities over any semiring `R`.
- `PaperLib.LinearAlgebra.Flag.schubertCell_partition_qBinomialCard_eq`: Grassmannian Schubert
  cell partition and finite-field cardinality `|Gr(k, 𝔽_q^n)| = qBinom q n k`.
- `PaperLib.LinearAlgebra.Flag.mahonian_sum_pow_length_eq_qFactorial`: Mahonian `q`-factorial
  identity matching Coxeter length and inversion-count generating functions over `S_n`.
- `PaperLib.LinearAlgebra.Flag.completeFlag_bruhatCell_qFactorial_mahonian`: complete-flag
  Bruhat cellular decomposition `Fl_n(F^n) = ⊔_{w ∈ S_n} C_w` and finite-field count `[n]_q!`.

## References

- W. Fulton, *Young Tableaux*, Cambridge University Press, 1996,
  doi:10.1017/cbo9780511626241.
- W. Fulton, *Intersection Theory*, 2nd ed., Springer-Verlag, 1998,
  doi:10.1007/978-1-4612-1700-8.
- R. P. Stanley, *Enumerative Combinatorics, Volume 1*, 2nd ed., Cambridge University Press, 2012,
  ISBN 978-1-107-60262-5.
-/

public section

namespace PaperLib.LinearAlgebra.Flag

/-! ### 1. Schubert Cell Partition and Gaussian Binomial Enumeration -/

section SchubertCellsAndQBinomial

/-- The Grassmannian Schubert cell `Ω_λ^∘(b)` lifted from `Submodule K V` to
`Grassmannian K k V`. -/
def grassmannianSchubertCellSub {K V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]
    {k m : ℕ} (b : Module.Basis (Fin (k + m)) K V) (lam : YoungDiagram.BoxDiagram k m) :
    Set (Grassmannian K k V) :=
  {U | U.submodule ∈ b.grassmannianSchubertCell lam}

/-- Definitional unfolding of `grassmannianSchubertCellSub`. -/
theorem grassmannianSchubertCellSub_def {K V : Type*} [DivisionRing K] [AddCommGroup V]
    [Module K V] {k m : ℕ} (b : Module.Basis (Fin (k + m)) K V)
    (lam : YoungDiagram.BoxDiagram k m) :
    grassmannianSchubertCellSub b lam = {U | U.submodule ∈ b.grassmannianSchubertCell lam} := by
  rfl

/-- Membership characterization for `grassmannianSchubertCellSub`: `U` lies in the cell `λ` iff
its jump pivots relative to `b` equal `lam.pivotFinset`. -/
@[simp, grind =]
theorem mem_grassmannianSchubertCellSub_iff {K V : Type*} [DivisionRing K] [AddCommGroup V]
    [Module K V] {k m : ℕ} {b : Module.Basis (Fin (k + m)) K V}
    {lam : YoungDiagram.BoxDiagram k m} {U : Grassmannian K k V} :
    U ∈ grassmannianSchubertCellSub b lam ↔ b.flagPivots U.submodule = lam.pivotFinset := by
  rw [grassmannianSchubertCellSub_def, Set.mem_ofPred_eq,
    Module.Basis.mem_grassmannianSchubertCell_iff]

/-- Canonical equivalence between the bundled Schubert cell `grassmannianSchubertCellSub b lam`
in `Grassmannian K k V` and `b.grassmannianSchubertCell lam` in `Submodule K V`. -/
def grassmannianSchubertCellSubEquiv {K V : Type*} [DivisionRing K] [AddCommGroup V]
    [Module K V] {k m : ℕ} (b : Module.Basis (Fin (k + m)) K V)
    (lam : YoungDiagram.BoxDiagram k m) :
    grassmannianSchubertCellSub b lam ≃ b.grassmannianSchubertCell lam where
  toFun U := ⟨U.1.submodule, Module.Basis.mem_grassmannianSchubertCell_iff.mpr
    (mem_grassmannianSchubertCellSub_iff.mp U.2)⟩
  invFun W := ⟨⟨W.1,
    have : FiniteDimensional K V := Module.Finite.of_basis b
    inferInstance,
    b.finrank_of_mem_grassmannianSchubertCell W.2⟩,
    mem_grassmannianSchubertCellSub_iff.mpr (Module.Basis.mem_grassmannianSchubertCell_iff.mp W.2)⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Evaluation of `grassmannianSchubertCellSubEquiv`. -/
@[simp]
theorem coe_grassmannianSchubertCellSubEquiv_apply {K V : Type*} [DivisionRing K]
    [AddCommGroup V] [Module K V] {k m : ℕ} (b : Module.Basis (Fin (k + m)) K V)
    (lam : YoungDiagram.BoxDiagram k m) (U : grassmannianSchubertCellSub b lam) :
    (grassmannianSchubertCellSubEquiv b lam U : Submodule K V) = U.1.submodule := by rfl

/-- Inverse evaluation of `grassmannianSchubertCellSubEquiv`. -/
@[simp]
theorem submodule_coe_grassmannianSchubertCellSubEquiv_symm_apply {K V : Type*} [DivisionRing K]
    [AddCommGroup V] [Module K V] {k m : ℕ} (b : Module.Basis (Fin (k + m)) K V)
    (lam : YoungDiagram.BoxDiagram k m) (W : b.grassmannianSchubertCell lam) :
    ((grassmannianSchubertCellSubEquiv b lam).symm W : Grassmannian K k V).submodule = W.1 := by
  rfl

/-- Affine coordinate equivalence `grassmannianSchubertCellSub b lam ≃ (Fin (k * m - |λ|) → K)`
obtained by composing `grassmannianSchubertCellSubEquiv` with
`Module.Basis.grassmannianSchubertCellEquivFun`. -/
noncomputable def grassmannianSchubertCellSubEquivFun {K V : Type*} [DivisionRing K]
    [AddCommGroup V] [Module K V] {k m : ℕ} (b : Module.Basis (Fin (k + m)) K V)
    (lam : YoungDiagram.BoxDiagram k m) :
    grassmannianSchubertCellSub b lam ≃ (Fin (k * m - lam.1.card) → K) :=
  (grassmannianSchubertCellSubEquiv b lam).trans (b.grassmannianSchubertCellEquivFun lam)

/-- Definitional unfolding of `grassmannianSchubertCellSubEquivFun`. -/
theorem grassmannianSchubertCellSubEquivFun_def {K V : Type*} [DivisionRing K] [AddCommGroup V]
    [Module K V] {k m : ℕ} (b : Module.Basis (Fin (k + m)) K V)
    (lam : YoungDiagram.BoxDiagram k m) :
    grassmannianSchubertCellSubEquivFun b lam =
      (grassmannianSchubertCellSubEquiv b lam).trans (b.grassmannianSchubertCellEquivFun lam) := by
  rfl

/-- Schubert cells in `Grassmannian K k V` indexed by distinct box diagrams are pairwise
disjoint. -/
theorem pairwiseDisjoint_grassmannianSchubertCellSub {K V : Type*} [DivisionRing K]
    [AddCommGroup V] [Module K V] {k m : ℕ} (b : Module.Basis (Fin (k + m)) K V) :
    Pairwise fun lam mu : YoungDiagram.BoxDiagram k m ↦
      Disjoint (grassmannianSchubertCellSub b lam) (grassmannianSchubertCellSub b mu) := by
  intro lam mu hne
  refine Set.disjoint_left.mpr fun U hlam hmu ↦ ?_
  exact Set.disjoint_left.mp (b.pairwiseDisjoint_grassmannianSchubertCell hne)
    (Module.Basis.mem_grassmannianSchubertCell_iff.mpr
      (mem_grassmannianSchubertCellSub_iff.mp hlam))
    (Module.Basis.mem_grassmannianSchubertCell_iff.mpr
      (mem_grassmannianSchubertCellSub_iff.mp hmu))

/-- The Schubert cells `grassmannianSchubertCellSub b lam` cover `Grassmannian K k V`. -/
theorem iUnion_grassmannianSchubertCellSub_eq_univ {K V : Type*} [DivisionRing K] [AddCommGroup V]
    [Module K V] {k m : ℕ} (b : Module.Basis (Fin (k + m)) K V) :
    (⋃ lam : YoungDiagram.BoxDiagram k m, grassmannianSchubertCellSub b lam) = Set.univ := by
  ext U
  simp only [Set.mem_iUnion, mem_grassmannianSchubertCellSub_iff, Set.mem_univ, iff_true]
  have hmem : U.submodule ∈ {W : Submodule K V | Module.finrank K W = k} := U.finrank_submodule
  rw [b.grassmannian_eq_iUnion_schubertCell] at hmem
  simpa only [Set.mem_iUnion, Module.Basis.mem_grassmannianSchubertCell_iff] using hmem

/-- Every point of `Grassmannian K k V` belongs to a unique Schubert cell. -/
theorem existsUnique_mem_grassmannianSchubertCellSub {K V : Type*} [DivisionRing K]
    [AddCommGroup V] [Module K V] {k m : ℕ} (b : Module.Basis (Fin (k + m)) K V)
    (U : Grassmannian K k V) :
    ∃! lam : YoungDiagram.BoxDiagram k m, U ∈ grassmannianSchubertCellSub b lam := by
  have hU : U ∈ ⋃ lam : YoungDiagram.BoxDiagram k m, grassmannianSchubertCellSub b lam := by
    rw [iUnion_grassmannianSchubertCellSub_eq_univ]; exact Set.mem_univ U
  obtain ⟨lam, hlam⟩ := Set.mem_iUnion.mp hU
  refine ⟨lam, hlam, fun mu hmu ↦ ?_⟩
  by_contra hne
  exact Set.disjoint_left.mp (pairwiseDisjoint_grassmannianSchubertCellSub b hne) hmu hlam

/-- Sigma-cell decomposition `Grassmannian K k V ≃ Σ λ, b.grassmannianSchubertCell λ`. -/
noncomputable def grassmannianEquivSigmaSchubertCell {K V : Type*} [DivisionRing K]
    [AddCommGroup V] [Module K V] {k m : ℕ} (b : Module.Basis (Fin (k + m)) K V) :
    Grassmannian K k V ≃ Σ lam : YoungDiagram.BoxDiagram k m, b.grassmannianSchubertCell lam where
  toFun U :=
    let lam := Classical.choose (existsUnique_mem_grassmannianSchubertCellSub b U)
    ⟨lam, ⟨U.submodule, Module.Basis.mem_grassmannianSchubertCell_iff.mpr
      (mem_grassmannianSchubertCellSub_iff.mp
        (Classical.choose_spec (existsUnique_mem_grassmannianSchubertCellSub b U)).1)⟩⟩
  invFun p :=
    ⟨p.2.1, have : FiniteDimensional K V := Module.Finite.of_basis b
      inferInstance, b.finrank_of_mem_grassmannianSchubertCell p.2.2⟩
  left_inv _ := rfl
  right_inv := by
    rintro ⟨lam, W, hW⟩
    have : FiniteDimensional K V := Module.Finite.of_basis b
    let U : Grassmannian K k V :=
      ⟨W, inferInstance, b.finrank_of_mem_grassmannianSchubertCell hW⟩
    have hmem : U ∈ grassmannianSchubertCellSub b lam :=
      mem_grassmannianSchubertCellSub_iff.mpr
        (Module.Basis.mem_grassmannianSchubertCell_iff.mp hW)
    have huniq :
        Classical.choose (existsUnique_mem_grassmannianSchubertCellSub b U) = lam :=
      ((Classical.choose_spec (existsUnique_mem_grassmannianSchubertCellSub b U)).2
        lam hmem).symm
    refine Sigma.ext huniq ?_
    refine (Subtype.heq_iff_coe_eq (fun x ↦ ?_)).mpr rfl
    change x ∈ b.grassmannianSchubertCell
        (Classical.choose (existsUnique_mem_grassmannianSchubertCellSub b U)) ↔
      x ∈ b.grassmannianSchubertCell lam
    rw [huniq]

/-- Inverse evaluation of `grassmannianEquivSigmaSchubertCell`. -/
@[simp]
theorem submodule_grassmannianEquivSigmaSchubertCell_symm_apply {K V : Type*} [DivisionRing K]
    [AddCommGroup V] [Module K V] {k m : ℕ} (b : Module.Basis (Fin (k + m)) K V)
    (p : Σ lam : YoungDiagram.BoxDiagram k m, b.grassmannianSchubertCell lam) :
    ((grassmannianEquivSigmaSchubertCell b).symm p).submodule = p.2.1 := by rfl

/-- Full affine-cell decomposition
`Grassmannian K k V ≃ Σ λ : BoxDiagram k m, Fin (k * m - |λ|) → K`. -/
noncomputable def grassmannianEquivSigmaAffine {K V : Type*} [DivisionRing K] [AddCommGroup V]
    [Module K V] {k m : ℕ} (b : Module.Basis (Fin (k + m)) K V) :
    Grassmannian K k V ≃
      Σ lam : YoungDiagram.BoxDiagram k m, (Fin (k * m - lam.1.card) → K) :=
  (grassmannianEquivSigmaSchubertCell b).trans
    (Equiv.sigmaCongrRight fun lam ↦ b.grassmannianSchubertCellEquivFun lam)

/-- Definitional unfolding of `grassmannianEquivSigmaAffine`. -/
theorem grassmannianEquivSigmaAffine_def {K V : Type*} [DivisionRing K] [AddCommGroup V]
    [Module K V] {k m : ℕ} (b : Module.Basis (Fin (k + m)) K V) :
    grassmannianEquivSigmaAffine b =
      (grassmannianEquivSigmaSchubertCell b).trans
        (Equiv.sigmaCongrRight fun lam ↦ b.grassmannianSchubertCellEquivFun lam) := by rfl

/-- Cardinality of a Grassmannian Schubert cell over a division ring `K`:
`Nat.card (b.grassmannianSchubertCell lam) = Nat.card K ^ (k * m - lam.1.card)`. -/
theorem natCard_grassmannianSchubertCell {K V : Type*} [DivisionRing K]
    [AddCommGroup V] [Module K V] {k m : ℕ} (b : Module.Basis (Fin (k + m)) K V)
    (lam : YoungDiagram.BoxDiagram k m) :
    Nat.card (b.grassmannianSchubertCell lam) = Nat.card K ^ (k * m - lam.1.card) := by
  rw [Nat.card_congr (b.grassmannianSchubertCellEquivFun lam), Nat.card_fun, Nat.card_fin]

/-- Cardinality of `grassmannianSchubertCellSub b lam` over a division ring `K`. -/
theorem natCard_grassmannianSchubertCellSub {K V : Type*} [DivisionRing K]
    [AddCommGroup V] [Module K V] {k m : ℕ} (b : Module.Basis (Fin (k + m)) K V)
    (lam : YoungDiagram.BoxDiagram k m) :
    Nat.card (grassmannianSchubertCellSub b lam) = Nat.card K ^ (k * m - lam.1.card) := by
  rw [Nat.card_congr (grassmannianSchubertCellSubEquivFun b lam), Nat.card_fun, Nat.card_fin]

private theorem boxDiagram_eq_bot_of_zero {k m : ℕ} (h : k = 0 ∨ m = 0)
    (lam : YoungDiagram.BoxDiagram k m) :
    lam = ⟨⊥, YoungDiagram.fitsInBox_bot k m⟩ := by
  refine Subtype.ext (YoungDiagram.rowLen_injective (funext fun i ↦ ?_))
  rw [YoungDiagram.rowLen_bot]
  rcases h with rfl | rfl
  · exact YoungDiagram.rowLen_eq_zero_of_colLen_le (lam.colLen_zero_le.trans (Nat.zero_le i))
  · exact Nat.eq_zero_of_le_zero ((lam.1.rowLen_anti 0 i i.zero_le).trans (lam.rowLen_le 0))

private def boxRowLeEquiv (k m : ℕ) :
    {lam : YoungDiagram.BoxDiagram (k + 1) (m + 1) // lam.1.rowLen 0 ≤ m} ≃
      YoungDiagram.BoxDiagram (k + 1) m where
  toFun lam := ⟨lam.1.1, YoungDiagram.fitsInBox_iff.mpr ⟨lam.1.colLen_zero_le, lam.2⟩⟩
  invFun nu :=
    ⟨⟨nu.1, YoungDiagram.fitsInBox_iff.mpr ⟨nu.colLen_zero_le, (nu.rowLen_le 0).trans m.le_succ⟩⟩,
      nu.rowLen_le 0⟩
  left_inv _ := rfl
  right_inv _ := rfl

private lemma antitone_rowLen_succ {k m : ℕ} (lam : YoungDiagram.BoxDiagram (k + 1) (m + 1)) :
    Antitone (fun i : Fin k ↦ lam.1.rowLen (i.1 + 1)) :=
  fun _ _ hij ↦ lam.1.rowLen_anti _ _ (Nat.add_le_add_right hij 1)

private def boxDropRow0 {k m : ℕ} (lam : YoungDiagram.BoxDiagram (k + 1) (m + 1)) :
    YoungDiagram.BoxDiagram k (m + 1) :=
  ⟨YoungDiagram.ofRowLensFin (fun i : Fin k ↦ lam.1.rowLen (i.1 + 1))
    (antitone_rowLen_succ lam),
    YoungDiagram.fitsInBox_iff.mpr ⟨YoungDiagram.colLen_zero_ofRowLensFin_le _ _, by
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · rw [YoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le _ _ le_rfl]
        exact Nat.zero_le (m + 1)
      · rw [show (0 : ℕ) = ((⟨0, hk⟩ : Fin k) : ℕ) from rfl, YoungDiagram.rowLen_ofRowLensFin]
        exact (lam.1.rowLen_anti 0 1 (Nat.zero_le 1)).trans (lam.rowLen_le 0)⟩⟩

private lemma rowLen_boxDropRow0 {k m : ℕ} (lam : YoungDiagram.BoxDiagram (k + 1) (m + 1))
    (i : ℕ) : (boxDropRow0 lam).1.rowLen i = lam.1.rowLen (i + 1) := by
  by_cases hi : i < k
  · rw [boxDropRow0, show i = ((⟨i, hi⟩ : Fin k) : ℕ) from rfl, YoungDiagram.rowLen_ofRowLensFin]
  · have hge : k ≤ i := not_lt.mp hi
    rw [boxDropRow0, YoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le _ _ hge,
      YoungDiagram.rowLen_eq_zero_of_colLen_le (lam.colLen_zero_le.trans (Nat.succ_le_succ hge))]

private lemma antitone_consFullRow0 {k m : ℕ} (nu : YoungDiagram.BoxDiagram k (m + 1)) :
    Antitone (Fin.cons (m + 1) (fun i : Fin k ↦ nu.1.rowLen i.1)) := by
  intro i j
  refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j <;> intro hij
  · exact le_rfl
  · exact nu.rowLen_le j'.1
  · exact absurd hij (Fin.not_le.mpr (Fin.succ_pos i'))
  · exact nu.1.rowLen_anti i'.1 j'.1 (Fin.succ_le_succ_iff.mp hij)

private def boxConsFullRow0 {k m : ℕ} (nu : YoungDiagram.BoxDiagram k (m + 1)) :
    YoungDiagram.BoxDiagram (k + 1) (m + 1) :=
  ⟨YoungDiagram.ofRowLensFin (Fin.cons (m + 1) (fun i : Fin k ↦ nu.1.rowLen i.1))
    (antitone_consFullRow0 nu),
    YoungDiagram.fitsInBox_iff.mpr ⟨YoungDiagram.colLen_zero_ofRowLensFin_le _ _, by
      rw [show (0 : ℕ) = ((0 : Fin (k + 1)) : ℕ) from rfl, YoungDiagram.rowLen_ofRowLensFin]
      simp⟩⟩

private lemma rowLen_boxConsFullRow0_zero {k m : ℕ} (nu : YoungDiagram.BoxDiagram k (m + 1)) :
    (boxConsFullRow0 nu).1.rowLen 0 = m + 1 := by
  rw [boxConsFullRow0, show (0 : ℕ) = ((0 : Fin (k + 1)) : ℕ) from rfl,
    YoungDiagram.rowLen_ofRowLensFin]
  simp

private lemma rowLen_boxConsFullRow0_succ {k m : ℕ} (nu : YoungDiagram.BoxDiagram k (m + 1))
    (i : ℕ) : (boxConsFullRow0 nu).1.rowLen (i + 1) = nu.1.rowLen i := by
  by_cases hi : i < k
  · rw [boxConsFullRow0, show i + 1 = ((⟨i, hi⟩ : Fin k).succ : ℕ) from rfl,
      YoungDiagram.rowLen_ofRowLensFin]
    exact @Fin.cons_succ k (fun _ ↦ ℕ) (m + 1) (fun j : Fin k ↦ nu.1.rowLen j.1) ⟨i, hi⟩
  · have hge : k + 1 ≤ i + 1 := Nat.succ_le_succ (not_lt.mp hi)
    rw [boxConsFullRow0, YoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le _ _ hge,
      YoungDiagram.rowLen_eq_zero_of_colLen_le (nu.colLen_zero_le.trans (not_lt.mp hi))]

private def boxFirstRowFullEquiv (k m : ℕ) :
    {lam : YoungDiagram.BoxDiagram (k + 1) (m + 1) // ¬ lam.1.rowLen 0 ≤ m} ≃
      YoungDiagram.BoxDiagram k (m + 1) where
  toFun lam := boxDropRow0 lam.1
  invFun nu := ⟨boxConsFullRow0 nu, by
    rw [rowLen_boxConsFullRow0_zero]
    omega⟩
  left_inv lam := by
    apply Subtype.ext; apply Subtype.ext; apply YoungDiagram.rowLen_injective; funext i
    have htop : lam.1.1.rowLen 0 = m + 1 := by
      have := lam.1.rowLen_le 0; have := lam.2; omega
    rcases i with _ | i
    · exact (rowLen_boxConsFullRow0_zero _).trans htop.symm
    · exact (rowLen_boxConsFullRow0_succ _ i).trans (rowLen_boxDropRow0 lam.1 i)
  right_inv nu := by
    apply Subtype.ext; apply YoungDiagram.rowLen_injective; funext i
    exact (rowLen_boxDropRow0 _ i).trans (rowLen_boxConsFullRow0_succ nu i)

private lemma card_boxDiagram_eq_sum_rowLen {k m : ℕ} (mu : YoungDiagram.BoxDiagram k m) :
    mu.1.card = ∑ i : Fin k, mu.1.rowLen i.1 :=
  (congrArg YoungDiagram.card (YoungDiagram.ofRowLensFin_rowLen mu.1 mu.colLen_zero_le).symm).trans
    (YoungDiagram.card_ofRowLensFin _ _)

private lemma card_boxFirstRowFullEquiv {k m : ℕ}
    (lam : {lam : YoungDiagram.BoxDiagram (k + 1) (m + 1) // ¬ lam.1.rowLen 0 ≤ m}) :
    lam.1.1.card = (m + 1) + (boxFirstRowFullEquiv k m lam).1.card := by
  have htop : lam.1.1.rowLen 0 = m + 1 := by
    have := lam.1.rowLen_le 0; have := lam.2; omega
  rw [card_boxDiagram_eq_sum_rowLen lam.1,
    card_boxDiagram_eq_sum_rowLen (boxFirstRowFullEquiv k m lam),
    Fin.sum_univ_succ, Fin.val_zero, htop]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change lam.1.1.rowLen (i.1 + 1) = (boxDropRow0 lam.1).1.rowLen i.1
  exact (rowLen_boxDropRow0 lam.1 i.1).symm

/-- **Box-diagram $q$-binomial generating identity**: over any semiring `R`, summing `q ^ |λ|`
over all Young diagrams `λ` fitting in the `k × m` rectangle equals `qBinom q (k + m) k`. -/
theorem sum_pow_card_boxDiagram_eq_qBinom {R : Type*} [Semiring R] (q : R) (k m : ℕ) :
    ∑ lam : YoungDiagram.BoxDiagram k m, q ^ lam.1.card = qBinom q (k + m) k := by
  suffices h : ∀ s k m, k + m = s →
      ∑ lam : YoungDiagram.BoxDiagram k m, q ^ lam.1.card = qBinom q (k + m) k from
    h (k + m) k m rfl
  intro s
  induction s with
  | zero =>
    intro k m hkm
    obtain ⟨rfl, rfl⟩ : k = 0 ∧ m = 0 := ⟨by omega, by omega⟩
    rw [Finset.sum_eq_single ⟨⊥, YoungDiagram.fitsInBox_bot 0 0⟩
      (fun lam _ hne ↦ absurd (boxDiagram_eq_bot_of_zero (.inl rfl) lam) hne)
      (fun h ↦ absurd (Finset.mem_univ _) h)]
    simp [YoungDiagram.card]
  | succ s ih =>
    intro k m hkm
    rcases k with _ | k
    · rw [Finset.sum_eq_single ⟨⊥, YoungDiagram.fitsInBox_bot 0 m⟩
        (fun lam _ hne ↦ absurd (boxDiagram_eq_bot_of_zero (.inl rfl) lam) hne)
        (fun h ↦ absurd (Finset.mem_univ _) h)]
      simp [YoungDiagram.card]
    rcases m with _ | m
    · rw [Finset.sum_eq_single ⟨⊥, YoungDiagram.fitsInBox_bot (k + 1) 0⟩
        (fun lam _ hne ↦ absurd (boxDiagram_eq_bot_of_zero (.inr rfl) lam) hne)
        (fun h ↦ absurd (Finset.mem_univ _) h)]
      simp [YoungDiagram.card]
    classical
    have hsplit := (Fintype.sum_equiv
      (Equiv.sumCompl (fun lam : YoungDiagram.BoxDiagram (k + 1) (m + 1) ↦ lam.1.rowLen 0 ≤ m))
      (Sum.elim
        (fun lam : {lam : YoungDiagram.BoxDiagram (k + 1) (m + 1) // lam.1.rowLen 0 ≤ m} ↦
          q ^ lam.1.1.card)
        (fun lam : {lam : YoungDiagram.BoxDiagram (k + 1) (m + 1) // ¬ lam.1.rowLen 0 ≤ m} ↦
          q ^ lam.1.1.card))
      (fun lam : YoungDiagram.BoxDiagram (k + 1) (m + 1) ↦ q ^ lam.1.card)
      (fun x ↦ by rcases x with _ | _ <;> rfl)).symm
    rw [hsplit, Fintype.sum_sum_type]
    have hle :
        ∑ lam : {lam : YoungDiagram.BoxDiagram (k + 1) (m + 1) // lam.1.rowLen 0 ≤ m},
          q ^ lam.1.1.card = qBinom q (k + 1 + m) (k + 1) := by
      rw [Fintype.sum_equiv (boxRowLeEquiv k m) (fun lam ↦ q ^ lam.1.1.card)
        (fun nu ↦ q ^ nu.1.card) (fun _ ↦ rfl), ih (k + 1) m (by omega)]
    have hgt :
        ∑ lam : {lam : YoungDiagram.BoxDiagram (k + 1) (m + 1) // ¬ lam.1.rowLen 0 ≤ m},
          q ^ lam.1.1.card = q ^ (m + 1) * qBinom q (k + (m + 1)) k := by
      rw [Fintype.sum_equiv (boxFirstRowFullEquiv k m) (fun lam ↦ q ^ lam.1.1.card)
        (fun nu ↦ q ^ (m + 1) * q ^ nu.1.card)
        (fun lam ↦ by rw [card_boxFirstRowFullEquiv lam, pow_add]),
        ← Finset.mul_sum, ih k (m + 1) (by omega)]
    dsimp only [Sum.elim_inl, Sum.elim_inr]
    rw [hle, hgt, show k + 1 + (m + 1) = (k + m + 1) + 1 by omega,
      qBinom_succ_succ_dual q (k + m + 1) k, show k + 1 + m = k + m + 1 by omega,
      show k + (m + 1) = k + m + 1 by omega, show k + m + 1 - k = m + 1 by omega, add_comm]

/-- Complementary-cell sum identity: summing `q ^ (k * m - |λ|)` over `BoxDiagram k m` also
equals `qBinom q (k + m) k`, via the complement involution `YoungDiagram.BoxDiagram.dual`. -/
theorem sum_pow_codim_boxDiagram_eq_qBinom {R : Type*} [Semiring R] (q : R) (k m : ℕ) :
    ∑ lam : YoungDiagram.BoxDiagram k m, q ^ (k * m - lam.1.card) = qBinom q (k + m) k := by
  let dualEquiv : YoungDiagram.BoxDiagram k m ≃ YoungDiagram.BoxDiagram k m :=
    ⟨YoungDiagram.BoxDiagram.dual, YoungDiagram.BoxDiagram.dual,
      YoungDiagram.BoxDiagram.dual_dual, YoungDiagram.BoxDiagram.dual_dual⟩
  have hcard : ∀ lam : YoungDiagram.BoxDiagram k m,
      k * m - lam.1.card = (dualEquiv lam).1.card := fun lam ↦ by
    change k * m - lam.1.card = lam.dual.1.card
    have h := lam.card_add_card_dual
    omega
  rw [Fintype.sum_equiv dualEquiv (fun lam ↦ q ^ (k * m - lam.1.card))
    (fun nu ↦ q ^ nu.1.card) (fun lam ↦ by rw [hcard lam])]
  exact sum_pow_card_boxDiagram_eq_qBinom q k m

/-- Exact identification of `qBinom` (`GaussianBinomial`) with `QAnalogue.qBinom` (`QAnalogue`)
over any semiring `R`. -/
theorem qBinom_eq_qAnalogue {R : Type*} [Semiring R] (q : R) (n k : ℕ) :
    qBinom q n k = QAnalogue.qBinom q n k := by
  induction n generalizing k with
  | zero => cases k <;> simp [qBinom_def]
  | succ n ih =>
    cases k with
    | zero => simp [qBinom_def]
    | succ k => rw [qBinom_succ_succ, QAnalogue.qBinom_succ_succ, ih, ih]

/-- General-field Schubert partition and affine cell parameterization of `Grassmannian K k V`. -/
theorem schubertCell_partition_affine {K V : Type*} [DivisionRing K] [AddCommGroup V]
    [Module K V] {k m : ℕ} (b : Module.Basis (Fin (k + m)) K V) :
    (Pairwise fun lam mu : YoungDiagram.BoxDiagram k m ↦
      Disjoint (b.grassmannianSchubertCell lam) (b.grassmannianSchubertCell mu)) ∧
    ({W : Submodule K V | Module.finrank K W = k} =
      ⋃ lam : YoungDiagram.BoxDiagram k m, b.grassmannianSchubertCell lam) ∧
    (∀ lam : YoungDiagram.BoxDiagram k m,
      Nonempty (b.grassmannianSchubertCell lam ≃ (Fin (k * m - lam.1.card) → K))) ∧
    Nonempty (Grassmannian K k V ≃
      Σ lam : YoungDiagram.BoxDiagram k m, (Fin (k * m - lam.1.card) → K)) :=
  ⟨b.pairwiseDisjoint_grassmannianSchubertCell, b.grassmannian_eq_iUnion_schubertCell,
    fun lam ↦ ⟨b.grassmannianSchubertCellEquivFun lam⟩, ⟨grassmannianEquivSigmaAffine b⟩⟩

/-- Finite-field Grassmannian cardinality expressed as the box-diagram generating sum
`∑ λ : BoxDiagram k m, Fintype.card F ^ |λ|`. -/
theorem natCard_grassmannian_eq_sum_pow_card_boxDiagram {F V : Type*} [DivisionRing F] [Fintype F]
    [AddCommGroup V] [Module F V] {k m : ℕ} (b : Module.Basis (Fin (k + m)) F V) :
    Nat.card (Grassmannian F k V) =
      ∑ lam : YoungDiagram.BoxDiagram k m, Fintype.card F ^ lam.1.card := by
  have hsum :
      Nat.card (Grassmannian F k V) =
        ∑ lam : YoungDiagram.BoxDiagram k m, Fintype.card F ^ (k * m - lam.1.card) := by
    rw [Nat.card_congr (grassmannianEquivSigmaAffine b), Nat.card_sigma]
    refine Finset.sum_congr rfl fun lam _ ↦ ?_
    rw [Nat.card_fun, Nat.card_fin, Nat.card_eq_fintype_card]
  rw [hsum, sum_pow_codim_boxDiagram_eq_qBinom]
  exact (sum_pow_card_boxDiagram_eq_qBinom (Fintype.card F) k m).symm

/-- **Grassmannian Schubert cell partition and $q$-binomial cardinality theorem**: for any finite
field or division ring `F` of order `q = Fintype.card F`, any ordered basis `b` of `V` over `F`
indexed by `Fin (k + m)` partitions the `k`-dimensional subspaces into disjoint affine Schubert
cells `b.grassmannianSchubertCell lam` parametrized by `b.grassmannianSchubertCellEquivFun lam`,
and `|Grassmannian F k V| = qBinom q (k + m) k = ∑ lam, q ^ |lam|`. -/
theorem schubertCell_partition_qBinomialCard_eq {F V : Type*} [DivisionRing F] [Fintype F]
    [AddCommGroup V] [Module F V] {k m : ℕ} (b : Module.Basis (Fin (k + m)) F V) :
    (Pairwise fun lam mu : YoungDiagram.BoxDiagram k m ↦
      Disjoint (b.grassmannianSchubertCell lam) (b.grassmannianSchubertCell mu)) ∧
    ({W : Submodule F V | Module.finrank F W = k} =
      ⋃ lam : YoungDiagram.BoxDiagram k m, b.grassmannianSchubertCell lam) ∧
    (∀ lam : YoungDiagram.BoxDiagram k m,
      Nonempty (b.grassmannianSchubertCell lam ≃ (Fin (k * m - lam.1.card) → F)) ∧
        Nat.card (b.grassmannianSchubertCell lam) =
          Fintype.card F ^ (k * m - lam.1.card)) ∧
    Nat.card (Grassmannian F k V) = qBinom (Fintype.card F) (k + m) k ∧
    Nat.card (Grassmannian F k V) =
      ∑ lam : YoungDiagram.BoxDiagram k m, Fintype.card F ^ lam.1.card ∧
    ∑ lam : YoungDiagram.BoxDiagram k m, Fintype.card F ^ lam.1.card =
      qBinom (Fintype.card F) (k + m) k := by
  have hcell : ∀ lam : YoungDiagram.BoxDiagram k m,
      Nat.card (b.grassmannianSchubertCell lam) = Fintype.card F ^ (k * m - lam.1.card) := by
    intro lam
    rw [natCard_grassmannianSchubertCell, Nat.card_eq_fintype_card]
  have hcard : Nat.card (Grassmannian F k V) =
      ∑ lam : YoungDiagram.BoxDiagram k m, Fintype.card F ^ lam.1.card :=
    natCard_grassmannian_eq_sum_pow_card_boxDiagram b
  have hsum_lam : ∑ lam : YoungDiagram.BoxDiagram k m, Fintype.card F ^ lam.1.card =
      qBinom (Fintype.card F) (k + m) k :=
    sum_pow_card_boxDiagram_eq_qBinom (Fintype.card F) k m
  exact ⟨b.pairwiseDisjoint_grassmannianSchubertCell, b.grassmannian_eq_iUnion_schubertCell,
    fun lam ↦ ⟨⟨b.grassmannianSchubertCellEquivFun lam⟩, hcell lam⟩,
    hcard.trans hsum_lam, hcard, hsum_lam⟩

/-- Grassmannian cardinality over `F^n` for arbitrary `k, n : ℕ`, matching `Submodule` and
`Projectivization.Subspace` counts when `k = 1`. -/
theorem grassmannian_fin_card_qBinom (F : Type*) [DivisionRing F] [Fintype F] (k n : ℕ) :
    Nat.card (Grassmannian F k (Fin n → F)) = qBinom (Fintype.card F) n k ∧
      Nat.card {W : Submodule F (Fin n → F) // Module.finrank F W = k} =
        qBinom (Fintype.card F) n k := by
  have h1 : Nat.card (Grassmannian F k (Fin n → F)) = qBinom (Fintype.card F) n k := by
    rw [Grassmannian.natCard_eq_qBinom, Nat.card_eq_fintype_card, Module.finrank_fin_fun]
  have h2 : Nat.card {W : Submodule F (Fin n → F) // Module.finrank F W = k} =
      qBinom (Fintype.card F) n k := by
    rw [Submodule.natCard_finrank_eq, Nat.card_eq_fintype_card, Module.finrank_fin_fun]
  exact ⟨h1, h2⟩

end SchubertCellsAndQBinomial

/-! ### 2. Complete-Flag Bruhat Partition and Mahonian `q`-Factorial Identity -/

section CompleteFlagBruhatAndMahonian

/-- **Mahonian $q$-factorial identity**: over any commutative semiring `R`, the Coxeter length
generating function over `Equiv.Perm (Fin n)` equals `QAnalogue.qFactorial q n` and also agrees
with the inversion-count generating function and the product of $q$-integers. -/
theorem mahonian_sum_pow_length_eq_qFactorial {R : Type*} [CommSemiring R] (q : R) (n : ℕ) :
    (∑ w : Equiv.Perm (Fin n), q ^ (TauCeti.permCoxeterSystem n).length w) =
        QAnalogue.qFactorial q n ∧
      (∑ w : Equiv.Perm (Fin n), q ^ (Finset.univ.inversions ⇑w).card) =
        QAnalogue.qFactorial q n ∧
      QAnalogue.qFactorial q n = ∏ d ∈ Finset.Icc 1 n, QAnalogue.qInt q d := by
  have h1 :
      (∑ w : Equiv.Perm (Fin n), q ^ (TauCeti.permCoxeterSystem n).length w) =
        QAnalogue.qFactorial q n := by
    rw [← eval_schubertPoincarePolynomial_eq_sum,
      eval_schubertPoincarePolynomial]
  have h2 :
      (∑ w : Equiv.Perm (Fin n), q ^ (Finset.univ.inversions ⇑w).card) =
        QAnalogue.qFactorial q n := by
    rw [← PaperLib.Equiv.Perm.sum_pow_invCount_eq_qFactorial q n]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [PaperLib.Equiv.Perm.invCount_def]
  exact ⟨h1, h2, QAnalogue.qFactorial_eq_prod_Icc q n⟩

/-- Relating `QAnalogue.qFactorial q n` to a product of rank-`1` Gaussian binomial coefficients
`qBinom q d 1` and evaluating at `q = 1` to recover `n! = Fintype.card (Equiv.Perm (Fin n))`. -/
theorem qFactorial_eq_prod_qBinom_one {R : Type*} [CommSemiring R] (q : R) (n : ℕ) :
    QAnalogue.qFactorial q n = ∏ d ∈ Finset.Icc 1 n, qBinom q d 1 ∧
      QAnalogue.qFactorial (1 : R) n = (Fintype.card (Equiv.Perm (Fin n)) : R) := by
  refine ⟨?_, ?_⟩
  · rw [QAnalogue.qFactorial_eq_prod_Icc]
    refine Finset.prod_congr rfl fun d _ ↦ ?_
    rw [qBinom_one_right, QAnalogue.qInt_def]
  · rw [QAnalogue.qFactorial_one_left, Fintype.card_perm, Fintype.card_fin]

/-- General-field Bruhat partition and affine cell parameterization of
`Module.CompleteFlag K n (Fin n → K)`. -/
theorem completeFlag_bruhatPartition_and_affine (K : Type*) [Field K] (n : ℕ) :
    Pairwise (Function.onFun Disjoint (Module.CompleteFlag.bruhatCell K (n := n))) ∧
      (⋃ w : Equiv.Perm (Fin n), Module.CompleteFlag.bruhatCell K w) = Set.univ ∧
      (∀ F : Module.CompleteFlag K n (Fin n → K),
        ∃! w : Equiv.Perm (Fin n), F ∈ Module.CompleteFlag.bruhatCell K w) ∧
      (∀ w : Equiv.Perm (Fin n),
        Nonempty (Module.CompleteFlag.bruhatCell K w ≃
          (Fin ((TauCeti.permCoxeterSystem n).length w) → K))) ∧
      Nonempty (Module.CompleteFlag K n (Fin n → K) ≃
        Σ w : Equiv.Perm (Fin n), (Fin ((TauCeti.permCoxeterSystem n).length w) → K)) := by
  obtain ⟨hdisj, hunion, huniq⟩ := completeFlag_bruhatPartition K n
  exact ⟨hdisj, hunion, huniq,
    fun w ↦ ⟨bruhatCellEquivAffine K w⟩,
    ⟨completeFlagEquivSigmaAffine K n⟩⟩

/-- **Complete-flag Bruhat cellular partition and Mahonian $q$-factorial theorem**: over any
finite field `F` of order `q = Fintype.card F`, the Bruhat cells partition
`Module.CompleteFlag F n (Fin n → F)` via `completeFlag_bruhatPartition`, each Bruhat cell
`C_w` admits the affine parameterization `bruhatCellEquivAffine F w : C_w ≃ (Fin ℓ(w) → F)` of
cardinality `q ^ ℓ(w)`, and summing over `S_n` matches both `[n]_q!` and
`|Module.CompleteFlag F n (Fin n → F)|`. -/
theorem completeFlag_bruhatCell_qFactorial_mahonian (F : Type*) [Field F] [Fintype F] (n : ℕ) :
    Pairwise (Function.onFun Disjoint (Module.CompleteFlag.bruhatCell F (n := n))) ∧
      (⋃ w : Equiv.Perm (Fin n), Module.CompleteFlag.bruhatCell F w) = Set.univ ∧
      (∀ w : Equiv.Perm (Fin n),
        Nonempty (Module.CompleteFlag.bruhatCell F w ≃
          (Fin ((TauCeti.permCoxeterSystem n).length w) → F)) ∧
          Nat.card (Module.CompleteFlag.bruhatCell F w) =
            Fintype.card F ^ (TauCeti.permCoxeterSystem n).length w) ∧
      (∑ w : Equiv.Perm (Fin n),
        Fintype.card F ^ (TauCeti.permCoxeterSystem n).length w) =
          QAnalogue.qFactorial (Fintype.card F) n ∧
      Nat.card (Module.CompleteFlag F n (Fin n → F)) =
        QAnalogue.qFactorial (Fintype.card F) n ∧
      Nat.card (Module.CompleteFlag F n (Fin n → F)) =
        ∑ w : Equiv.Perm (Fin n),
          Fintype.card F ^ (TauCeti.permCoxeterSystem n).length w := by
  obtain ⟨hdisj, hunion, _⟩ := completeFlag_bruhatPartition F n
  have hcell : ∀ w : Equiv.Perm (Fin n),
      Nat.card (Module.CompleteFlag.bruhatCell F w) =
        Fintype.card F ^ (TauCeti.permCoxeterSystem n).length w := fun w ↦ by
    rw [natCard_bruhatCell, Nat.card_eq_fintype_card]
  have hmah := (mahonian_sum_pow_length_eq_qFactorial (Fintype.card F) n).1
  have hcard := finiteField_completeFlag_natCard_eq_qFactorial F n
  exact ⟨hdisj, hunion,
    fun w ↦ ⟨⟨bruhatCellEquivAffine F w⟩, hcell w⟩,
    hmah, hcard, hcard.trans hmah.symm⟩

/-- `Fintype.card` variant of `completeFlag_bruhatCell_qFactorial_mahonian`, also recording the
grouped Mahonian degree-by-degree sum over inversions in `Finset.range (n.choose 2 + 1)`. -/
theorem completeFlag_card_qFactorial_mahonian_grouped (F : Type*) [Field F] [Fintype F] (n : ℕ)
    [Fintype (Module.CompleteFlag F n (Fin n → F))] :
    Fintype.card (Module.CompleteFlag F n (Fin n → F)) =
        QAnalogue.qFactorial (Fintype.card F) n ∧
      (∑ k ∈ Finset.range (n.choose 2 + 1),
        (Finset.univ.filter fun w : Equiv.Perm (Fin n) ↦
          (TauCeti.permCoxeterSystem n).length w = k).card *
          Fintype.card F ^ k) =
        Fintype.card (Module.CompleteFlag F n (Fin n → F)) := by
  have hcard := finiteField_completeFlag_card_qFactorial F n
  refine ⟨hcard, ?_⟩
  have hfilt : ∀ k : ℕ,
      (Finset.univ.filter fun w : Equiv.Perm (Fin n) ↦
        (TauCeti.permCoxeterSystem n).length w = k).card = PaperLib.Nat.mahonian n k := fun k ↦ by
    rw [PaperLib.Nat.mahonian_def]
    congr 1
    ext w
    simp [PaperLib.Equiv.Perm.invCount_eq_permCoxeterSystem_length]
  simp_rw [hfilt]
  simpa using (PaperLib.Nat.sum_mahonian_mul_pow_eq_qFactorial (R := ℕ) (Fintype.card F) n).trans
    hcard.symm

end CompleteFlagBruhatAndMahonian

/-! ### 3. Concrete $\mathbb{F}_2$ Witnesses -/

section SchubertBruhatWitnesses

/-- Concrete $\mathbb{Z}/2\mathbb{Z}$ witness for `Gr(2, 4)` cardinality `35` and the Schubert
cell box-diagram sum `∑_λ 2^{|λ|} = 35`. -/
private theorem grassmannianGr24_zmod_two_card_witness :
    Nat.card (Grassmannian (ZMod 2) 2 (Fin 4 → ZMod 2)) = 35 ∧
      qBinom (Fintype.card (ZMod 2)) 4 2 = 35 ∧
      (∑ lam : YoungDiagram.BoxDiagram 2 2, (Fintype.card (ZMod 2)) ^ lam.1.card) = 35 := by
  have hsch := schubertCell_partition_qBinomialCard_eq (Pi.basisFun (ZMod 2) (Fin (2 + 2)))
  have hq : qBinom (Fintype.card (ZMod 2)) 4 2 = 35 := by
    rw [ZMod.card]; exact qBinom_two_four_two
  have hcard : Nat.card (Grassmannian (ZMod 2) 2 (Fin 4 → ZMod 2)) = 35 := by
    rw [hsch.2.2.2.1, hq]
  have hsum : (∑ lam : YoungDiagram.BoxDiagram 2 2, (Fintype.card (ZMod 2)) ^ lam.1.card) = 35 := by
    rw [hsch.2.2.2.2.2, hq]
  exact ⟨hcard, hq, hsum⟩

/-- Concrete $\mathbb{F}_2 = \mathbb{Z}/2\mathbb{Z}$ complete-flag witness for $n = 3$ (`21`
flags) and $n = 4$ (`315` flags), verifying Mahonian Coxeter-length sums and $q$-factorials. -/
private theorem completeFlag_zmod_two_witness :
    Nat.card (Module.CompleteFlag (ZMod 2) 3 (Fin 3 → ZMod 2)) = 21 ∧
      (∑ w : Equiv.Perm (Fin 3), 2 ^ (TauCeti.permCoxeterSystem 3).length w) = 21 ∧
      Nat.card (Module.CompleteFlag (ZMod 2) 4 (Fin 4 → ZMod 2)) = 315 ∧
      QAnalogue.qFactorial (2 : ℕ) 4 = 315 := by
  have h3 := completeFlag_bruhatCell_qFactorial_mahonian (ZMod 2) 3
  have h4 := completeFlag_bruhatCell_qFactorial_mahonian (ZMod 2) 4
  have hq3 : QAnalogue.qFactorial (Fintype.card (ZMod 2)) 3 = 21 := by
    rw [ZMod.card, QAnalogue.qFactorial_eq_prod_Icc]
    decide
  have hq4 : QAnalogue.qFactorial (2 : ℕ) 4 = 315 := by
    rw [QAnalogue.qFactorial_eq_prod_Icc]
    decide
  have hsum3 : (∑ w : Equiv.Perm (Fin 3), 2 ^ (TauCeti.permCoxeterSystem 3).length w) = 21 := by
    have h3' := h3.2.2.2.1
    rw [ZMod.card] at h3' hq3
    exact h3'.trans hq3
  have hcard3 : Nat.card (Module.CompleteFlag (ZMod 2) 3 (Fin 3 → ZMod 2)) = 21 := by
    rw [h3.2.2.2.2.1, hq3]
  have hcard4 : Nat.card (Module.CompleteFlag (ZMod 2) 4 (Fin 4 → ZMod 2)) = 315 := by
    rw [h4.2.2.2.2.1, ZMod.card, hq4]
  exact ⟨hcard3, hsum3, hcard4, hq4⟩

end SchubertBruhatWitnesses

end PaperLib.LinearAlgebra.Flag
