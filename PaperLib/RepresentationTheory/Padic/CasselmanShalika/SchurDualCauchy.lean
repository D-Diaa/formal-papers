module

public import PaperLib.RepresentationTheory.Reductive.CartanDecomposition
public import PaperLib.RepresentationTheory.Reductive.Satake
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Combinatorics.Enumerative.Partition.Basic
public import Mathlib.Combinatorics.Young.YoungDiagram
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.Topology.Algebra.Group.Units
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import TauCeti.Combinatorics.Young.Interlacing
public import TauCeti.Combinatorics.Young.OfRowLens
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Alternant
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Complete.Basic
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Basic

import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Topology.Algebra.InfiniteSum.Group
import Mathlib.Topology.Algebra.InfiniteSum.Real
import TauCeti.Analysis.SpecificLimits.Normed
import TauCeti.Combinatorics.Young.BetaNumbers
import TauCeti.Combinatorics.Young.Partitions
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Bialternant
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Cauchy
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Complete
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.FullColumns
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.JacobiTrudi
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Pieri
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Symmetric

/-!
# Schur Polynomials, Laurent Schur Characters, Dual Pieri Uniqueness, and Analytic Cauchy Identity

This module develops the symmetric-function and Laurent-character foundations needed for the
Casselman–Shalika formula and the Schur–Cauchy identity on general linear groups:

1. Nonnegative dominant weights (`DominantNonnegWeight n`) and their bridges to
   `HeckeCosetModule.DominantCoweight n`, `YoungDiagram`, and bounded-length `Nat.Partition`.
2. The Weyl denominator `weylDenominator` and its Vandermonde product expansion.
3. Schur polynomials `nonnegSchurPoly`, Laurent Schur evaluations `laurentSchurEval` for all
   dominant coweights `λ ∈ ℤⁿ`, the bialternant identity, the Casselman–Shalika Weyl-sum formula,
   the Jacobi–Trudi determinantal identity, and the Weyl-invariant Laurent element
   `laurentSchurPoly` inside `HeckeCosetModule.wInvariantSubalgebra`.
4. The Pieri rule, the dual Pieri rule on all dominant coweights, and the dual Pieri uniqueness
   theorem `eq_laurentSchurEval_of_dualPieri`.
5. The formal power series Cauchy identity, complex absolute convergence and analytic Cauchy
   identity `hasSum_cauchy_nonnegSchur`, and continuity `continuous_laurentSchurEval`.
6. Explicit small-rank evaluations and a concrete numerical witness for the analytic Cauchy sum.

All proofs use standard Lean axioms only.
-/

public section

namespace PaperLib.CasselmanShalika

open scoped HeckeCosetModule

private theorem dominantCoweight_ext {n : ℕ} {a b : HeckeCosetModule.DominantCoweight n}
    (h : ∀ i : Fin n, Multiplicative.toAdd a.val i = Multiplicative.toAdd b.val i) : a = b := by
  cases a; cases b; congr 1
  exact Multiplicative.toAdd.injective (funext h)

private theorem schurPoly_cast_eq {σ R : Type*} [Fintype σ] [CommSemiring R] {a b : ℕ}
    (h : a = b) (μ : a.Partition) :
    TauCeti.schurPoly σ R (h ▸ μ) = TauCeti.schurPoly σ R μ := by subst h; rfl

private theorem ofPartition_cast_eq {a b : ℕ} (h : a = b) (μ : a.Partition) :
    YoungDiagram.ofPartition (h ▸ μ) = YoungDiagram.ofPartition μ := by subst h; rfl

/-! ### 1. Nonnegative Dominant Weights and Bridges -/

/-- A nonnegative dominant weight of rank `n`: a weakly decreasing tuple `λ : Fin n → ℕ`. -/
@[ext]
structure DominantNonnegWeight (n : ℕ) where
  /-- The weakly decreasing sequence of nonnegative integer parts. -/
  val : Fin n → ℕ
  /-- Dominance (weakly decreasing entries). -/
  antitone : Antitone val

namespace DominantNonnegWeight

/-- The zero dominant nonnegative weight. -/
def zero (n : ℕ) : DominantNonnegWeight n := ⟨fun _ => 0, fun _ _ _ => le_rfl⟩

instance (n : ℕ) : Zero (DominantNonnegWeight n) := ⟨zero n⟩

@[simp] theorem zero_val (n : ℕ) (i : Fin n) : (0 : DominantNonnegWeight n).val i = 0 := by rfl

/-- The sum of the entries of a nonnegative dominant weight. -/
def sum {n : ℕ} (lam : DominantNonnegWeight n) : ℕ := ∑ i : Fin n, lam.val i

theorem sum_def {n : ℕ} (lam : DominantNonnegWeight n) : lam.sum = ∑ i : Fin n, lam.val i := by rfl

@[simp] theorem sum_zero (n : ℕ) : (0 : DominantNonnegWeight n).sum = 0 := by simp [sum]

/-- Embed a nonnegative dominant weight as a dominant coweight in `ℤⁿ`. -/
def toDominantCoweight {n : ℕ} (lam : DominantNonnegWeight n) :
    HeckeCosetModule.DominantCoweight n :=
  ⟨Multiplicative.ofAdd (fun i => (lam.val i : ℤ)), fun _ _ h => Int.ofNat_le.mpr (lam.antitone h)⟩

@[simp] theorem toAdd_toDominantCoweight {n : ℕ} (lam : DominantNonnegWeight n) (i : Fin n) :
    Multiplicative.toAdd lam.toDominantCoweight.val i = (lam.val i : ℤ) := by rfl

@[simp] theorem toDominantCoweight_zero (n : ℕ) :
    (0 : DominantNonnegWeight n).toDominantCoweight = ⟨1, fun _ _ _ => le_rfl⟩ :=
  dominantCoweight_ext fun _ => rfl

theorem toDominantCoweight_injective (n : ℕ) :
    Function.Injective (toDominantCoweight (n := n)) := fun a b h => by
  ext i
  exact Int.ofNat_inj.mp (by rw [← toAdd_toDominantCoweight a i, ← toAdd_toDominantCoweight b i, h])

/-- The Young diagram whose row lengths are the parts of `lam`. -/
def toYoungDiagram {n : ℕ} (lam : DominantNonnegWeight n) : YoungDiagram :=
  YoungDiagram.ofRowLensFin lam.val lam.antitone

theorem toYoungDiagram_def {n : ℕ} (lam : DominantNonnegWeight n) :
    lam.toYoungDiagram = YoungDiagram.ofRowLensFin lam.val lam.antitone := by rfl

@[simp] theorem rowLen_toYoungDiagram {n : ℕ} (lam : DominantNonnegWeight n) (i : Fin n) :
    lam.toYoungDiagram.rowLen i = lam.val i :=
      YoungDiagram.rowLen_ofRowLensFin lam.val lam.antitone i

theorem rowLen_toYoungDiagram_of_le {n : ℕ} (lam : DominantNonnegWeight n) {i : ℕ} (hi : n ≤ i) :
    lam.toYoungDiagram.rowLen i = 0 :=
  YoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le lam.val lam.antitone hi

theorem colLen_toYoungDiagram_le {n : ℕ} (lam : DominantNonnegWeight n) :
    lam.toYoungDiagram.colLen 0 ≤ n := YoungDiagram.colLen_zero_ofRowLensFin_le lam.val lam.antitone

@[simp] theorem card_toYoungDiagram {n : ℕ} (lam : DominantNonnegWeight n) :
    lam.toYoungDiagram.card = lam.sum := YoungDiagram.card_ofRowLensFin lam.val lam.antitone

@[simp] theorem toYoungDiagram_zero (n : ℕ) :
    (0 : DominantNonnegWeight n).toYoungDiagram = ⊥ := by
  ext ⟨i, j⟩
  change (i, j) ∈ (0 : DominantNonnegWeight n).toYoungDiagram ↔ (i, j) ∈ (⊥ : YoungDiagram)
  rw [YoungDiagram.mem_iff_lt_rowLen]; simp only [YoungDiagram.notMem_bot, iff_false, not_lt]
  by_cases hi : i < n
  · rw [rowLen_toYoungDiagram (0 : DominantNonnegWeight n) ⟨i, hi⟩, zero_val]; exact Nat.zero_le _
  · rw [rowLen_toYoungDiagram_of_le _ (Nat.le_of_not_lt hi)]; exact Nat.zero_le _

theorem toYoungDiagram_injective (n : ℕ) : Function.Injective (toYoungDiagram (n := n)) :=
  fun a b h => by ext i; rw [← rowLen_toYoungDiagram a i, ← rowLen_toYoungDiagram b i, h]

/-- The integer partition associated with a nonnegative dominant weight. -/
def toPartition {n : ℕ} (lam : DominantNonnegWeight n) : lam.sum.Partition :=
  lam.toYoungDiagram.toPartition lam.card_toYoungDiagram

@[simp] theorem ofPartition_toPartition {n : ℕ} (lam : DominantNonnegWeight n) :
    YoungDiagram.ofPartition lam.toPartition = lam.toYoungDiagram := by
  rw [toPartition, YoungDiagram.ofPartition_toPartition]

theorem card_parts_toPartition_le {n : ℕ} (lam : DominantNonnegWeight n) :
    lam.toPartition.parts.card ≤ n := by
  rw [← YoungDiagram.colLen_zero_ofPartition, ofPartition_toPartition]
  exact lam.colLen_toYoungDiagram_le

private def ofPartitionWeight (n : ℕ) {d : ℕ} (μ : d.Partition) : DominantNonnegWeight n :=
  ⟨fun i => (YoungDiagram.ofPartition μ).rowLen i,
    fun _ _ h => (YoungDiagram.ofPartition μ).rowLen_anti _ _ h⟩

private theorem toYoungDiagram_ofPartitionWeight {n d : ℕ} {μ : d.Partition}
    (hμ : μ.parts.card ≤ n) :
    (ofPartitionWeight n μ).toYoungDiagram = YoungDiagram.ofPartition μ :=
  YoungDiagram.ofRowLensFin_rowLen _ (by rwa [YoungDiagram.colLen_zero_ofPartition])

private theorem sum_ofPartitionWeight {n d : ℕ} {μ : d.Partition} (hμ : μ.parts.card ≤ n) :
    (ofPartitionWeight n μ).sum = d := by
  rw [← card_toYoungDiagram, toYoungDiagram_ofPartitionWeight hμ, YoungDiagram.card_ofPartition]

private theorem sigma_partition_ext {n a b : ℕ} (hab : a = b)
    (p : {ν : a.Partition // ν.parts.card ≤ n}) (q : {ν : b.Partition // ν.parts.card ≤ n})
    (hpq : YoungDiagram.ofPartition p.1 = YoungDiagram.ofPartition q.1) :
    (⟨a, p⟩ : Σ d : ℕ, {ν : d.Partition // ν.parts.card ≤ n}) = ⟨b, q⟩ := by
  subst hab; congr 1; exact Subtype.ext (YoungDiagram.ofPartition_injective hpq)

/-- Equivalence between integer partitions with at most `n` parts and nonnegative dominant weights
of rank `n`. -/
def equivPartitionLe (n : ℕ) :
    (Σ d : ℕ, {μ : d.Partition // μ.parts.card ≤ n}) ≃ DominantNonnegWeight n where
  toFun x := ofPartitionWeight n x.2.1
  invFun lam := ⟨lam.sum, ⟨lam.toPartition, lam.card_parts_toPartition_le⟩⟩
  left_inv := fun ⟨_, ⟨μ, hμ⟩⟩ => sigma_partition_ext (sum_ofPartitionWeight hμ) _ _
    (by rw [ofPartition_toPartition, toYoungDiagram_ofPartitionWeight hμ])
  right_inv lam := by
    ext i; change (YoungDiagram.ofPartition lam.toPartition).rowLen i = lam.val i
    rw [ofPartition_toPartition, rowLen_toYoungDiagram]

@[simp] theorem equivPartitionLe_symm_fst {n : ℕ} (lam : DominantNonnegWeight n) :
    ((equivPartitionLe n).symm lam).1 = lam.sum := by rfl

/-- Fiber equivalence at fixed total degree `d`. -/
def equivPartitionLeOfSum (n d : ℕ) :
    {μ : d.Partition // μ.parts.card ≤ n} ≃ {lam : DominantNonnegWeight n // lam.sum = d} where
  toFun μ := ⟨ofPartitionWeight n μ.1, sum_ofPartitionWeight μ.2⟩
  invFun lam := ⟨lam.2 ▸ lam.1.toPartition, by
    rcases lam with ⟨l, hl⟩; subst hl; exact l.card_parts_toPartition_le⟩
  left_inv μ := Subtype.ext (YoungDiagram.ofPartition_injective
    (by rw [ofPartition_cast_eq, ofPartition_toPartition, toYoungDiagram_ofPartitionWeight μ.2]))
  right_inv := fun ⟨l, hl⟩ => by
    subst hl; apply Subtype.ext; ext i
    change (YoungDiagram.ofPartition l.toPartition).rowLen i = l.val i
    rw [ofPartition_toPartition, rowLen_toYoungDiagram]

/-- `Fintype` instance on nonnegative dominant weights of fixed rank and sum. -/
noncomputable instance instFintypeFiber (n d : ℕ) :
    Fintype {lam : DominantNonnegWeight n // lam.sum = d} :=
  Fintype.ofEquiv {μ : d.Partition // μ.parts.card ≤ n} (equivPartitionLeOfSum n d)

/-- Pad a nonnegative dominant weight of rank `m` with trailing zeros to rank `n ≥ m`. -/
def padZero {m n : ℕ} (_hmn : m ≤ n) (lam : DominantNonnegWeight m) :
    DominantNonnegWeight n where
  val i := if h : (i : ℕ) < m then lam.val ⟨i, h⟩ else 0
  antitone i j hij := by
    by_cases hj : (j : ℕ) < m
    · have hi : (i : ℕ) < m := lt_of_le_of_lt hij hj
      simp only [hi, hj, ↓reduceDIte]; exact lam.antitone hij
    · simp only [hj, ↓reduceDIte, Nat.zero_le]

theorem padZero_val_of_lt {m n : ℕ} (hmn : m ≤ n) (lam : DominantNonnegWeight m)
    (i : Fin n) (hi : (i : ℕ) < m) : (lam.padZero hmn).val i = lam.val ⟨i, hi⟩ := by
      simp [padZero, hi]

theorem padZero_val_of_ge {m n : ℕ} (hmn : m ≤ n) (lam : DominantNonnegWeight m)
    (i : Fin n) (hi : m ≤ (i : ℕ)) : (lam.padZero hmn).val i = 0 := by simp [padZero, not_lt.mpr hi]

@[simp] theorem toYoungDiagram_padZero {m n : ℕ} (hmn : m ≤ n) (lam : DominantNonnegWeight m) :
    (lam.padZero hmn).toYoungDiagram = lam.toYoungDiagram := by
  ext ⟨i, j⟩
  change (i, j) ∈ (lam.padZero hmn).toYoungDiagram ↔ (i, j) ∈ lam.toYoungDiagram
  rw [YoungDiagram.mem_iff_lt_rowLen, YoungDiagram.mem_iff_lt_rowLen]
  by_cases hi : i < m
  · have hin : i < n := lt_of_lt_of_le hi hmn
    rw [rowLen_toYoungDiagram (lam.padZero hmn) ⟨i, hin⟩, rowLen_toYoungDiagram lam ⟨i, hi⟩,
      padZero_val_of_lt hmn lam ⟨i, hin⟩ hi]
  · rw [rowLen_toYoungDiagram_of_le lam (Nat.le_of_not_lt hi)]
    by_cases hin : i < n
    · rw [rowLen_toYoungDiagram (lam.padZero hmn) ⟨i, hin⟩,
        padZero_val_of_ge hmn lam ⟨i, hin⟩ (Nat.le_of_not_lt hi)]
    · rw [rowLen_toYoungDiagram_of_le (lam.padZero hmn) (Nat.le_of_not_lt hin)]

@[simp] theorem sum_padZero {m n : ℕ} (hmn : m ≤ n) (lam : DominantNonnegWeight m) :
    (lam.padZero hmn).sum = lam.sum := by
  rw [← card_toYoungDiagram, toYoungDiagram_padZero, card_toYoungDiagram]

theorem padZero_injective {m n : ℕ} (hmn : m ≤ n) : Function.Injective (padZero hmn) :=
  fun a b h => toYoungDiagram_injective m
    (by rw [← toYoungDiagram_padZero hmn a, ← toYoungDiagram_padZero hmn b, h])

end DominantNonnegWeight

/-- Shift every entry of a dominant coweight by a constant integer `c`. -/
def shiftDominant {n : ℕ} (lam : HeckeCosetModule.DominantCoweight n) (c : ℤ) :
    HeckeCosetModule.DominantCoweight n :=
  ⟨Multiplicative.ofAdd (fun i => Multiplicative.toAdd lam.val i + c),
    fun _ _ h => Int.add_le_add_right (lam.antitone h) c⟩

@[simp] theorem toAdd_shiftDominant {n : ℕ} (lam : HeckeCosetModule.DominantCoweight n) (c : ℤ)
    (i : Fin n) :
    Multiplicative.toAdd (shiftDominant lam c).val i = Multiplicative.toAdd lam.val i + c := by rfl

@[simp] theorem shiftDominant_zero {n : ℕ} (lam : HeckeCosetModule.DominantCoweight n) :
    shiftDominant lam 0 = lam := dominantCoweight_ext fun i => by simp

theorem shiftDominant_add {n : ℕ} (lam : HeckeCosetModule.DominantCoweight n) (c₁ c₂ : ℤ) :
    shiftDominant (shiftDominant lam c₁) c₂ = shiftDominant lam (c₁ + c₂) :=
  dominantCoweight_ext fun i => by simp [add_assoc]

/-- The minimum entry of a dominant coweight (`0` for rank `0`, last entry for rank `k + 1`). -/
def minEntry : {n : ℕ} → HeckeCosetModule.DominantCoweight n → ℤ
  | 0, _ => 0
  | k + 1, lam => Multiplicative.toAdd lam.val (Fin.last k)

theorem minEntry_le {n : ℕ} (lam : HeckeCosetModule.DominantCoweight n) (i : Fin n) :
    minEntry lam ≤ Multiplicative.toAdd lam.val i := by
  cases n with | zero => exact Fin.elim0 i | succ k => exact lam.antitone (Fin.le_last i)

theorem minEntry_shiftDominant {n : ℕ} (hn : 0 < n)
    (lam : HeckeCosetModule.DominantCoweight n) (c : ℤ) :
    minEntry (shiftDominant lam c) = minEntry lam + c := by
  cases n with | zero => omega | succ k => rfl

theorem zero_le_minEntry_toDominantCoweight {n : ℕ} (lam : DominantNonnegWeight n) :
    0 ≤ minEntry lam.toDominantCoweight := by
  cases n with | zero => exact le_rfl | succ k => exact Int.natCast_nonneg _

/-- Subtract a lower bound `c ≤ minEntry lam` from a dominant coweight to obtain a nonnegative
dominant weight. -/
def nonnegShift {n : ℕ} (lam : HeckeCosetModule.DominantCoweight n) (c : ℤ)
    (_hc : c ≤ minEntry lam) : DominantNonnegWeight n :=
  ⟨fun i => (Multiplicative.toAdd lam.val i - c).toNat,
    fun _ _ hij => Int.toNat_le_toNat (Int.sub_le_sub_right (lam.antitone hij) c)⟩

theorem nonnegShift_val_cast {n : ℕ} (lam : HeckeCosetModule.DominantCoweight n) (c : ℤ)
    (hc : c ≤ minEntry lam) (i : Fin n) :
    ((nonnegShift lam c hc).val i : ℤ) = Multiplicative.toAdd lam.val i - c :=
  Int.toNat_of_nonneg (Int.sub_nonneg.mpr (le_trans hc (minEntry_le lam i)))

theorem toDominantCoweight_nonnegShift {n : ℕ} (lam : HeckeCosetModule.DominantCoweight n)
    (c : ℤ) (hc : c ≤ minEntry lam) :
    (nonnegShift lam c hc).toDominantCoweight = shiftDominant lam (-c) :=
  dominantCoweight_ext fun i => by
    simp only [DominantNonnegWeight.toAdd_toDominantCoweight, toAdd_shiftDominant]
    rw [nonnegShift_val_cast lam c hc i, sub_eq_add_neg]

theorem shiftDominant_toDominantCoweight_nonnegShift {n : ℕ}
    (lam : HeckeCosetModule.DominantCoweight n) (c : ℤ) (hc : c ≤ minEntry lam) :
    shiftDominant (nonnegShift lam c hc).toDominantCoweight c = lam := by
  rw [toDominantCoweight_nonnegShift, shiftDominant_add, neg_add_cancel, shiftDominant_zero]

/-! ### 2. Weyl Denominator and Vandermonde Product -/

/-- The staircase exponent tuple `ρ_n = (n - 1, n - 2, …, 0)`. -/
def staircase (n : ℕ) : Fin n → ℕ := fun j => n - 1 - (j : ℕ)

theorem staircase_apply (n : ℕ) (j : Fin n) : staircase n j = n - 1 - (j : ℕ) := by rfl

/-- The Weyl denominator `Δ_n = a_{ρ_n} ∈ R[X_0, …, X_{n-1}]`. -/
noncomputable def weylDenominator (n : ℕ) (R : Type*) [CommRing R] : MvPolynomial (Fin n) R :=
  TauCeti.alternant (Fin n) R (staircase n)

theorem weylDenominator_def (n : ℕ) (R : Type*) [CommRing R] :
    weylDenominator n R = TauCeti.alternant (Fin n) R (staircase n) := by rfl

/-- Product expansion of the Weyl denominator: `Δ_n = ∏_{i < j} (X_i - X_j)`. -/
theorem weylDenominator_eq_prod (n : ℕ) (R : Type*) [CommRing R] :
    weylDenominator n R =
      ∏ i : Fin n, ∏ j ∈ Finset.univ.filter (i < ·),
        ((MvPolynomial.X i : MvPolynomial (Fin n) R) - MvPolynomial.X j) := by
  have hcomp : staircase n = (fun j : Fin n => (j : ℕ)) ∘ (Fin.revPerm : Equiv.Perm (Fin n)) := by
    funext j; simp only [staircase, Function.comp_apply, Fin.revPerm_apply, Fin.val_rev]; omega
  rw [weylDenominator, hcomp, TauCeti.alternant_comp_perm, ← TauCeti.rename_alternant,
    TauCeti.alternant_fin_val_eq_vandermonde, map_prod]
  have hinner : ∀ i : Fin n, MvPolynomial.rename (Fin.revPerm : Equiv.Perm (Fin n))
      (∏ j ∈ Finset.Ioi i, ((MvPolynomial.X j : MvPolynomial (Fin n) R) - MvPolynomial.X i)) =
      ∏ j ∈ Finset.Ioi i,
        ((MvPolynomial.X (Fin.rev j) : MvPolynomial (Fin n) R) - MvPolynomial.X (Fin.rev i)) :=
    fun i => by rw [map_prod]; exact Finset.prod_congr rfl fun _ _ => by simp [Fin.revPerm]
  simp_rw [hinner]
  have h1 : (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, ((MvPolynomial.X (Fin.rev j) : MvPolynomial (Fin n) R)
      - MvPolynomial.X (Fin.rev i))) =
      ∏ p ∈ (Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.1 < p.2),
        ((MvPolynomial.X (Fin.rev p.2) : MvPolynomial (Fin n) R) -
          MvPolynomial.X (Fin.rev p.1)) := by
    rw [Finset.prod_filter, Fintype.prod_prod_type]
    exact Finset.prod_congr rfl fun i _ => by
      rw [← Finset.prod_filter]; exact Finset.prod_congr (by ext j; simp) fun _ _ => rfl
  have h2 : (∏ i : Fin n, ∏ j ∈ Finset.univ.filter (i < ·),
        ((MvPolynomial.X i : MvPolynomial (Fin n) R) - MvPolynomial.X j)) =
      ∏ p ∈ (Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.1 < p.2),
        ((MvPolynomial.X p.1 : MvPolynomial (Fin n) R) - MvPolynomial.X p.2) := by
    rw [Finset.prod_filter, Fintype.prod_prod_type]
    exact Finset.prod_congr rfl fun i _ => by rw [Finset.prod_filter]
  rw [h1, h2]
  exact Finset.prod_nbij (fun p : Fin n × Fin n => (Fin.rev p.2, Fin.rev p.1))
    (fun p hp => by simpa using Fin.rev_lt_rev.mpr (Finset.mem_filter.mp hp).2)
    (fun _ _ _ _ hpq => by
      simp only [Prod.mk.injEq] at hpq
      exact Prod.ext (Fin.rev_injective hpq.2) (Fin.rev_injective hpq.1))
    (fun q hq => ⟨(Fin.rev q.2, Fin.rev q.1),
      by simpa using Fin.rev_lt_rev.mpr (Finset.mem_filter.mp (Finset.mem_coe.mp hq)).2, by simp⟩)
    (fun _ _ => rfl)

/-- Evaluation of the Weyl denominator at a tuple `α : Fin n → R`. -/
def weylDenominatorEval {n : ℕ} {R : Type*} [CommRing R] (α : Fin n → R) : R :=
  ∏ i : Fin n, ∏ j ∈ Finset.univ.filter (i < ·), (α i - α j)

theorem weylDenominatorEval_def {n : ℕ} {R : Type*} [CommRing R] (α : Fin n → R) :
    weylDenominatorEval α = ∏ i : Fin n, ∏ j ∈ Finset.univ.filter (i < ·), (α i - α j) := by rfl

@[simp] theorem eval_weylDenominator {n : ℕ} {R : Type*} [CommRing R] (α : Fin n → R) :
    MvPolynomial.eval α (weylDenominator n R) = weylDenominatorEval α := by
  rw [weylDenominator_eq_prod, map_prod, weylDenominatorEval]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [map_prod]; exact Finset.prod_congr rfl fun _ _ => by simp

theorem weylDenominatorEval_comp_perm {n : ℕ} {R : Type*} [CommRing R]
    (α : Fin n → R) (w : Equiv.Perm (Fin n)) :
    weylDenominatorEval (α ∘ w) = (Equiv.Perm.sign w : ℤ) • weylDenominatorEval α := by
  rw [← eval_weylDenominator, ← eval_weylDenominator, ← MvPolynomial.eval_rename,
    weylDenominator_def, TauCeti.rename_alternant, Units.smul_def, map_zsmul]

/-- Over an integral domain, the Weyl denominator is nonzero at any injective tuple. -/
theorem weylDenominatorEval_ne_zero_of_injective {n : ℕ} {R : Type*} [CommRing R] [IsDomain R]
    {α : Fin n → R} (hα : Function.Injective α) : weylDenominatorEval α ≠ 0 := by
  rw [weylDenominatorEval, Finset.prod_ne_zero_iff]; intro i _
  rw [Finset.prod_ne_zero_iff]; intro j hj
  exact sub_ne_zero.mpr (fun h => ne_of_lt (Finset.mem_filter.mp hj).2 (hα h))

/-! ### 3. Schur Polynomials and Laurent Schur Characters -/

/-- The Schur polynomial `s_λ ∈ R[X_0, …, X_{n-1}]` for a nonnegative dominant weight `λ`. -/
noncomputable def nonnegSchurPoly (n : ℕ) (R : Type*) [CommSemiring R]
    (lam : DominantNonnegWeight n) : MvPolynomial (Fin n) R :=
  TauCeti.diagramSchurPoly n R lam.toYoungDiagram

theorem nonnegSchurPoly_def (n : ℕ) (R : Type*) [CommSemiring R] (lam : DominantNonnegWeight n) :
    nonnegSchurPoly n R lam = TauCeti.diagramSchurPoly n R lam.toYoungDiagram := by rfl

@[simp] theorem nonnegSchurPoly_zero (n : ℕ) (R : Type*) [CommSemiring R] :
    nonnegSchurPoly n R 0 = 1 := by
  rw [nonnegSchurPoly, DominantNonnegWeight.toYoungDiagram_zero, TauCeti.diagramSchurPoly_bot]

theorem nonnegSchurPoly_isSymmetric (n : ℕ) (R : Type*) [CommSemiring R]
    (lam : DominantNonnegWeight n) : (nonnegSchurPoly n R lam).IsSymmetric :=
  TauCeti.isSymmetric_diagramSchurPoly n R lam.toYoungDiagram

theorem nonnegSchurPoly_isHomogeneous (n : ℕ) (R : Type*) [CommSemiring R]
    (lam : DominantNonnegWeight n) : (nonnegSchurPoly n R lam).IsHomogeneous lam.sum := by
  rw [nonnegSchurPoly, ← lam.card_toYoungDiagram]
  exact TauCeti.isHomogeneous_diagramSchurPoly

private theorem diagramSchurPoly_toYoungDiagram_eq_schurPoly {m : ℕ} (n : ℕ) (R : Type*)
    [CommSemiring R] (lam : DominantNonnegWeight m) :
    TauCeti.diagramSchurPoly n R lam.toYoungDiagram =
      TauCeti.schurPoly (Fin n) R lam.toPartition := by
  rw [← TauCeti.schurPoly_fin_shapePartition,
    show TauCeti.shapePartition lam.toYoungDiagram =
      lam.card_toYoungDiagram.symm ▸ lam.toPartition from YoungDiagram.ofPartition_injective
      (by rw [TauCeti.ofPartition_shapePartition, ofPartition_cast_eq,
        DominantNonnegWeight.ofPartition_toPartition]), schurPoly_cast_eq]

theorem nonnegSchurPoly_eq_schurPoly (n : ℕ) (R : Type*) [CommSemiring R]
    (lam : DominantNonnegWeight n) :
    nonnegSchurPoly n R lam = TauCeti.schurPoly (Fin n) R lam.toPartition :=
  diagramSchurPoly_toYoungDiagram_eq_schurPoly n R lam

/-- Evaluation of the Schur polynomial `s_λ` at `α : Fin n → R`. -/
noncomputable def nonnegSchurEval {n : ℕ} {R : Type*} [CommSemiring R]
    (α : Fin n → R) (lam : DominantNonnegWeight n) : R :=
  MvPolynomial.eval α (nonnegSchurPoly n R lam)

theorem nonnegSchurEval_def {n : ℕ} {R : Type*} [CommSemiring R]
    (α : Fin n → R) (lam : DominantNonnegWeight n) :
    nonnegSchurEval α lam = MvPolynomial.eval α (nonnegSchurPoly n R lam) := by rfl

@[simp] theorem nonnegSchurEval_zero {n : ℕ} {R : Type*} [CommSemiring R] (α : Fin n → R) :
    nonnegSchurEval α 0 = 1 := by rw [nonnegSchurEval, nonnegSchurPoly_zero, map_one]

/-- Jacobi–Trudi determinantal identity for `nonnegSchurPoly`. -/
theorem nonnegSchurPoly_eq_det_hsymmInt (n : ℕ) (R : Type*) [CommRing R]
    (lam : DominantNonnegWeight n) :
    nonnegSchurPoly n R lam =
      (Matrix.of fun i j : Fin n =>
        TauCeti.hsymmInt (Fin n) R ((lam.val i : ℤ) - (i : ℕ) + (j : ℕ))).det := by
  rw [nonnegSchurPoly, TauCeti.diagramSchurPoly_eq_det_hsymmInt n lam.toYoungDiagram
    lam.colLen_toYoungDiagram_le]
  congr 1; ext i j; simp [DominantNonnegWeight.rowLen_toYoungDiagram]

/-- Evaluating a zero-padded Schur polynomial agrees with `TauCeti.schurPoly`. -/
theorem nonnegSchurPoly_padZero_eq_schurPoly {m n : ℕ} (hmn : m ≤ n) (R : Type*) [CommSemiring R]
    (lam : DominantNonnegWeight m) :
    nonnegSchurPoly n R (lam.padZero hmn) = TauCeti.schurPoly (Fin n) R lam.toPartition := by
  rw [nonnegSchurPoly, DominantNonnegWeight.toYoungDiagram_padZero]
  exact diagramSchurPoly_toYoungDiagram_eq_schurPoly n R lam

/-- Evaluating a zero-padded Schur polynomial at `α : Fin n → R` equals evaluating
`TauCeti.schurPoly (Fin n) R lam.toPartition` at `α`. -/
theorem nonnegSchurPoly_padZero_eval {m n : ℕ} (hmn : m ≤ n) {R : Type*} [CommSemiring R]
    (α : Fin n → R) (lam : DominantNonnegWeight m) :
    MvPolynomial.eval α (nonnegSchurPoly n R (lam.padZero hmn)) =
      MvPolynomial.eval α (TauCeti.schurPoly (Fin n) R lam.toPartition) := by
  rw [nonnegSchurPoly_padZero_eq_schurPoly]

theorem nonnegSchurEval_padZero {m n : ℕ} (hmn : m ≤ n) {R : Type*} [CommSemiring R]
    (α : Fin n → R) (lam : DominantNonnegWeight m) :
    nonnegSchurEval α (lam.padZero hmn) =
      MvPolynomial.eval α (TauCeti.schurPoly (Fin n) R lam.toPartition) :=
  nonnegSchurPoly_padZero_eval hmn α lam

/-- Laurent Schur evaluation `s_λ(α)` for an arbitrary dominant coweight `λ ∈ ℤⁿ` at a tuple
of units `α : Fin n → Rˣ`. -/
noncomputable def laurentSchurEval {n : ℕ} {R : Type*} [CommRing R]
    (α : Fin n → Rˣ) (lam : HeckeCosetModule.DominantCoweight n) : R :=
  (∏ i : Fin n, ((α i ^ (minEntry lam) : Rˣ) : R)) *
    nonnegSchurEval (fun i => (α i : R)) (nonnegShift lam (minEntry lam) le_rfl)

/-- Shift-independence of `laurentSchurEval`: any integer lower bound `c ≤ minEntry lam` computes
the same value `(∏ i, α_i^c) * s_{λ - c}(α)`. -/
theorem laurentSchurEval_eq_of_le {n : ℕ} {R : Type*} [CommRing R]
    (α : Fin n → Rˣ) (lam : HeckeCosetModule.DominantCoweight n) (c : ℤ)
    (hc : c ≤ minEntry lam) :
    laurentSchurEval α lam =
      (∏ i : Fin n, ((α i ^ c : Rˣ) : R)) *
        nonnegSchurEval (fun i => (α i : R)) (nonnegShift lam c hc) := by
  let m : ℤ := minEntry lam
  let k : ℕ := (m - c).toNat
  have hk : (k : ℤ) = m - c := Int.toNat_of_nonneg (Int.sub_nonneg.mpr hc)
  have hrow : ∀ j < n, (nonnegShift lam c hc).toYoungDiagram.rowLen j =
      (nonnegShift lam m le_rfl).toYoungDiagram.rowLen j + k := fun j hj => by
    rw [DominantNonnegWeight.rowLen_toYoungDiagram (nonnegShift lam c hc) ⟨j, hj⟩,
      DominantNonnegWeight.rowLen_toYoungDiagram (nonnegShift lam m le_rfl) ⟨j, hj⟩]
    apply Int.ofNat.inj
    change ((nonnegShift lam c hc).val ⟨j, hj⟩ : ℤ) =
      (((nonnegShift lam m le_rfl).val ⟨j, hj⟩ + k : ℕ) : ℤ)
    rw [Nat.cast_add, nonnegShift_val_cast, nonnegShift_val_cast, hk]; ring
  have hpoly := TauCeti.diagramSchurPoly_eq_prod_X_pow_mul_of_rowLen_eq_add R
    (nonnegShift lam m le_rfl).colLen_toYoungDiagram_le
    (nonnegShift lam c hc).colLen_toYoungDiagram_le hrow
  have heval : nonnegSchurEval (fun i => (α i : R)) (nonnegShift lam c hc) =
      (∏ i : Fin n, (α i : R)) ^ k *
        nonnegSchurEval (fun i => (α i : R)) (nonnegShift lam m le_rfl) := by
    rw [nonnegSchurEval, nonnegSchurPoly, hpoly, map_mul, map_pow, map_prod]
    simp [nonnegSchurEval, nonnegSchurPoly]
  rw [heval, ← mul_assoc, laurentSchurEval]; congr 1
  rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => by
    rw [show (α i : R) ^ k = ((α i ^ (k : ℤ) : Rˣ) : R) by
      rw [zpow_natCast, Units.val_pow_eq_pow_val], ← Units.val_mul, ← zpow_add, hk, add_sub_cancel]

@[simp] theorem laurentSchurEval_one {n : ℕ} {R : Type*} [CommRing R] (α : Fin n → Rˣ) :
    laurentSchurEval α ⟨1, fun _ _ _ => le_rfl⟩ = 1 := by
  have hc : (0 : ℤ) ≤ minEntry (n := n) ⟨1, fun _ _ _ => le_rfl⟩ := by cases n <;> simp [minEntry]
  rw [laurentSchurEval_eq_of_le α _ 0 hc,
    show nonnegShift (n := n) ⟨1, fun _ _ _ => le_rfl⟩ 0 hc = 0 by ext i; simp [nonnegShift],
    nonnegSchurEval_zero]; simp

/-- `laurentSchurEval` agrees with `nonnegSchurEval` on nonnegative dominant weights. -/
theorem laurentSchurEval_toDominantCoweight {n : ℕ} {R : Type*} [CommRing R]
    (α : Fin n → Rˣ) (lam : DominantNonnegWeight n) :
    laurentSchurEval α lam.toDominantCoweight = nonnegSchurEval (fun i => (α i : R)) lam := by
  have hc := zero_le_minEntry_toDominantCoweight lam
  rw [laurentSchurEval_eq_of_le α lam.toDominantCoweight 0 hc,
    show nonnegShift lam.toDominantCoweight 0 hc = lam by ext i; simp [nonnegShift]]; simp

/-- Shifting a dominant coweight by `(c, …, c)` multiplies `laurentSchurEval` by `∏ i, α_i^c`. -/
theorem laurentSchurEval_shift {n : ℕ} {R : Type*} [CommRing R]
    (α : Fin n → Rˣ) (lam : HeckeCosetModule.DominantCoweight n) (c : ℤ) :
    laurentSchurEval α (shiftDominant lam c) =
      (∏ i : Fin n, ((α i ^ c : Rˣ) : R)) * laurentSchurEval α lam := by
  cases n with
  | zero =>
    rw [dominantCoweight_ext (a := shiftDominant lam c) (b := ⟨1, fun _ _ _ => le_rfl⟩)
      (fun i => Fin.elim0 i), dominantCoweight_ext (a := lam) (b := ⟨1, fun _ _ _ => le_rfl⟩)
      (fun i => Fin.elim0 i), laurentSchurEval_one]; simp
  | succ k =>
    have hmin : minEntry (shiftDominant lam c) = minEntry lam + c :=
      minEntry_shiftDominant (Nat.succ_pos k) lam c
    have hshift : nonnegShift (shiftDominant lam c) (minEntry (shiftDominant lam c)) le_rfl =
        nonnegShift lam (minEntry lam) le_rfl := by
      ext i; simp only [nonnegShift, toAdd_shiftDominant, hmin]; ring_nf
    rw [laurentSchurEval, laurentSchurEval, hshift, hmin, ← mul_assoc]; congr 1
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => by rw [← Units.val_mul, ← zpow_add, add_comm]

/-- `laurentSchurEval` is invariant under permuting the parameters `α`. -/
theorem laurentSchurEval_perm {n : ℕ} {R : Type*} [CommRing R]
    (α : Fin n → Rˣ) (w : Equiv.Perm (Fin n)) (lam : HeckeCosetModule.DominantCoweight n) :
    laurentSchurEval (α ∘ w) lam = laurentSchurEval α lam := by
  rw [laurentSchurEval, laurentSchurEval]
  refine congrArg₂ (· * ·) (Fintype.prod_equiv w _ _ fun _ => rfl) ?_
  rw [nonnegSchurEval, nonnegSchurEval]
  conv_rhs => rw [← nonnegSchurPoly_isSymmetric n R _ w]
  rw [MvPolynomial.eval_rename]; rfl

private theorem eval_mul_of_isHomogeneous {n d : ℕ} {R : Type*} [CommSemiring R]
    {p : MvPolynomial (Fin n) R} (hp : p.IsHomogeneous d) (t : R) (x : Fin n → R) :
    MvPolynomial.eval (fun i => t * x i) p = t ^ d * MvPolynomial.eval x p := by
  rw [MvPolynomial.eval_eq', MvPolynomial.eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hdeg : ∑ i : Fin n, m i = d := by
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using hp (MvPolynomial.mem_support_iff.mp hm)
  simp_rw [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hdeg]; ring

/-- Homogeneity of `laurentSchurEval`: scaling `α` by a unit `t` multiplies `s_λ(α)` by
`t^{∑_i λ_i}`. -/
theorem laurentSchurEval_smul {n : ℕ} {R : Type*} [CommRing R]
    (t : Rˣ) (α : Fin n → Rˣ) (lam : HeckeCosetModule.DominantCoweight n) :
    laurentSchurEval (fun i => t * α i) lam =
      ((t ^ (∑ i : Fin n, Multiplicative.toAdd lam.val i) : Rˣ) : R) *
        laurentSchurEval α lam := by
  rw [laurentSchurEval, laurentSchurEval]
  let c := minEntry lam; let μ := nonnegShift lam c le_rfl
  have heval_scale : nonnegSchurEval (fun i => ((t * α i : Rˣ) : R)) μ =
      (t : R) ^ μ.sum * nonnegSchurEval (fun i => (α i : R)) μ := by
    simpa [nonnegSchurEval, Units.val_mul] using
      eval_mul_of_isHomogeneous (nonnegSchurPoly_isHomogeneous n R μ) (t : R) (fun i => (α i : R))
  have hprod : (∏ i : Fin n, (((t * α i) ^ c : Rˣ) : R)) =
      ((t ^ ((n : ℤ) * c) : Rˣ) : R) * (∏ i : Fin n, ((α i ^ c : Rˣ) : R)) := by
    simp_rw [mul_zpow, Units.val_mul, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin]
    congr 1; rw [← Units.val_pow_eq_pow_val, ← zpow_natCast, ← zpow_mul, mul_comm]
  have hdeg : (n : ℤ) * c + (μ.sum : ℤ) = ∑ i : Fin n, Multiplicative.toAdd lam.val i := by
    rw [DominantNonnegWeight.sum_def, Nat.cast_sum,
      Finset.sum_congr rfl fun i _ => nonnegShift_val_cast lam c le_rfl i,
      Finset.sum_sub_distrib]; simp
  have htpow : ((t ^ ((n : ℤ) * c) : Rˣ) : R) * (t : R) ^ μ.sum =
      ((t ^ (∑ i : Fin n, Multiplicative.toAdd lam.val i) : Rˣ) : R) := by
    rw [← Units.val_pow_eq_pow_val, ← zpow_natCast, ← Units.val_mul, ← zpow_add, hdeg]
  rw [heval_scale, hprod, ← htpow]; ring

/-- Bialternant identity for all dominant coweights `λ ∈ ℤⁿ`:
`s_λ(α) * ∏_{i < j} (α_i - α_j) = det(α_i^{λ_j + n - 1 - j})`. -/
theorem laurentSchurEval_mul_weylDenominator {n : ℕ} {R : Type*} [CommRing R]
    (α : Fin n → Rˣ) (lam : HeckeCosetModule.DominantCoweight n) :
    laurentSchurEval α lam * weylDenominatorEval (fun i => (α i : R)) =
      (Matrix.of fun i j : Fin n =>
        ((α i ^ (Multiplicative.toAdd lam.val j +
          ((n - 1 - (j : ℕ) : ℕ) : ℤ)) : Rˣ) : R)).det := by
  let c := minEntry lam; let μ := nonnegShift lam c le_rfl
  have hbi_eval : nonnegSchurEval (fun i => (α i : R)) μ *
      weylDenominatorEval (fun i => (α i : R)) =
      (Matrix.of fun i j : Fin n => (α i : R) ^ (μ.toYoungDiagram.betaNumber n j)).det := by
    rw [nonnegSchurEval, nonnegSchurPoly, ← eval_weylDenominator, weylDenominator_def, ← map_mul]
    change MvPolynomial.eval (fun i => (α i : R))
      (TauCeti.diagramSchurPoly n R μ.toYoungDiagram *
        TauCeti.alternant (Fin n) R (fun j : Fin n => n - 1 - (j : ℕ))) = _
    rw [TauCeti.diagramSchurPoly_mul_alternant n μ.toYoungDiagram μ.colLen_toYoungDiagram_le,
      TauCeti.alternant_def, RingHom.map_det]
    congr 1; ext i j; simp
  rw [laurentSchurEval, mul_assoc, hbi_eval,
    ← Matrix.det_diagonal (d := fun i : Fin n => ((α i ^ c : Rˣ) : R)), ← Matrix.det_mul]
  congr 1; ext i j
  rw [Matrix.diagonal_mul]
  simp only [Matrix.of_apply, YoungDiagram.betaNumber_def,
    DominantNonnegWeight.rowLen_toYoungDiagram]
  rw [show (α i : R) ^ (μ.val j + (n - 1 - (j : ℕ))) =
      ((α i ^ (((μ.val j + (n - 1 - (j : ℕ)) : ℕ) : ℤ)) : Rˣ) : R) by
      rw [zpow_natCast, Units.val_pow_eq_pow_val], ← Units.val_mul, ← zpow_add]
  congr 2; rw [Nat.cast_add, nonnegShift_val_cast lam c le_rfl j]; ring

/-- Field division form of the bialternant identity for injective `α : Fin n → Kˣ`. -/
theorem laurentSchurEval_eq_div_weylDenominator {n : ℕ} {K : Type*} [Field K]
    {α : Fin n → Kˣ} (hα : Function.Injective α)
    (lam : HeckeCosetModule.DominantCoweight n) :
    laurentSchurEval α lam =
      (Matrix.of fun i j : Fin n =>
        ((α i ^ (Multiplicative.toAdd lam.val j +
          ((n - 1 - (j : ℕ) : ℕ) : ℤ)) : Kˣ) : K)).det /
        weylDenominatorEval (fun i => (α i : K)) := by
  rw [eq_div_iff (weylDenominatorEval_ne_zero_of_injective fun _ _ h => hα (Units.ext h))]
  exact laurentSchurEval_mul_weylDenominator α lam

private theorem weylDenominatorEval_eq_prod_staircase_mul {n : ℕ} {K : Type*} [Field K]
    (β : Fin n → Kˣ) :
    weylDenominatorEval (fun i => (β i : K)) =
      (∏ i : Fin n, (β i : K) ^ (n - 1 - (i : ℕ))) *
        ∏ i : Fin n, ∏ j ∈ Finset.univ.filter (i < ·), (1 - (β j : K) / (β i : K)) := by
  rw [weylDenominatorEval, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← show (Finset.univ.filter (i < ·)).card = n - 1 - (i : ℕ) by
    rw [show Finset.univ.filter (i < ·) = Finset.Ioi i by ext j; simp, Fin.card_Ioi],
    ← Finset.prod_const, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun _ _ => by have := (β i).ne_zero; field_simp

/-- The Casselman–Shalika Weyl-sum formula for `laurentSchurEval` over a field `K` at an injective
tuple `α : Fin n → Kˣ`. -/
theorem laurentSchurEval_eq_weylSum {n : ℕ} {K : Type*} [Field K]
    {α : Fin n → Kˣ} (hα : Function.Injective α)
    (lam : HeckeCosetModule.DominantCoweight n) :
    laurentSchurEval α lam =
      ∑ w : Equiv.Perm (Fin n),
        (∏ i : Fin n, ∏ j ∈ Finset.univ.filter (i < ·),
          (1 - (α (w j) : K) / (α (w i) : K))⁻¹) *
        ∏ i : Fin n, ((α (w i) ^ (Multiplicative.toAdd lam.val i) : Kˣ) : K) := by
  rw [laurentSchurEval_eq_div_weylDenominator hα lam, Matrix.det_apply, Finset.sum_div]
  refine Finset.sum_congr rfl fun w _ => ?_
  have hwd : weylDenominatorEval (fun i => (α (w i) : K)) =
      ((Equiv.Perm.sign w : ℤ) : K) * weylDenominatorEval (fun i => (α i : K)) := by
    simpa [Function.comp_def, zsmul_eq_mul] using
      weylDenominatorEval_comp_perm (fun i => (α i : K)) w
  have hnum : (∏ j : Fin n, ((α (w j) ^ (Multiplicative.toAdd lam.val j +
      ((n - 1 - (j : ℕ) : ℕ) : ℤ)) : Kˣ) : K)) =
      (∏ j : Fin n, (α (w j) : K) ^ (n - 1 - (j : ℕ))) *
        (∏ j : Fin n, ((α (w j) ^ (Multiplicative.toAdd lam.val j) : Kˣ) : K)) := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun _ _ => by
      rw [zpow_add, Units.val_mul, zpow_natCast, Units.val_pow_eq_pow_val, mul_comm]
  have hst_ne : (∏ i : Fin n, (α (w i) : K) ^ (n - 1 - (i : ℕ))) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (α (w i)).ne_zero
  have hwd_inv : ((Equiv.Perm.sign w : ℤ) : K) / weylDenominatorEval (fun i => (α i : K)) =
      (weylDenominatorEval (fun i => (α (w i) : K)))⁻¹ := by
    rw [hwd, mul_inv, div_eq_mul_inv]; congr 1
    rcases Int.units_eq_one_or (Equiv.Perm.sign w) with h | h <;> simp [h]
  simp only [Matrix.of_apply, Units.smul_def, zsmul_eq_mul]
  rw [hnum, show ((Equiv.Perm.sign w : ℤ) : K) *
      ((∏ j : Fin n, (α (w j) : K) ^ (n - 1 - (j : ℕ))) *
        ∏ j : Fin n, ((α (w j) ^ (Multiplicative.toAdd lam.val j) : Kˣ) : K)) /
      weylDenominatorEval (fun i => (α i : K)) =
      (((Equiv.Perm.sign w : ℤ) : K) / weylDenominatorEval (fun i => (α i : K))) *
        ((∏ j : Fin n, (α (w j) : K) ^ (n - 1 - (j : ℕ))) *
          ∏ j : Fin n, ((α (w j) ^ (Multiplicative.toAdd lam.val j) : Kˣ) : K)) by ring,
    hwd_inv, weylDenominatorEval_eq_prod_staircase_mul (fun i => α (w i)), mul_inv]
  have hcancel : (∏ i : Fin n, (α (w i) : K) ^ (n - 1 - (i : ℕ)))⁻¹ *
      (∏ i : Fin n, ∏ j ∈ Finset.univ.filter (i < ·), (1 - (α (w j) : K) / (α (w i) : K)))⁻¹ *
      ((∏ j : Fin n, (α (w j) : K) ^ (n - 1 - (j : ℕ))) *
        ∏ j : Fin n, ((α (w j) ^ (Multiplicative.toAdd lam.val j) : Kˣ) : K)) =
      (∏ i : Fin n, ∏ j ∈ Finset.univ.filter (i < ·), (1 - (α (w j) : K) / (α (w i) : K)))⁻¹ *
        ∏ j : Fin n, ((α (w j) ^ (Multiplicative.toAdd lam.val j) : Kˣ) : K) := by
    field_simp [hst_ne]
  rw [hcancel]; congr 1; rw [← Finset.prod_inv_distrib]
  exact Finset.prod_congr rfl fun _ _ => by rw [Finset.prod_inv_distrib]

/-- Unramified Satake coweight character `μ ↦ ∏_i α_i^{μ_i}` for `α : Fin n → Rˣ`. -/
def satakeCoweightChar {n : ℕ} {R : Type*} [CommMonoid R] (α : Fin n → Rˣ) :
    Multiplicative (Fin n → ℤ) →* Rˣ where
  toFun μ := ∏ i : Fin n, α i ^ (Multiplicative.toAdd μ i)
  map_one' := by simp
  map_mul' _ _ := by simp only [toAdd_mul, Pi.add_apply, zpow_add, Finset.prod_mul_distrib]

@[simp] theorem satakeCoweightChar_apply {n : ℕ} {R : Type*} [CommMonoid R]
    (α : Fin n → Rˣ) (μ : Multiplicative (Fin n → ℤ)) :
    satakeCoweightChar α μ = ∏ i : Fin n, α i ^ (Multiplicative.toAdd μ i) := by rfl

private noncomputable def mvPolyToCoweightAlg (n : ℕ) (R : Type*) [CommRing R] :
    MvPolynomial (Fin n) R →ₐ[R] MonoidAlgebra R (Multiplicative (Fin n → ℤ)) :=
  MvPolynomial.aeval fun i : Fin n =>
    MonoidAlgebra.single (Multiplicative.ofAdd (Pi.single i (1 : ℤ))) (1 : R)

private theorem domCongr_mvPolyToCoweightAlg {n : ℕ} {R : Type*} [CommRing R]
    (w : Equiv.Perm (Fin n)) (p : MvPolynomial (Fin n) R) :
    MonoidAlgebra.domCongr R R (MulDistribMulAction.toMulEquiv (Multiplicative (Fin n → ℤ)) w)
        (mvPolyToCoweightAlg n R p) =
      mvPolyToCoweightAlg n R (MvPolynomial.rename w p) := by
  suffices hfg : (MonoidAlgebra.domCongr R R
      (MulDistribMulAction.toMulEquiv (Multiplicative (Fin n → ℤ)) w)).toAlgHom.comp
      (mvPolyToCoweightAlg n R) = (mvPolyToCoweightAlg n R).comp (MvPolynomial.rename w) from
    DFunLike.congr_fun hfg p
  apply MvPolynomial.algHom_ext; intro i
  simp only [AlgHom.comp_apply, mvPolyToCoweightAlg, MvPolynomial.aeval_X, MvPolynomial.rename_X]
  change MonoidAlgebra.domCongr R R
    (MulDistribMulAction.toMulEquiv (Multiplicative (Fin n → ℤ)) w)
    (MonoidAlgebra.single (Multiplicative.ofAdd (Pi.single i (1 : ℤ))) (1 : R)) = _
  rw [MonoidAlgebra.domCongr_single]; congr 1
  apply Multiplicative.toAdd.injective; funext j
  rw [MulDistribMulAction.toMulEquiv_apply, HeckeCosetModule.perm_smul_multiplicative_apply]
  simp only [toAdd_ofAdd]
  by_cases h : j = w i
  · subst h; simp
  · have h' : w.symm j ≠ i := fun heq => h (by rw [← heq, Equiv.apply_symm_apply])
    simp [h, h']

/-- The Laurent Schur polynomial `s_λ` as an element of the Weyl-invariant subalgebra
`R[ℤⁿ]^{S_n}`. -/
noncomputable def laurentSchurPoly (n : ℕ) (R : Type*) [CommRing R]
    (lam : HeckeCosetModule.DominantCoweight n) :
    HeckeCosetModule.wInvariantSubalgebra (Equiv.Perm (Fin n)) R
      (Multiplicative (Fin n → ℤ)) := by
  let c := minEntry lam; let μ := nonnegShift lam c le_rfl
  refine ⟨MonoidAlgebra.single (Multiplicative.ofAdd (fun _ : Fin n => c)) (1 : R) *
      mvPolyToCoweightAlg n R (nonnegSchurPoly n R μ), ?_⟩
  rw [HeckeCosetModule.mem_wInvariantSubalgebra_domCongr]; intro w
  rw [map_mul, MonoidAlgebra.domCongr_single, domCongr_mvPolyToCoweightAlg,
    nonnegSchurPoly_isSymmetric n R μ w,
    show (MulDistribMulAction.toMulEquiv (Multiplicative (Fin n → ℤ)) w)
      (Multiplicative.ofAdd fun _ : Fin n => c) = Multiplicative.ofAdd fun _ : Fin n => c by
      apply Multiplicative.toAdd.injective; funext j
      rw [MulDistribMulAction.toMulEquiv_apply,
        HeckeCosetModule.perm_smul_multiplicative_apply]; simp]

/-- Evaluating `laurentSchurPoly n R lam` through the Weyl-orbit algebra homomorphism
`wOrbitAlgHom R (satakeCoweightChar α)` yields `laurentSchurEval α lam`. -/
theorem wOrbitAlgHom_laurentSchurPoly {n : ℕ} {R : Type*} [CommRing R]
    (α : Fin n → Rˣ) (lam : HeckeCosetModule.DominantCoweight n) :
    HeckeCosetModule.wOrbitAlgHom R (W := Equiv.Perm (Fin n)) (satakeCoweightChar α)
      (laurentSchurPoly n R lam) = laurentSchurEval α lam := by
  rw [HeckeCosetModule.wOrbitAlgHom_apply, laurentSchurPoly, laurentSchurEval]
  simp only [map_mul]; congr 1
  · simp [MonoidAlgebra.lift_single]
  · let L := MonoidAlgebra.lift R R (Multiplicative (Fin n → ℤ))
      ((Units.coeHom R).comp (satakeCoweightChar α))
    have hcomp : L.comp (mvPolyToCoweightAlg n R) = MvPolynomial.aeval (fun i => (α i : R)) := by
      apply MvPolynomial.algHom_ext; intro i
      simp only [L, AlgHom.comp_apply, mvPolyToCoweightAlg, MvPolynomial.aeval_X,
        MonoidAlgebra.lift_single, MonoidHom.comp_apply, Units.coeHom_apply,
        satakeCoweightChar_apply, toAdd_ofAdd, one_smul]
      rw [Finset.prod_eq_single i (fun _ _ hji => by simp [Pi.single_eq_of_ne hji])
        (fun hi => absurd (Finset.mem_univ i) hi)]; simp
    change (L.comp (mvPolyToCoweightAlg n R)) _ = _
    rw [hcomp, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq_eval_map]; simp [nonnegSchurEval]

/-! ### 4. Pieri Rule, Dual Pieri Rule, and Dual Pieri Uniqueness -/

/-- The Pieri rule for `nonnegSchurPoly`. -/
theorem hsymm_mul_nonnegSchurPoly (n : ℕ) (R : Type*) [CommSemiring R]
    (lam : DominantNonnegWeight n) (r : ℕ)
    [DecidablePred fun μ : (lam.toYoungDiagram.card + r).Partition =>
      (YoungDiagram.ofPartition μ).InterlacedBy lam.toYoungDiagram] :
    MvPolynomial.hsymm (Fin n) R r * nonnegSchurPoly n R lam =
      ∑ μ : (lam.toYoungDiagram.card + r).Partition with
          (YoungDiagram.ofPartition μ).InterlacedBy lam.toYoungDiagram,
        TauCeti.diagramSchurPoly n R (YoungDiagram.ofPartition μ) := by
  classical
  rw [nonnegSchurPoly]
  convert TauCeti.hsymm_mul_diagramSchurPoly (R := R) (N := n) lam.toYoungDiagram r

/-- Add the indicator vector of a subset `S ⊆ Fin n` to a coweight `lam`. -/
def addIndicatorCoweight {n : ℕ} (lam : Multiplicative (Fin n → ℤ)) (S : Finset (Fin n)) :
    Multiplicative (Fin n → ℤ) :=
  Multiplicative.ofAdd fun i => Multiplicative.toAdd lam i + if i ∈ S then 1 else 0

@[simp] theorem toAdd_addIndicatorCoweight {n : ℕ} (lam : Multiplicative (Fin n → ℤ))
    (S : Finset (Fin n)) (i : Fin n) :
    Multiplicative.toAdd (addIndicatorCoweight lam S) i =
      Multiplicative.toAdd lam i + if i ∈ S then 1 else 0 := by rfl

private theorem esymm_mul_nonnegSchurPoly_int (n : ℕ) (lam : DominantNonnegWeight n) (r : ℕ) :
    MvPolynomial.esymm (Fin n) ℤ r * nonnegSchurPoly n ℤ lam =
      ∑ S ∈ (((Finset.univ : Finset (Fin n)).powersetCard r).filter
          (fun S => Antitone (fun i : Fin n => lam.val i + if i ∈ S then 1 else 0))).attach,
        nonnegSchurPoly n ℤ
          ⟨fun i => lam.val i + if i ∈ S.1 then 1 else 0, (Finset.mem_filter.mp S.2).2⟩ := by
  apply mul_right_cancel₀ (TauCeti.alternant_ne_zero_of_injective (R := ℤ)
    (TauCeti.injective_staircase n))
  rw [mul_assoc, nonnegSchurPoly,
    TauCeti.diagramSchurPoly_mul_alternant n lam.toYoungDiagram lam.colLen_toYoungDiagram_le,
    TauCeti.esymm_mul_alternant, Finset.sum_mul]
  have hdrop :
      (∑ T ∈ (Finset.univ : Finset (Fin n)).powersetCard r, TauCeti.alternant (Fin n) ℤ
          (fun j : Fin n => lam.toYoungDiagram.betaNumber n j + if j ∈ T then 1 else 0)) =
      ∑ T ∈ ((Finset.univ : Finset (Fin n)).powersetCard r).filter
          (fun S => Antitone (fun i : Fin n => lam.val i + if i ∈ S then 1 else 0)),
        TauCeti.alternant (Fin n) ℤ
          (fun j : Fin n => lam.toYoungDiagram.betaNumber n j + if j ∈ T then 1 else 0) := by
    symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun T hT hnot => ?_
    simp only [Finset.mem_filter, hT, true_and] at hnot
    apply TauCeti.alternant_eq_zero_of_not_injective
    intro hinj; apply hnot; intro i j hij; by_contra hlt; push Not at hlt
    have hlam : lam.val j ≤ lam.val i := lam.antitone hij
    have h1 : lam.val i = lam.val j ∧ i ∉ T ∧ j ∈ T := by
      by_cases hi : i ∈ T <;> by_cases hj : j ∈ T <;> simp only [hi, hj, ↓reduceIte] at hlt
      · omega
      · omega
      · exact ⟨by omega, hi, hj⟩
      · omega
    have hlt_ij : (i : ℕ) < (j : ℕ) :=
      Fin.lt_def.mp (lt_of_le_of_ne hij (fun h => by subst h; exact h1.2.1 h1.2.2))
    classical
    let P : ℕ → Prop := fun k => ∃ hk : k < n, lam.val ⟨k, hk⟩ = lam.val j ∧ (⟨k, hk⟩ : Fin n) ∈ T
    have hP : ∃ k, P k ∧ (i : ℕ) < k := ⟨j, ⟨j.2, rfl, h1.2.2⟩, hlt_ij⟩
    let k₀ := Nat.find hP
    have hk₀_spec : P k₀ ∧ (i : ℕ) < k₀ := Nat.find_spec hP
    rcases hk₀_spec with ⟨⟨hk₀n, hk₀val, hk₀T⟩, hi_lt_k₀⟩
    have hprev_lt : k₀ - 1 < n := by omega
    have hprev_val : lam.val ⟨k₀ - 1, hprev_lt⟩ = lam.val j := by
      have : lam.val ⟨k₀ - 1, hprev_lt⟩ ≤ lam.val i :=
        lam.antitone (Fin.le_def.mpr (by dsimp; omega))
      have : lam.val ⟨k₀, hk₀n⟩ ≤ lam.val ⟨k₀ - 1, hprev_lt⟩ :=
        lam.antitone (Fin.le_def.mpr (by dsimp; omega))
      omega
    have hprev_notT : (⟨k₀ - 1, hprev_lt⟩ : Fin n) ∉ T := fun hmem => by
      by_cases heq : (i : ℕ) = k₀ - 1
      · exact h1.2.1 (by convert hmem using 1; exact Fin.ext heq)
      · exact Nat.find_min hP (show k₀ - 1 < k₀ by omega) ⟨⟨hprev_lt, hprev_val, hmem⟩, by omega⟩
    let aFin : Fin n := ⟨k₀ - 1, hprev_lt⟩; let bFin : Fin n := ⟨k₀, hk₀n⟩
    have heq_beta :
        lam.toYoungDiagram.betaNumber n aFin + (if aFin ∈ T then 1 else 0) =
        lam.toYoungDiagram.betaNumber n bFin + (if bFin ∈ T then 1 else 0) := by
      rw [YoungDiagram.betaNumber_def, YoungDiagram.betaNumber_def,
        DominantNonnegWeight.rowLen_toYoungDiagram lam aFin,
        DominantNonnegWeight.rowLen_toYoungDiagram lam bFin]
      simp only [aFin, bFin, hprev_notT, hk₀T, ↓reduceIte, hprev_val, hk₀val]; omega
    have : k₀ - 1 = k₀ := congrArg Fin.val (hinj heq_beta)
    omega
  rw [hdrop, ← Finset.sum_attach]
  refine Finset.sum_congr rfl fun S _ => ?_
  let μS : DominantNonnegWeight n :=
    ⟨fun i => lam.val i + if i ∈ S.1 then 1 else 0, (Finset.mem_filter.mp S.2).2⟩
  rw [nonnegSchurPoly,
    TauCeti.diagramSchurPoly_mul_alternant n μS.toYoungDiagram μS.colLen_toYoungDiagram_le]
  congr 1; funext j
  simp only [YoungDiagram.betaNumber_def, DominantNonnegWeight.rowLen_toYoungDiagram, μS]; omega

/-- The dual Pieri rule for `nonnegSchurPoly` indexed by admissible `r`-subsets of `Fin n`. -/
theorem esymm_mul_nonnegSchurPoly (n : ℕ) (R : Type*) [CommSemiring R]
    (lam : DominantNonnegWeight n) (r : ℕ) :
    MvPolynomial.esymm (Fin n) R r * nonnegSchurPoly n R lam =
      ∑ S ∈ (((Finset.univ : Finset (Fin n)).powersetCard r).filter
          (fun S => Antitone (fun i : Fin n => lam.val i + if i ∈ S then 1 else 0))).attach,
        nonnegSchurPoly n R
          ⟨fun i => lam.val i + if i ∈ S.1 then 1 else 0, (Finset.mem_filter.mp S.2).2⟩ := by
  have hnat : MvPolynomial.esymm (Fin n) ℕ r * nonnegSchurPoly n ℕ lam =
      ∑ S ∈ (((Finset.univ : Finset (Fin n)).powersetCard r).filter
          (fun S => Antitone (fun i : Fin n => lam.val i + if i ∈ S then 1 else 0))).attach,
        nonnegSchurPoly n ℕ
          ⟨fun i => lam.val i + if i ∈ S.1 then 1 else 0, (Finset.mem_filter.mp S.2).2⟩ := by
    apply MvPolynomial.map_injective (Nat.castRingHom ℤ) Nat.cast_injective
    rw [map_mul, map_sum, MvPolynomial.map_esymm, nonnegSchurPoly, TauCeti.map_diagramSchurPoly]
    simpa [nonnegSchurPoly,
      TauCeti.map_diagramSchurPoly] using esymm_mul_nonnegSchurPoly_int n lam r
  have hR := congrArg (MvPolynomial.map (Nat.castRingHom R)) hnat
  rw [map_mul, map_sum, MvPolynomial.map_esymm, nonnegSchurPoly, TauCeti.map_diagramSchurPoly] at hR
  simpa [nonnegSchurPoly, TauCeti.map_diagramSchurPoly] using hR

/-- The dual Pieri rule for `laurentSchurEval` on all dominant coweights `λ ∈ ℤⁿ`. -/
theorem esymm_mul_laurentSchurEval {n : ℕ} {R : Type*} [CommRing R]
    (α : Fin n → Rˣ) (lam : HeckeCosetModule.DominantCoweight n) (r : ℕ) :
    MvPolynomial.eval (fun i => (α i : R)) (MvPolynomial.esymm (Fin n) R r) *
        laurentSchurEval α lam =
      ∑ S ∈ (((Finset.univ : Finset (Fin n)).powersetCard r).filter
          (fun S => Antitone (Multiplicative.toAdd (addIndicatorCoweight lam.val S)))).attach,
        laurentSchurEval α ⟨addIndicatorCoweight lam.val S.1, (Finset.mem_filter.mp S.2).2⟩ := by
  let c := minEntry lam; let μ := nonnegShift lam c le_rfl
  have hanti_iff : ∀ S : Finset (Fin n),
      Antitone (Multiplicative.toAdd (addIndicatorCoweight lam.val S)) ↔
        Antitone (fun i : Fin n => μ.val i + if i ∈ S then 1 else 0) := fun S => by
    constructor <;> intro h i j hij
    · have h1 := h hij; simp only [toAdd_addIndicatorCoweight] at h1
      apply Int.ofNat_le.mp
      rw [Nat.cast_add, Nat.cast_add, nonnegShift_val_cast lam c le_rfl i,
        nonnegShift_val_cast lam c le_rfl j]
      by_cases hi : i ∈ S <;> by_cases hj : j ∈ S <;> simp [hi, hj] at h1 ⊢ <;> omega
    · have h1 := Int.ofNat_le.mpr (h hij)
      rw [Nat.cast_add, Nat.cast_add, nonnegShift_val_cast lam c le_rfl i,
        nonnegShift_val_cast lam c le_rfl j] at h1
      simp only [toAdd_addIndicatorCoweight]
      by_cases hi : i ∈ S <;> by_cases hj : j ∈ S <;> simp [hi, hj] at h1 ⊢ <;> omega
  have hpoly := congrArg (MvPolynomial.eval (fun i => (α i : R)))
    (esymm_mul_nonnegSchurPoly n R μ r)
  rw [map_mul, map_sum] at hpoly
  rw [laurentSchurEval, mul_left_comm]
  change (∏ i : Fin n, ((α i ^ c : Rˣ) : R)) * (MvPolynomial.eval (fun i => (α i : R))
    (MvPolynomial.esymm (Fin n) R r) * nonnegSchurEval (fun i => (α i : R)) μ) = _
  rw [nonnegSchurEval, hpoly, Finset.mul_sum]
  refine Finset.sum_nbij'
    (fun S => ⟨S.1, Finset.mem_filter.mpr
      ⟨(Finset.mem_filter.mp S.2).1, (hanti_iff S.1).mpr (Finset.mem_filter.mp S.2).2⟩⟩)
    (fun S => ⟨S.1, Finset.mem_filter.mpr
      ⟨(Finset.mem_filter.mp S.2).1, (hanti_iff S.1).mp (Finset.mem_filter.mp S.2).2⟩⟩)
    (fun _ _ => Finset.mem_attach _ _) (fun _ _ => Finset.mem_attach _ _)
    (fun _ _ => rfl) (fun _ _ => rfl) fun S _ => ?_
  let lamS : HeckeCosetModule.DominantCoweight n :=
    ⟨addIndicatorCoweight lam.val S.1, (hanti_iff S.1).mpr (Finset.mem_filter.mp S.2).2⟩
  have hcS : c ≤ minEntry lamS := by
    cases n with
    | zero => exact le_rfl
    | succ k =>
      change Multiplicative.toAdd lam.val (Fin.last k) ≤
        Multiplicative.toAdd lam.val (Fin.last k) + if Fin.last k ∈ S.1 then 1 else 0
      split_ifs <;> omega
  symm; rw [laurentSchurEval_eq_of_le α lamS c hcS, nonnegSchurEval]
  congr 3; ext i; apply Int.ofNat.inj
  change ((nonnegShift lamS c hcS).val i : ℤ) = (((μ.val i + if i ∈ S.1 then 1 else 0 : ℕ)) : ℤ)
  rw [nonnegShift_val_cast lamS c hcS i, Nat.cast_add, nonnegShift_val_cast lam c le_rfl i]
  simp only [lamS, toAdd_addIndicatorCoweight]; split_ifs <;> simp; ring

private def lexWeight {n : ℕ} (μ : DominantNonnegWeight n) : ℕ :=
  ∑ i : Fin n, (n - (i : ℕ)) * μ.val i

private theorem sum_sub_lt_of_ne_initialSegment {n r : ℕ} (hr : r ≤ n)
    {S : Finset (Fin n)} (hS : S.card = r)
    (hne : S ≠ Finset.univ.filter (fun i : Fin n => (i : ℕ) < r)) :
    ∑ i ∈ S, (n - (i : ℕ)) <
      ∑ i ∈ Finset.univ.filter (fun i : Fin n => (i : ℕ) < r), (n - (i : ℕ)) := by
  let S₀ : Finset (Fin n) := Finset.univ.filter (fun i : Fin n => (i : ℕ) < r)
  change ∑ i ∈ S, (n - (i : ℕ)) < ∑ i ∈ S₀, (n - (i : ℕ))
  have hS₀_card : S₀.card = r := by
    rw [← Finset.card_range r]
    exact Finset.card_bij (fun i _ => (i : ℕ))
      (fun i hi => Finset.mem_range.mpr (Finset.mem_filter.mp hi).2)
      (fun _ _ _ _ hab => Fin.ext hab)
      (fun k hk => ⟨⟨k, lt_of_lt_of_le (Finset.mem_range.mp hk) hr⟩,
        by simp [S₀, Finset.mem_range.mp hk], rfl⟩)
  have hdiff_card : (S \ S₀).card = (S₀ \ S).card := by
    have := Finset.card_sdiff_add_card_inter S S₀
    have h2 := Finset.card_sdiff_add_card_inter S₀ S; rw [Finset.inter_comm] at h2; omega
  have hpos : 0 < (S₀ \ S).card := by
    rw [Finset.card_pos, Finset.sdiff_nonempty]
    exact fun hsub => hne ((Finset.eq_of_subset_of_card_le hsub (by omega)).symm)
  have hle_left : ∑ i ∈ S \ S₀, (n - (i : ℕ)) ≤ (S \ S₀).card * (n - r) :=
    (Finset.sum_le_sum (f := fun i : Fin n => n - (i : ℕ)) (g := fun _ => n - r) fun i hi => by
      have hnot : i ∉ S₀ := (Finset.mem_sdiff.mp hi).2
      simp only [S₀, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnot; omega).trans_eq
      (by simp)
  have hlt_right : (S₀ \ S).card * (n - r) < ∑ i ∈ S₀ \ S, (n - (i : ℕ)) := by
    rw [show (S₀ \ S).card * (n - r) = ∑ _i ∈ S₀ \ S, (n - r) by simp]
    refine Finset.sum_lt_sum_of_nonempty (Finset.card_pos.mp hpos) fun i hi => ?_
    have hmem : i ∈ S₀ := (Finset.mem_sdiff.mp hi).1
    simp only [S₀, Finset.mem_filter, Finset.mem_univ, true_and] at hmem; omega
  have hsplitS : ∑ i ∈ S, (n - (i : ℕ)) =
      (∑ i ∈ S \ S₀, (n - (i : ℕ))) + ∑ i ∈ S ∩ S₀, (n - (i : ℕ)) := by
    rw [← Finset.sum_sdiff (s₁ := S ∩ S₀) (s₂ := S) Finset.inter_subset_left]; simp
  have hsplitS₀ : ∑ i ∈ S₀, (n - (i : ℕ)) =
      (∑ i ∈ S₀ \ S, (n - (i : ℕ))) + ∑ i ∈ S ∩ S₀, (n - (i : ℕ)) := by
    rw [Finset.inter_comm, ← Finset.sum_sdiff (s₁ := S₀ ∩ S) (s₂ := S₀) Finset.inter_subset_left]
    simp
  have heq_mul : (S \ S₀).card * (n - r) = (S₀ \ S).card * (n - r) := by rw [hdiff_card]
  omega

private theorem esymm_fin_card {N : ℕ} (R : Type*) [CommSemiring R] :
    MvPolynomial.esymm (Fin N) R N = ∏ i : Fin N, MvPolynomial.X i := by
  rw [MvPolynomial.esymm_eq_sum_subtype]
  exact Finset.sum_eq_single_of_mem (s := (Finset.univ : Finset {s : Finset (Fin N) // s.card = N}))
    (f := fun t => ∏ i ∈ t.1, (MvPolynomial.X i : MvPolynomial (Fin N) R))
    ⟨Finset.univ, by simp⟩ (Finset.mem_univ _) fun t _ ht =>
      absurd (Subtype.ext (Finset.eq_univ_of_card t.1 (by simpa using t.2))) ht

/-- Dual Pieri Uniqueness Theorem: any function on dominant coweights normalized by `f(0) = 1`
that satisfies the dual Pieri recursion for all `1 ≤ r ≤ n` coincides with `laurentSchurEval α`. -/
theorem eq_laurentSchurEval_of_dualPieri {n : ℕ} {R : Type*} [CommRing R]
    (α : Fin n → Rˣ) (f : HeckeCosetModule.DominantCoweight n → R)
    (h1 : f ⟨1, fun _ _ _ => le_rfl⟩ = 1)
    (hpieri : ∀ (lam : HeckeCosetModule.DominantCoweight n) (r : ℕ), 1 ≤ r → r ≤ n →
      MvPolynomial.eval (fun i => (α i : R)) (MvPolynomial.esymm (Fin n) R r) * f lam =
        ∑ S ∈ (((Finset.univ : Finset (Fin n)).powersetCard r).filter
            (fun S => Antitone (Multiplicative.toAdd (addIndicatorCoweight lam.val S)))).attach,
          f ⟨addIndicatorCoweight lam.val S.1, (Finset.mem_filter.mp S.2).2⟩) :
    ∀ lam : HeckeCosetModule.DominantCoweight n, f lam = laurentSchurEval α lam := by
  cases n with
  | zero =>
    intro lam
    rw [dominantCoweight_ext (a := lam) (b := ⟨1, fun _ _ _ => le_rfl⟩) (fun i => Fin.elim0 i),
      h1, laurentSchurEval_one]
  | succ k =>
    let N := k + 1
    let PSet (lam : HeckeCosetModule.DominantCoweight N) (r : ℕ) :=
      ((Finset.univ : Finset (Fin N)).powersetCard r).filter
        (fun S => Antitone (Multiplicative.toAdd (addIndicatorCoweight lam.val S)))
    have hstep1 : ∀ lam : HeckeCosetModule.DominantCoweight N,
        (∏ i : Fin N, (α i : R)) * f lam = f (shiftDominant lam 1) := by
      intro lam
      have h := hpieri lam N (Nat.succ_pos k) le_rfl
      rw [esymm_fin_card, map_prod] at h; simp only [MvPolynomial.eval_X] at h
      have hfilt : PSet lam N = {Finset.univ} := by
        ext S
        simp only [PSet, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and,
          Finset.mem_singleton]
        refine ⟨fun hS => Finset.eq_univ_of_card S (by simpa using hS.1), ?_⟩
        rintro rfl; refine ⟨by simp, fun _ _ hij => ?_⟩
        simp only [toAdd_addIndicatorCoweight, Finset.mem_univ, ↓reduceIte]
        exact Int.add_le_add_right (lam.antitone hij) 1
      have hmem : Finset.univ ∈ PSet lam N := by rw [hfilt]; exact Finset.mem_singleton_self _
      change _ = ∑ S ∈ (PSet lam N).attach, _ at h
      rw [Finset.sum_eq_single ⟨Finset.univ, hmem⟩
        (fun S _ hne => absurd (Subtype.ext (Finset.mem_singleton.mp (hfilt ▸ S.2))) hne)
        (fun hnot => absurd (Finset.mem_attach _ _) hnot)] at h
      exact h.trans (congrArg f (dominantCoweight_ext fun i => by simp))
    have hshift_nat : ∀ (m : ℕ) (lam : HeckeCosetModule.DominantCoweight N),
        f (shiftDominant lam (m : ℤ)) = (∏ i : Fin N, ((α i ^ (m : ℤ) : Rˣ) : R)) * f lam := by
      intro m; induction m with
      | zero => intro lam; simp
      | succ m ih =>
        intro lam
        rw [show shiftDominant lam ((m + 1 : ℕ) : ℤ) =
            shiftDominant (shiftDominant lam (m : ℤ)) 1 by
            rw [shiftDominant_add, Nat.cast_add, Nat.cast_one], ← hstep1, ih, ← mul_assoc]
        congr 1; rw [← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun i _ => by
          rw [← Units.val_mul]; congr 1; push_cast; rw [add_comm, zpow_add, zpow_one]
    have hshift : ∀ (c : ℤ) (lam : HeckeCosetModule.DominantCoweight N),
        f (shiftDominant lam c) = (∏ i : Fin N, ((α i ^ c : Rˣ) : R)) * f lam := by
      intro c lam; cases c with
      | ofNat m => exact hshift_nat m lam
      | negSucc m =>
        let m' : ℕ := m + 1
        have hpos := hshift_nat m' (shiftDominant lam (Int.negSucc m))
        rw [shiftDominant_add, show Int.negSucc m + (m' : ℤ) = 0 by omega,
          shiftDominant_zero] at hpos
        rw [hpos, ← mul_assoc, ← Finset.prod_mul_distrib, Finset.prod_eq_one fun i _ => by
          rw [← Units.val_mul, ← zpow_add, show Int.negSucc m + (m' : ℤ) = 0 by omega,
            zpow_zero, Units.val_one], one_mul]
    have hnonneg : ∀ (d w : ℕ) (μ : DominantNonnegWeight N),
        μ.sum = d → lexWeight μ = w →
        f μ.toDominantCoweight = laurentSchurEval α μ.toDominantCoweight := by
      intro d; induction d using Nat.strong_induction_on with
      | ind d ihd =>
        intro w; induction w using Nat.strong_induction_on with
        | ind w ihw =>
          intro μ hsum hw
          by_cases hμ0 : μ.val (0 : Fin N) = 0
          · have hzero : μ = 0 := by
              ext i; simp only [DominantNonnegWeight.zero_val]
              have := μ.antitone (Fin.zero_le i); omega
            rw [hzero, DominantNonnegWeight.toDominantCoweight_zero, h1, laurentSchurEval_one]
          · let M : ℕ := μ.val (0 : Fin N)
            let S₀ : Finset (Fin N) := Finset.univ.filter (fun i : Fin N => μ.val i = M)
            let r : ℕ := S₀.card
            have hr_pos : 1 ≤ r := Finset.card_pos.mpr ⟨(0 : Fin N), by simp [S₀, M]⟩
            have hr_le : r ≤ N := by simpa [Fintype.card_fin] using Finset.card_le_univ S₀
            have hS₀_eq : S₀ = Finset.univ.filter (fun i : Fin N => (i : ℕ) < r) := by
              have hdown : ∀ i j : Fin N, j ∈ S₀ → i ≤ j → i ∈ S₀ := fun i j hj hij => by
                simp only [S₀, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
                have := μ.antitone hij; have := μ.antitone (Fin.zero_le i); omega
              ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              refine ⟨fun hi => ?_, fun hi => ?_⟩
              · have hle := Finset.card_le_card (show Finset.Iic i ⊆ S₀ from
                  fun j hj => hdown j i hi (Finset.mem_Iic.mp hj))
                rw [Fin.card_Iic] at hle; omega
              · by_contra hnot
                have hle := Finset.card_le_card (show S₀ ⊆ Finset.Iio i from fun j hj => by
                  rw [Finset.mem_Iio]; by_contra hge
                  exact hnot (hdown i j hj (not_lt.mp hge)))
                rw [Fin.card_Iio] at hle; omega
            let ν : DominantNonnegWeight N :=
              ⟨fun i => μ.val i - if i ∈ S₀ then 1 else 0, fun i j hij => by
                by_cases hi : i ∈ S₀ <;> by_cases hj : j ∈ S₀
                · simp only [hi, hj, ↓reduceIte]; exact Nat.sub_le_sub_right (μ.antitone hij) 1
                · simp only [hi, hj, ↓reduceIte, Nat.sub_zero]
                  have hiM : μ.val i = M := (Finset.mem_filter.mp hi).2
                  have := μ.antitone (Fin.zero_le j)
                  have : μ.val j ≠ M := fun heq => hj (by simp [S₀, heq]); omega
                · exfalso; rw [hS₀_eq] at hi hj
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
                  have : (i : ℕ) ≤ (j : ℕ) := hij; omega
                · simp only [hi, hj, ↓reduceIte, Nat.sub_zero]; exact μ.antitone hij⟩
            have hν_val : ∀ i : Fin N, ν.val i + (if i ∈ S₀ then 1 else 0) = μ.val i := fun i => by
              by_cases hi : i ∈ S₀
              · have hiM : μ.val i = M := (Finset.mem_filter.mp hi).2
                simp only [ν, hi, ↓reduceIte]; omega
              · simp [ν, hi]
            have hν_sum : ν.sum + r = μ.sum := by
              calc
                ν.sum + r = (∑ i : Fin N, ν.val i) + ∑ i : Fin N, (if i ∈ S₀ then 1 else 0) := by
                  simp [DominantNonnegWeight.sum, r]
                _ = ∑ i : Fin N, (ν.val i + if i ∈ S₀ then 1 else 0) := Finset.sum_add_distrib.symm
                _ = μ.sum := Finset.sum_congr rfl fun i _ => hν_val i
            have hLHS :
                MvPolynomial.eval (fun i => (α i : R)) (MvPolynomial.esymm (Fin N) R r) *
                  f ν.toDominantCoweight =
                MvPolynomial.eval (fun i => (α i : R)) (MvPolynomial.esymm (Fin N) R r) *
                  laurentSchurEval α ν.toDominantCoweight :=
              congrArg _ (ihd ν.sum (by omega) (lexWeight ν) ν rfl rfl)
            rw [hpieri ν.toDominantCoweight r hr_pos hr_le,
              esymm_mul_laurentSchurEval α ν.toDominantCoweight r] at hLHS
            have hS₀_add : addIndicatorCoweight ν.toDominantCoweight.val S₀ =
                μ.toDominantCoweight.val := by
              apply Multiplicative.toAdd.injective; funext i
              simp only [toAdd_addIndicatorCoweight,
                DominantNonnegWeight.toAdd_toDominantCoweight]
              have := hν_val i; split_ifs at this ⊢ <;> omega
            have hS₀_mem : S₀ ∈ PSet ν.toDominantCoweight r := by
              rw [Finset.mem_filter, Finset.mem_powersetCard]
              exact ⟨⟨Finset.subset_univ _, rfl⟩,
                by rw [hS₀_add]; exact μ.toDominantCoweight.antitone⟩
            let s0 : {S // S ∈ PSet ν.toDominantCoweight r} := ⟨S₀, hS₀_mem⟩
            change ∑ S ∈ (PSet ν.toDominantCoweight r).attach, _ =
              ∑ S ∈ (PSet ν.toDominantCoweight r).attach, _ at hLHS
            rw [← Finset.add_sum_erase _ _ (Finset.mem_attach _ s0),
              ← Finset.add_sum_erase _ _ (Finset.mem_attach _ s0)] at hLHS
            have hrest_eq :
                (∑ S ∈ ((PSet ν.toDominantCoweight r).attach).erase s0,
                  f ⟨addIndicatorCoweight ν.toDominantCoweight.val S.1,
                    (Finset.mem_filter.mp S.2).2⟩) =
                ∑ S ∈ ((PSet ν.toDominantCoweight r).attach).erase s0,
                  laurentSchurEval α ⟨addIndicatorCoweight ν.toDominantCoweight.val S.1,
                    (Finset.mem_filter.mp S.2).2⟩ := by
              refine Finset.sum_congr rfl fun S hS => ?_
              have hSne : S.1 ≠ S₀ := fun heq => (Finset.mem_erase.mp hS).1 (Subtype.ext heq)
              have hScard : S.1.card = r :=
                (Finset.mem_powersetCard.mp (Finset.mem_filter.mp S.2).1).2
              let μS : DominantNonnegWeight N :=
                ⟨fun i => ν.val i + if i ∈ S.1 then 1 else 0, fun i j hij => by
                  have h := (Finset.mem_filter.mp S.2).2 hij
                  simp only [toAdd_addIndicatorCoweight,
                    DominantNonnegWeight.toAdd_toDominantCoweight] at h
                  by_cases hi : i ∈ S.1 <;> by_cases hj : j ∈ S.1 <;>
                    simp [hi, hj] at h ⊢ <;> omega⟩
              have hμS_cw : μS.toDominantCoweight =
                  ⟨addIndicatorCoweight ν.toDominantCoweight.val S.1,
                    (Finset.mem_filter.mp S.2).2⟩ :=
                dominantCoweight_ext fun i => by
                  simp only [DominantNonnegWeight.toAdd_toDominantCoweight,
                    toAdd_addIndicatorCoweight, μS]; split_ifs <;> simp
              have hμS_sum : μS.sum = d := by
                rw [← hsum, ← hν_sum, DominantNonnegWeight.sum_def]
                simp [μS, Finset.sum_add_distrib, DominantNonnegWeight.sum_def, hScard]
              have hlex_add : ∀ T : Finset (Fin N),
                  (∑ i : Fin N, (N - (i : ℕ)) * (ν.val i + if i ∈ T then 1 else 0)) =
                    lexWeight ν + ∑ i ∈ T, (N - (i : ℕ)) := fun T => by
                simp_rw [mul_add, Finset.sum_add_distrib]; congr 1; simp [Finset.sum_ite_mem]
              have hμS_lex : lexWeight μS < w := by
                rw [← hw, show lexWeight μ = lexWeight ν + ∑ i ∈ S₀, (N - (i : ℕ)) by
                  rw [← hlex_add S₀]; exact Finset.sum_congr rfl fun i _ => by rw [hν_val i]]
                change (∑ i : Fin N, (N - (i : ℕ)) * (ν.val i + if i ∈ S.1 then 1 else 0)) < _
                rw [hlex_add S.1]; apply Nat.add_lt_add_left; rw [hS₀_eq] at hSne ⊢
                exact sum_sub_lt_of_ne_initialSegment hr_le hScard hSne
              rw [← hμS_cw]; exact ihw (lexWeight μS) hμS_lex μS hμS_sum rfl
            have h0_eq :
                (⟨addIndicatorCoweight ν.toDominantCoweight.val s0.1,
                  (Finset.mem_filter.mp s0.2).2⟩ : HeckeCosetModule.DominantCoweight N) =
                μ.toDominantCoweight :=
              dominantCoweight_ext fun i => by
                simpa [s0] using
                  congrArg (fun x : Multiplicative (Fin N → ℤ) => Multiplicative.toAdd x i) hS₀_add
            rw [hrest_eq] at hLHS
            simpa only [h0_eq] using add_right_cancel hLHS
    intro lam
    let c := minEntry lam
    let μ := nonnegShift lam c le_rfl
    rw [← shiftDominant_toDominantCoweight_nonnegShift lam c le_rfl, hshift,
      laurentSchurEval_shift, hnonneg μ.sum (lexWeight μ) μ rfl rfl]

/-! ### 5. Formal-Series & Analytic Cauchy Identities and Continuity -/

private theorem aeval_eq_eval_self {σ : Type} {R : Type*} [CommSemiring R]
    (u : σ → R) (p : MvPolynomial σ R) : MvPolynomial.aeval u p = MvPolynomial.eval u p := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq_eval_map]
  change MvPolynomial.eval u (MvPolynomial.map (RingHom.id R) p) = _
  rw [MvPolynomial.map_id]

/-- Degree-`d` Cauchy identity for nonnegative dominant weights of rank `min n m`. -/
theorem sum_nonnegSchurEval_mul_eq_eval_hsymm {n m : ℕ} {R : Type*} [CommSemiring R]
    (f : Fin n → R) (g : Fin m → R) (d : ℕ) :
    ∑ lam : {lam : DominantNonnegWeight (min n m) // lam.sum = d},
        nonnegSchurEval f (lam.1.padZero (min_le_left n m)) *
          nonnegSchurEval g (lam.1.padZero (min_le_right n m)) =
      MvPolynomial.eval (fun p : Fin n × Fin m => f p.1 * g p.2)
        (MvPolynomial.hsymm (Fin n × Fin m) R d) := by
  have hcauchy := TauCeti.sum_aeval_schurPoly_mul_aeval_schurPoly (R := R) f g d
  simp_rw [aeval_eq_eval_self] at hcauchy
  rw [← hcauchy]
  have hrestrict :
      (∑ μ : d.Partition, MvPolynomial.eval f (TauCeti.schurPoly (Fin n) R μ) *
          MvPolynomial.eval g (TauCeti.schurPoly (Fin m) R μ)) =
      ∑ μ : {μ : d.Partition // μ.parts.card ≤ min n m},
        MvPolynomial.eval f (TauCeti.schurPoly (Fin n) R μ.1) *
          MvPolynomial.eval g (TauCeti.schurPoly (Fin m) R μ.1) := by
    symm
    rw [← Finset.sum_subtype (Finset.univ.filter (fun μ : d.Partition => μ.parts.card ≤ min n m))
      (p := fun μ : d.Partition => μ.parts.card ≤ min n m) (fun _ => by simp)
      (fun μ => MvPolynomial.eval f (TauCeti.schurPoly (Fin n) R μ) *
        MvPolynomial.eval g (TauCeti.schurPoly (Fin m) R μ))]
    refine Finset.sum_subset (Finset.subset_univ _) fun μ _ hnot => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le, min_lt_iff] at hnot
    rcases hnot with hlt | hlt
    · rw [TauCeti.schurPoly_eq_zero_of_card_lt (σ := Fin n) μ (by simpa using hlt),
        map_zero, zero_mul]
    · rw [TauCeti.schurPoly_eq_zero_of_card_lt (σ := Fin m) μ (by simpa using hlt),
        map_zero, mul_zero]
  rw [hrestrict]; symm
  refine Fintype.sum_equiv (DominantNonnegWeight.equivPartitionLeOfSum (min n m) d) _ _ fun μ => ?_
  let lam := (DominantNonnegWeight.equivPartitionLeOfSum (min n m) d μ).1
  have hpart : lam.toYoungDiagram = YoungDiagram.ofPartition μ.1 :=
    YoungDiagram.ofRowLensFin_rowLen _ (by rw [YoungDiagram.colLen_zero_ofPartition]; exact μ.2)
  have hbridge : ∀ {k : ℕ} (hk : min n m ≤ k) (u : Fin k → R),
      nonnegSchurEval u (lam.padZero hk) =
        MvPolynomial.eval u (TauCeti.schurPoly (Fin k) R μ.1) := fun hk u => by
    rw [nonnegSchurEval, nonnegSchurPoly, DominantNonnegWeight.toYoungDiagram_padZero, hpart,
      ← TauCeti.schurPoly_fin_shapePartition,
      show TauCeti.shapePartition (YoungDiagram.ofPartition μ.1) =
        (YoungDiagram.card_ofPartition μ.1).symm ▸ μ.1 from YoungDiagram.ofPartition_injective
        (by rw [TauCeti.ofPartition_shapePartition, ofPartition_cast_eq]), schurPoly_cast_eq]
  rw [hbridge (min_le_left n m) f, hbridge (min_le_right n m) g]

/-- Formal power series Cauchy identity restricted to nonnegative dominant weights of rank
`min n m`. -/
theorem formalCauchy_powerSeries {n m : ℕ} {R : Type*} [CommSemiring R]
    (f : Fin n → R) (g : Fin m → R) :
    PowerSeries.mk (fun d : ℕ =>
      ∑ lam : {lam : DominantNonnegWeight (min n m) // lam.sum = d},
        nonnegSchurEval f (lam.1.padZero (min_le_left n m)) *
          nonnegSchurEval g (lam.1.padZero (min_le_right n m))) =
      ∏ i : Fin n, ∏ j : Fin m, PowerSeries.mk (fun k : ℕ => (f i * g j) ^ k) := by
  rw [← TauCeti.mk_sum_aeval_schurPoly_mul_aeval_schurPoly (R := R) f g]
  ext d; simp only [PowerSeries.coeff_mk]
  rw [sum_nonnegSchurEval_mul_eq_eval_hsymm,
    TauCeti.sum_aeval_schurPoly_mul_aeval_schurPoly (R := R) f g d, aeval_eq_eval_self]

/-- Triangle inequality bound for complex Schur polynomial evaluations. -/
theorem nonnegSchurEval_norm_le {n : ℕ} (α : Fin n → ℂ) (lam : DominantNonnegWeight n) :
    ‖nonnegSchurEval α lam‖ ≤ nonnegSchurEval (fun i => ‖α i‖) lam := by
  rw [nonnegSchurEval, nonnegSchurEval, nonnegSchurPoly, nonnegSchurPoly,
    TauCeti.eval_diagramSchurPoly, TauCeti.eval_diagramSchurPoly]
  refine (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun T _ => ?_)
  rw [norm_prod]; exact Finset.prod_congr rfl fun i _ => norm_pow _ _

theorem nonnegSchurEval_nonneg {n : ℕ} {a : Fin n → ℝ} (ha : ∀ i, 0 ≤ a i)
    (lam : DominantNonnegWeight n) : 0 ≤ nonnegSchurEval a lam := by
  rw [nonnegSchurEval, nonnegSchurPoly, TauCeti.eval_diagramSchurPoly]
  exact Finset.sum_nonneg fun _ _ => Finset.prod_nonneg fun i _ => pow_nonneg (ha i) _

private theorem hasSum_eval_hsymm_normedField {𝕜 σ : Type*} [NormedField 𝕜]
    [Fintype σ] [DecidableEq σ] {u : σ → 𝕜} (hu : ∀ i, ‖u i‖ < 1) :
    HasSum (fun d : ℕ => MvPolynomial.eval u (MvPolynomial.hsymm σ 𝕜 d))
      (∏ i : σ, (1 - u i)⁻¹) := by
  let e := Equiv.sigmaFiberEquiv (fun γ : σ → ℕ => ∑ i : σ, γ i)
  have hsigma : HasSum (fun x : Σ d : ℕ, {γ : σ → ℕ // ∑ i : σ, γ i = d} =>
      ∏ i : σ, u i ^ x.2.1 i) (∏ i : σ, (1 - u i)⁻¹) :=
    e.hasSum_iff.mpr (TauCeti.hasSum_prod_geometric_of_norm_lt_one hu)
  refine hsigma.sigma fun d => ?_
  let hfin : {γ : σ → ℕ // ∑ i : σ, γ i = d} ≃
      {γ : σ → ℕ // γ ∈ Finset.piAntidiag (Finset.univ : Finset σ) d} :=
    Equiv.subtypeEquivRight fun _ => by simp [Finset.mem_piAntidiag]
  let _ : Fintype {γ : σ → ℕ // ∑ i : σ, γ i = d} := Fintype.ofEquiv _ hfin.symm
  rw [show MvPolynomial.eval u (MvPolynomial.hsymm σ 𝕜 d) =
      ∑ γ : {γ : σ → ℕ // ∑ i : σ, γ i = d}, ∏ i : σ, u i ^ γ.1 i by
    rw [TauCeti.hsymm_eq_sum_piAntidiag, map_sum]
    simp_rw [map_prod, map_pow, MvPolynomial.eval_X]
    rw [← Finset.sum_attach (Finset.piAntidiag (Finset.univ : Finset σ) d)]
    exact (Fintype.sum_equiv hfin _ _ (fun _ => rfl)).symm]
  exact hasSum_fintype _

/-- Generating-function identity for complete homogeneous symmetric polynomials over `ℂ`. -/
theorem hasSum_eval_hsymm_complex {σ : Type*} [Fintype σ] [DecidableEq σ]
    {u : σ → ℂ} (hu : ∀ i, ‖u i‖ < 1) :
    HasSum (fun d : ℕ => MvPolynomial.eval u (MvPolynomial.hsymm σ ℂ d))
      (∏ i : σ, (1 - u i)⁻¹) := hasSum_eval_hsymm_normedField hu

/-- Absolute summability of the complex Schur–Cauchy series whenever `‖α_i β_j‖ < 1`. -/
theorem summable_norm_cauchy_nonnegSchur {n m : ℕ} {α : Fin n → ℂ} {β : Fin m → ℂ}
    (hαβ : ∀ i j, ‖α i * β j‖ < 1) :
    Summable (fun lam : DominantNonnegWeight (min n m) =>
      ‖nonnegSchurEval α (lam.padZero (min_le_left n m)) *
        nonnegSchurEval β (lam.padZero (min_le_right n m))‖) := by
  let a : Fin n → ℝ := fun i => ‖α i‖
  let b : Fin m → ℝ := fun j => ‖β j‖
  have hab : ∀ p : Fin n × Fin m, ‖a p.1 * b p.2‖ < 1 := fun p => by
    rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)), ← norm_mul]
    exact hαβ p.1 p.2
  have hsigma_real : Summable (fun x : Σ d : ℕ, {lam : DominantNonnegWeight (min n m) //
      lam.sum = d} => nonnegSchurEval a (x.2.1.padZero (min_le_left n m)) *
        nonnegSchurEval b (x.2.1.padZero (min_le_right n m))) := by
    rw [summable_sigma_of_nonneg fun _ =>
      mul_nonneg (nonnegSchurEval_nonneg (fun _ => norm_nonneg _) _)
        (nonnegSchurEval_nonneg (fun _ => norm_nonneg _) _)]
    refine ⟨fun _ => (hasSum_fintype _).summable, ?_⟩
    simpa only [tsum_fintype, sum_nonnegSchurEval_mul_eq_eval_hsymm] using
      (hasSum_eval_hsymm_normedField hab).summable
  let e := Equiv.sigmaFiberEquiv (fun lam : DominantNonnegWeight (min n m) => lam.sum)
  have hdom : Summable (fun lam : DominantNonnegWeight (min n m) =>
      nonnegSchurEval a (lam.padZero (min_le_left n m)) *
        nonnegSchurEval b (lam.padZero (min_le_right n m))) := e.summable_iff.mp hsigma_real
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun lam => ?_) hdom
  rw [norm_mul]
  exact mul_le_mul (nonnegSchurEval_norm_le α _) (nonnegSchurEval_norm_le β _)
    (norm_nonneg _) (nonnegSchurEval_nonneg (fun _ => norm_nonneg _) _)

/-- Analytic complex Cauchy identity:
`∑_{λ} s_λ(α) s_λ(β) = ∏_{i, j} (1 - α_i β_j)⁻¹` whenever `‖α_i β_j‖ < 1` for all `i, j`. -/
theorem hasSum_cauchy_nonnegSchur {n m : ℕ} {α : Fin n → ℂ} {β : Fin m → ℂ}
    (hαβ : ∀ i j, ‖α i * β j‖ < 1) :
    HasSum (fun lam : DominantNonnegWeight (min n m) =>
      nonnegSchurEval α (lam.padZero (min_le_left n m)) *
        nonnegSchurEval β (lam.padZero (min_le_right n m)))
      (∏ i : Fin n, ∏ j : Fin m, (1 - α i * β j)⁻¹) := by
  let e := Equiv.sigmaFiberEquiv (fun lam : DominantNonnegWeight (min n m) => lam.sum)
  have hhas_sigma := (e.summable_iff.mpr (summable_norm_cauchy_nonnegSchur hαβ).of_norm).hasSum
  have houter : HasSum (fun d : ℕ =>
      ∑ lam : {lam : DominantNonnegWeight (min n m) // lam.sum = d},
        nonnegSchurEval α (lam.1.padZero (min_le_left n m)) *
          nonnegSchurEval β (lam.1.padZero (min_le_right n m)))
      (∏ i : Fin n, ∏ j : Fin m, (1 - α i * β j)⁻¹) := by
    simp_rw [sum_nonnegSchurEval_mul_eq_eval_hsymm]
    rw [← Fintype.prod_prod_type (fun p : Fin n × Fin m => (1 - α p.1 * β p.2)⁻¹)]
    exact hasSum_eval_hsymm_complex (fun p => hαβ p.1 p.2)
  rw [← (hhas_sigma.sigma fun _ => hasSum_fintype _).unique houter]
  exact e.hasSum_iff.mp hhas_sigma

private theorem continuous_finset_prod_complex {ι X : Type*} [TopologicalSpace X]
    (s : Finset ι) {f : ι → X → ℂ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x => ∏ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp_rw [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self _ _)).mul
      (ih fun _ hi => hf _ (Finset.mem_insert_of_mem hi))

private theorem continuous_finset_sum_complex {ι X : Type*} [TopologicalSpace X]
    (s : Finset ι) {f : ι → X → ℂ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self _ _)).add
      (ih fun _ hi => hf _ (Finset.mem_insert_of_mem hi))

/-- Continuity of the complex Laurent Schur evaluation on `(ℂˣ)ⁿ`. -/
theorem continuous_laurentSchurEval {n : ℕ} (lam : HeckeCosetModule.DominantCoweight n) :
    Continuous (fun α : Fin n → ℂˣ => laurentSchurEval α lam) := by
  unfold laurentSchurEval
  refine Continuous.mul (continuous_finset_prod_complex _ fun i _ =>
    Units.continuous_val.comp ((continuous_zpow (minEntry lam)).comp (continuous_apply i))) ?_
  simp_rw [nonnegSchurEval, nonnegSchurPoly, TauCeti.eval_diagramSchurPoly]
  exact continuous_finset_sum_complex _ fun _ _ => continuous_finset_prod_complex _ fun i _ =>
    (Units.continuous_val.comp (continuous_apply i)).pow _

/-! ### 6. Explicit Formulas and Concrete Witnesses -/

/-- The rank-`2` one-row weight `(k, 0)`. -/
def rowWeightTwo (k : ℕ) : DominantNonnegWeight 2 where
  val := ![k, 0]
  antitone i j hij := by fin_cases i <;> fin_cases j <;> simp at hij ⊢

@[simp] theorem rowWeightTwo_val (k : ℕ) : (rowWeightTwo k).val = ![k, 0] := by rfl

/-- Explicit sum formula for the rank-`2` one-row Schur polynomial `s_{(k, 0)}(α₀, α₁)`. -/
theorem nonnegSchurEval_fin_two_row {R : Type*} [CommSemiring R] (α : Fin 2 → R) (k : ℕ) :
    nonnegSchurEval α (rowWeightTwo k) =
      ∑ j ∈ Finset.range (k + 1), α 0 ^ (k - j) * α 1 ^ j := by
  have hcol : (rowWeightTwo k).toYoungDiagram.colLen 0 ≤ 1 := by
    by_contra hlt; push Not at hlt
    have hmem := YoungDiagram.mem_iff_lt_rowLen.mp (YoungDiagram.mem_iff_lt_colLen.mpr hlt)
    have h1 : (rowWeightTwo k).toYoungDiagram.rowLen 1 = 0 := by
      simpa [rowWeightTwo] using DominantNonnegWeight.rowLen_toYoungDiagram (rowWeightTwo k) 1
    omega
  have hcard : (rowWeightTwo k).toYoungDiagram.card = k := by
    rw [DominantNonnegWeight.card_toYoungDiagram, DominantNonnegWeight.sum_def, Fin.sum_univ_two]
    simp [rowWeightTwo]
  rw [nonnegSchurEval, nonnegSchurPoly, TauCeti.diagramSchurPoly_eq_hsymm_of_colLen_le_one hcol,
    hcard, TauCeti.eval_hsymm_fin_two,
    ← Finset.sum_range_reflect (fun j => α 0 ^ (k - j) * α 1 ^ j) (k + 1)]
  exact Finset.sum_congr rfl fun j hj => by
    rw [Finset.mem_range] at hj
    rw [show k + 1 - 1 - j = k - j by omega, show k - (k - j) = j by omega]

/-- Bialternant quotient form of `s_{(k, 0)}(α₀, α₁)` when `α₀ ≠ α₁` over a field. -/
theorem nonnegSchurEval_fin_two_row_div {K : Type*} [Field K] {α : Fin 2 → K}
    (hα : α 0 ≠ α 1) (k : ℕ) :
    nonnegSchurEval α (rowWeightTwo k) = (α 0 ^ (k + 1) - α 1 ^ (k + 1)) / (α 0 - α 1) := by
  rw [nonnegSchurEval_fin_two_row, eq_div_iff (sub_ne_zero.mpr hα),
    show (∑ j ∈ Finset.range (k + 1), α 0 ^ (k - j) * α 1 ^ j) =
      ∑ j ∈ Finset.range (k + 1), α 0 ^ j * α 1 ^ (k - j) by
      rw [← Finset.sum_range_reflect (fun j => α 0 ^ j * α 1 ^ (k - j)) (k + 1)]
      exact Finset.sum_congr rfl fun j hj => by
        rw [Finset.mem_range] at hj
        rw [show k + 1 - 1 - j = k - j by omega, show k - (k - j) = j by omega]]
  simpa using geom_sum₂_mul (α 0) (α 1) (k + 1)

/-- Equal-variable specialization `s_{(k, 0)}(a, a) = (k + 1) a^k`. -/
theorem nonnegSchurEval_fin_two_row_eq {R : Type*} [CommSemiring R] (a : R) (k : ℕ) :
    nonnegSchurEval ![a, a] (rowWeightTwo k) = ((k + 1 : ℕ) : R) * a ^ k := by
  rw [nonnegSchurEval_fin_two_row]
  have hterm : ∀ j ∈ Finset.range (k + 1),
      (![a, a] : Fin 2 → R) 0 ^ (k - j) * (![a, a] : Fin 2 → R) 1 ^ j = a ^ k := fun j hj => by
    rw [Finset.mem_range] at hj
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, ← pow_add]; congr 1; omega
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-- The rank-`3` staircase weight `(2, 1, 0)`. -/
def staircaseWeightThree : DominantNonnegWeight 3 where
  val := ![2, 1, 0]
  antitone i j hij := by fin_cases i <;> fin_cases j <;> simp at hij ⊢

@[simp] theorem staircaseWeightThree_val : staircaseWeightThree.val = ![2, 1, 0] := by rfl

/-- Explicit factorization `s_{(2, 1, 0)}(α₀, α₁, α₂) = (α₀ + α₁)(α₀ + α₂)(α₁ + α₂)`. -/
theorem nonnegSchurEval_fin_three_two_one_zero {R : Type*} [CommRing R] (α : Fin 3 → R) :
    nonnegSchurEval α staircaseWeightThree = (α 0 + α 1) * (α 0 + α 2) * (α 1 + α 2) := by
  have hpoly_int : nonnegSchurPoly 3 ℤ staircaseWeightThree =
      ((MvPolynomial.X 0 : MvPolynomial (Fin 3) ℤ) + MvPolynomial.X 1) *
        (MvPolynomial.X 0 + MvPolynomial.X 2) * (MvPolynomial.X 1 + MvPolynomial.X 2) := by
    apply mul_right_cancel₀ (TauCeti.alternant_ne_zero_of_injective (R := ℤ)
      (TauCeti.injective_staircase 3))
    rw [nonnegSchurPoly, TauCeti.diagramSchurPoly_mul_alternant 3
        staircaseWeightThree.toYoungDiagram staircaseWeightThree.colLen_toYoungDiagram_le,
      TauCeti.alternant_def, TauCeti.alternant_def, Matrix.det_fin_three, Matrix.det_fin_three]
    have hb : ∀ i : Fin 3, staircaseWeightThree.toYoungDiagram.betaNumber 3 i =
        staircaseWeightThree.val i + (2 - (i : ℕ)) := fun i => by
      rw [YoungDiagram.betaNumber_def, DominantNonnegWeight.rowLen_toYoungDiagram]
    simp only [Matrix.of_apply, hb, staircaseWeightThree_val, Fin.val_zero, Fin.val_one,
      Fin.val_two]; norm_num; ring
  have hmap := congrArg (MvPolynomial.map (Int.castRingHom R)) hpoly_int
  rw [nonnegSchurPoly, TauCeti.map_diagramSchurPoly] at hmap
  rw [nonnegSchurEval, nonnegSchurPoly, hmap]; simp

/-- Concrete numerical witness for `hasSum_cauchy_nonnegSchur`: at `n = m = 2` with
`α = β = ![1 / 2, 0]`, the complex Schur–Cauchy series sums to `4 / 3`. -/
private theorem hasSum_cauchy_nonnegSchur_two_half_witness :
    HasSum (fun lam : DominantNonnegWeight (min 2 2) =>
      nonnegSchurEval (![(1 / 2 : ℂ), 0]) (lam.padZero (min_le_left 2 2)) *
        nonnegSchurEval (![(1 / 2 : ℂ), 0]) (lam.padZero (min_le_right 2 2)))
      (4 / 3 : ℂ) := by
  have h := hasSum_cauchy_nonnegSchur (α := ![(1 / 2 : ℂ), 0]) (β := ![(1 / 2 : ℂ), 0])
    (fun i j => by fin_cases i <;> fin_cases j <;> norm_num)
  have hprod : (∏ i : Fin 2, ∏ j : Fin 2,
      (1 - (![(1 / 2 : ℂ), 0] : Fin 2 → ℂ) i * (![(1 / 2 : ℂ), 0] : Fin 2 → ℂ) j)⁻¹) =
      (4 / 3 : ℂ) := by simp [Fin.prod_univ_two]; norm_num
  rwa [hprod] at h

end PaperLib.CasselmanShalika
