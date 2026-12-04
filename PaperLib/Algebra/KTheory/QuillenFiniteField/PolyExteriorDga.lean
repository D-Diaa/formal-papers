/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.LinearAlgebra.ExteriorAlgebra.Basic
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.Ring.NegOnePow
public import Mathlib.Data.PNat.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Mathlib.RingTheory.GradedAlgebra.Basic
public import Mathlib.RingTheory.TensorProduct.Basic
public import PaperLib.Algebra.KTheory.QuillenFiniteField.AdamsOrder
public import TauCeti.Algebra.Homology.DG.Algebra.Cohomology

import Mathlib.Algebra.DirectSum.Decomposition
import Mathlib.Algebra.Module.Submodule.LinearMap
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finsupp.BigOperators
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.Tactic.Ring

/-!
# Bigraded Polynomial-Exterior Differential Graded Algebra `R[c_1, c_2, …] ⊗ Λ(e_1, e_2, …)`

Constructs the polynomial-exterior differential graded algebra underlying Quillen's (1972)
Eilenberg–Moore and Serre spectral sequences for the Lang–Frobenius homotopy fiber `FΨ^q`:

* Monomial carrier `LangFrobE2Alg R := LangFrobMonom →₀ R` with Chern polynomial generators
  `c_k` (`bideg = (2k, 0)`) and unitary exterior generators `e_k` (`bideg = (0, 2k - 1)`),
  Koszul-signed multiplication, and canonical tensor-product algebra isomorphism
  `langFrobE2AlgEquivTensor : MvPolynomial ℕ+ R ⊗[R] ExteriorAlgebra R (ℕ+ →₀ R) ≃ₐ[R]
  LangFrobE2Alg R`.
* Internal `ℤ`-grading `totalGrading R` and bigrading `bidegPiece R p t`.
* Adams–Frobenius endomorphism `langFrobAdamsEnd q R` (`c_k ↦ q^k c_k`, `e_k ↦ e_k`), weighted
  Koszul differentials `diffWith w`, and Quillen's differential `langFrobDiff q R`
  (`d_q(c_k) = 0`, `d_q(e_k) = (q^k - 1) c_k = adamsOrder q k • c_k`), proved to satisfy
  `TauCeti.IsDGAlgebra`.

## Main definitions

* `LangFrobMonom`, `baseDeg`, `fiberDeg`, `totalDeg`, `extInv`, `extSign`, `extPos`, `extPosSign`.
* `LangFrobE2Alg`, `LangFrobE2Alg.monom`, `LangFrobE2Alg.monomBasis`, `LangFrobE2Alg.cGen`,
  `LangFrobE2Alg.eGen`, `LangFrobE2Alg.langFrobE2AlgEquivTensor`.
* `LangFrobE2Alg.totalGrading`, `LangFrobE2Alg.bidegPiece`, `LangFrobE2Alg.langFrobAdamsEnd`,
  `LangFrobE2Alg.diffWith`, `LangFrobE2Alg.langFrobDiff`.

## Main results

* `LangFrobE2Alg.monom_mul_comm`, `LangFrobE2Alg.cGen_mul_comm`, `LangFrobE2Alg.eGen_mul_self`,
  `LangFrobE2Alg.eGen_mul_comm`.
* `LangFrobE2Alg.isDGAlgebra_diffWith`, `LangFrobE2Alg.isDGAlgebra_langFrobDiff`:
  DG algebra structure with transgression `d_q(e_k) = (q^k - 1) c_k`.


## References

* D. Quillen, *On the cohomology and $K$-theory of the general linear groups over a finite field*,
  Ann. of Math. (2) **96** (1972), 552–586, doi:10.2307/1970825.
* J. McCleary, *A User's Guide to Spectral Sequences*, 2nd ed., Cambridge University Press, 2001,
  Chapters 5 and 7.
-/

public noncomputable section

open DirectSum
open PaperLib.Algebra.KTheory.QuillenFiniteField.AdamsOrder
open scoped BigOperators TensorProduct

namespace PaperLib.Algebra.KTheory.QuillenFiniteField.PolyExteriorDga

/-! ### 1. Monomial Indices, Degrees, and Koszul Signs -/

/-- Basis index `(α, I)` for the monomial `c^α ⊗ e_I` in `R[c_1, c_2, …] ⊗ Λ(e_1, e_2, …)`,
where `α : ℕ+ →₀ ℕ` records polynomial exponents and `I : Finset ℕ+` records strictly increasing
exterior generators (`\label{def:ped-monom}`). -/
abbrev LangFrobMonom : Type := (ℕ+ →₀ ℕ) × Finset ℕ+

/-- Base (Chern polynomial) degree `∑_k 2k · α(k)` of a monomial `c^α ⊗ e_I`
(`\label{def:ped-monom}`). -/
def baseDeg (m : LangFrobMonom) : ℕ :=
  m.1.sum fun k e ↦ 2 * (k : ℕ) * e

/-- Fiber (exterior unitary) degree `∑_{k ∈ I} (2k - 1)` of a monomial `c^α ⊗ e_I`
(`\label{def:ped-monom}`). -/
def fiberDeg (m : LangFrobMonom) : ℕ :=
  m.2.sum fun k ↦ 2 * (k : ℕ) - 1

/-- Total cohomological degree `baseDeg m + fiberDeg m` of a monomial `c^α ⊗ e_I`
(`\label{def:ped-monom}`). -/
def totalDeg (m : LangFrobMonom) : ℕ :=
  baseDeg m + fiberDeg m

/-- Number of inversions `|{(i, j) ∈ I × J | j < i}|` governing exterior multiplication
(`\label{def:ped-monom}`). -/
def extInv (I J : Finset ℕ+) : ℕ :=
  ((I ×ˢ J).filter fun p ↦ p.2 < p.1).card

/-- Koszul multiplication sign `(-1)^{extInv I J} ∈ ℤˣ` (`\label{def:ped-monom}`). -/
def extSign (I J : Finset ℕ+) : ℤˣ :=
  (extInv I J : ℤ).negOnePow

/-- Number of elements of `I` strictly less than `k` (`\label{def:ped-monom}`). -/
def extPos (I : Finset ℕ+) (k : ℕ+) : ℕ :=
  (I.filter (· < k)).card

/-- Koszul sign `(-1)^{|{j ∈ I | j < k}|} ∈ ℤˣ` for extracting or inserting `e_k`
(`\label{def:ped-monom}`). -/
def extPosSign (I : Finset ℕ+) (k : ℕ+) : ℤˣ :=
  (extPos I k : ℤ).negOnePow

@[simp] theorem baseDeg_zero (I : Finset ℕ+) : baseDeg (0, I) = 0 := by
  simp [baseDeg]

theorem baseDeg_eq (m : LangFrobMonom) : baseDeg m = m.1.sum fun k e ↦ 2 * (k : ℕ) * e := by rfl

theorem fiberDeg_eq (m : LangFrobMonom) : fiberDeg m = m.2.sum fun k ↦ 2 * (k : ℕ) - 1 := by rfl

theorem totalDeg_eq (m : LangFrobMonom) : totalDeg m = baseDeg m + fiberDeg m := by rfl

@[simp] theorem fiberDeg_empty (α : ℕ+ →₀ ℕ) : fiberDeg (α, ∅) = 0 := by
  simp [fiberDeg]

theorem baseDeg_add (α β : ℕ+ →₀ ℕ) (I J : Finset ℕ+) :
    baseDeg (α + β, I) = baseDeg (α, J) + baseDeg (β, J) := by
  simp only [baseDeg]
  exact Finsupp.sum_add_index' (fun _ ↦ by simp) (fun _ _ _ ↦ by ring)

theorem fiberDeg_union {I J : Finset ℕ+} (h : Disjoint I J) (α β γ : ℕ+ →₀ ℕ) :
    fiberDeg (α, I ∪ J) = fiberDeg (β, I) + fiberDeg (γ, J) := by
  simpa [fiberDeg] using Finset.sum_union h

theorem totalDeg_mul {I J : Finset ℕ+} (h : Disjoint I J) (α β : ℕ+ →₀ ℕ) :
    totalDeg (α + β, I ∪ J) = totalDeg (α, I) + totalDeg (β, J) := by
  simp only [totalDeg, baseDeg_add α β (I ∪ J) I, fiberDeg_union h (α + β) α β]
  have hba : baseDeg (β, I) = baseDeg (β, J) := rfl
  omega

theorem baseDeg_even (m : LangFrobMonom) : Even (baseDeg m) := by
  refine ⟨m.1.sum fun k e ↦ (k : ℕ) * e, ?_⟩
  simp only [baseDeg, Finsupp.sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

private lemma totalDeg_mod_two (m : LangFrobMonom) :
    (totalDeg m : ℤ).negOnePow = (m.2.card : ℤ).negOnePow := by
  have hb : (baseDeg m : ℤ).negOnePow = 1 := by
    obtain ⟨t, ht⟩ := baseDeg_even m
    exact Int.negOnePow_even _ ⟨(t : ℤ), by omega⟩
  have hf : (fiberDeg m : ℤ).negOnePow = (m.2.card : ℤ).negOnePow := by
    classical
    unfold fiberDeg
    refine Finset.induction_on m.2 (by simp) fun a s ha ih ↦ ?_
    rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha, Nat.cast_add, Nat.cast_add,
      Int.negOnePow_add, Int.negOnePow_add, ih, mul_comm ((s.card : ℤ).negOnePow)]
    congr 1
    have hpos : 1 ≤ (a : ℕ) := a.pos
    have hodd : ((2 * (a : ℕ) - 1 : ℕ) : ℤ) = 2 * ((a : ℕ) - 1 : ℤ) + 1 := by omega
    rw [hodd, Int.negOnePow_add, Int.negOnePow_even _ ⟨(a : ℕ) - 1, by ring⟩, one_mul]
    simp
  rw [totalDeg, Nat.cast_add, Int.negOnePow_add, hb, one_mul, hf]

private lemma extInv_empty_left (J : Finset ℕ+) : extInv ∅ J = 0 := by simp [extInv]
private lemma extInv_empty_right (I : Finset ℕ+) : extInv I ∅ = 0 := by simp [extInv]

private lemma extInv_union_left {I J : Finset ℕ+} (h : Disjoint I J) (K : Finset ℕ+) :
    extInv (I ∪ J) K = extInv I K + extInv J K := by
  classical
  unfold extInv
  rw [Finset.union_product, Finset.filter_union, Finset.card_union_of_disjoint]
  refine Finset.disjoint_filter_filter (Finset.disjoint_left.2 fun p hpI hpJ ↦
    Finset.disjoint_left.mp h (Finset.mem_product.mp hpI).1 (Finset.mem_product.mp hpJ).1)

private lemma extInv_union_right (I : Finset ℕ+) {J K : Finset ℕ+} (h : Disjoint J K) :
    extInv I (J ∪ K) = extInv I J + extInv I K := by
  classical
  unfold extInv
  rw [Finset.product_union, Finset.filter_union, Finset.card_union_of_disjoint]
  refine Finset.disjoint_filter_filter (Finset.disjoint_left.2 fun p hpJ hpK ↦
    Finset.disjoint_left.mp h (Finset.mem_product.mp hpJ).2 (Finset.mem_product.mp hpK).2)

private lemma extInv_assoc {I J K : Finset ℕ+}
    (hIJ : Disjoint I J) (hJK : Disjoint J K) :
    extInv I J + extInv (I ∪ J) K = extInv I (J ∪ K) + extInv J K := by
  rw [extInv_union_left hIJ K, extInv_union_right I hJK]
  omega

private lemma extInv_add_comm {I J : Finset ℕ+} (h : Disjoint I J) :
    extInv I J + extInv J I = I.card * J.card := by
  classical
  unfold extInv
  have hswap : ((J ×ˢ I).filter fun p ↦ p.2 < p.1).card =
      ((I ×ˢ J).filter fun p ↦ p.1 < p.2).card :=
    Finset.card_bij (fun p _ ↦ (p.2, p.1))
      (fun p hp ↦ by
        simp only [Finset.mem_filter, Finset.mem_product] at hp ⊢
        exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩)
      (fun _ _ _ _ hEq ↦ Prod.ext (congrArg Prod.snd hEq) (congrArg Prod.fst hEq))
      (fun q hq ↦ by
        simp only [Finset.mem_filter, Finset.mem_product] at hq ⊢
        exact ⟨(q.2, q.1), ⟨⟨hq.1.2, hq.1.1⟩, hq.2⟩, rfl⟩)
  rw [hswap, ← Finset.card_union_of_disjoint]
  · have hunion : ((I ×ˢ J).filter fun p ↦ p.2 < p.1) ∪ ((I ×ˢ J).filter fun p ↦ p.1 < p.2) =
        I ×ˢ J := by
      ext p
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_product]
      refine ⟨fun hp ↦ hp.elim And.left And.left, fun hp ↦ ?_⟩
      have hne : p.1 ≠ p.2 := fun heq ↦ Finset.disjoint_left.mp h hp.1 (heq ▸ hp.2)
      exact (lt_or_gt_of_ne hne).elim (fun hlt ↦ Or.inr ⟨hp, hlt⟩) (fun hgt ↦ Or.inl ⟨hp, hgt⟩)
    rw [hunion, Finset.card_product]
  · exact Finset.disjoint_left.2 fun p h1 h2 ↦
      lt_asymm (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2

private lemma extInv_singleton_left (k : ℕ+) (J : Finset ℕ+) : extInv {k} J = extPos J k := by
  classical
  unfold extInv extPos
  exact Finset.card_bij (fun p _ ↦ p.2)
    (fun p hp ↦ by
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_singleton] at hp ⊢
      exact ⟨hp.1.2, hp.1.1 ▸ hp.2⟩)
    (fun p₁ hp₁ p₂ hp₂ hEq ↦ by
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_singleton] at hp₁ hp₂
      exact Prod.ext (hp₁.1.1.trans hp₂.1.1.symm) hEq)
    (fun j hj ↦ ⟨(k, j), by simp_all, rfl⟩)

private lemma extInv_singleton_right (I : Finset ℕ+) (k : ℕ+) :
    extInv I {k} = (I.filter (k < ·)).card := by
  classical
  unfold extInv
  exact Finset.card_bij (fun p _ ↦ p.1)
    (fun p hp ↦ by
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_singleton] at hp ⊢
      exact ⟨hp.1.1, hp.1.2 ▸ hp.2⟩)
    (fun p₁ hp₁ p₂ hp₂ hEq ↦ by
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_singleton] at hp₁ hp₂
      exact Prod.ext hEq (hp₁.1.2.trans hp₂.1.2.symm))
    (fun i hi ↦ ⟨(i, k), by simp_all, rfl⟩)

private lemma extPos_union {I J : Finset ℕ+} (h : Disjoint I J) (k : ℕ+) :
    extPos (I ∪ J) k = extPos I k + extPos J k := by
  classical
  simpa [extPos, Finset.filter_union] using
    Finset.card_union_of_disjoint (Finset.disjoint_filter_filter h)

private lemma extPos_add_gt_card {I : Finset ℕ+} {k : ℕ+} (hk : k ∉ I) :
    extPos I k + (I.filter (k < ·)).card = I.card := by
  classical
  unfold extPos
  rw [← Finset.card_union_of_disjoint (Finset.disjoint_left.2 fun _ h1 h2 ↦
    lt_asymm (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2)]
  congr 1
  ext x
  simp only [Finset.mem_union, Finset.mem_filter]
  exact ⟨fun hx ↦ hx.elim And.left And.left, fun hx ↦
    (lt_or_gt_of_ne (fun h : x = k ↦ hk (h ▸ hx))).elim
      (fun h ↦ Or.inl ⟨hx, h⟩) (fun h ↦ Or.inr ⟨hx, h⟩)⟩

theorem extPos_erase_self (I : Finset ℕ+) (k : ℕ+) : extPos (I.erase k) k = extPos I k := by
  classical
  unfold extPos
  congr 1
  ext x
  simp only [Finset.mem_filter, Finset.mem_erase]
  exact ⟨fun ⟨⟨_, hx⟩, hlt⟩ ↦ ⟨hx, hlt⟩, fun ⟨hx, hlt⟩ ↦ ⟨⟨ne_of_lt hlt, hx⟩, hlt⟩⟩

theorem extPos_erase_of_lt {I : Finset ℕ+} {a b : ℕ+} (ha : a ∈ I) (hab : a < b) :
    extPos (I.erase a) b + 1 = extPos I b := by
  classical
  unfold extPos
  have hfilt : (I.erase a).filter (· < b) = (I.filter (· < b)).erase a := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_erase]
    tauto
  rw [hfilt, Finset.card_erase_add_one (Finset.mem_filter.mpr ⟨ha, hab⟩)]

theorem extPos_erase_of_gt {I : Finset ℕ+} {a b : ℕ+} (hab : b < a) :
    extPos (I.erase a) b = extPos I b := by
  classical
  unfold extPos
  congr 1
  ext x
  simp only [Finset.mem_filter, Finset.mem_erase]
  exact ⟨fun ⟨⟨_, hx⟩, hlt⟩ ↦ ⟨hx, hlt⟩, fun ⟨hx, hlt⟩ ↦ ⟨⟨ne_of_lt (lt_trans hlt hab), hx⟩, hlt⟩⟩

theorem extPos_insert_self (I : Finset ℕ+) (k : ℕ+) : extPos (insert k I) k = extPos I k := by
  classical
  unfold extPos
  congr 1
  ext x
  simp only [Finset.mem_filter, Finset.mem_insert]
  exact ⟨fun ⟨hx, hlt⟩ ↦ ⟨hx.resolve_left (ne_of_lt hlt), hlt⟩, fun ⟨hx, hlt⟩ ↦ ⟨Or.inr hx, hlt⟩⟩

theorem extPos_insert_of_lt {I : Finset ℕ+} {a b : ℕ+} (ha : a ∉ I) (hab : a < b) :
    extPos (insert a I) b = extPos I b + 1 := by
  classical
  unfold extPos
  have hfilt : (insert a I).filter (· < b) = insert a (I.filter (· < b)) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_insert]
    exact ⟨fun ⟨hx, hlt⟩ ↦ hx.elim Or.inl (fun h ↦ Or.inr ⟨h, hlt⟩),
      fun hx ↦ hx.elim (fun h ↦ ⟨Or.inl h, h ▸ hab⟩) (fun ⟨h, hlt⟩ ↦ ⟨Or.inr h, hlt⟩)⟩
  rw [hfilt, Finset.card_insert_of_notMem (by simp [ha])]

/-- Every exterior position sign squares to `1`. -/
theorem extPosSign_mul_self (I : Finset ℕ+) (k : ℕ+) :
    extPosSign I k * extPosSign I k = 1 := by simp [extPosSign, Int.units_mul_self]

@[simp] theorem extPosSign_erase_self (I : Finset ℕ+) (k : ℕ+) :
    extPosSign (I.erase k) k = extPosSign I k := by simp [extPosSign, extPos_erase_self]

@[simp] theorem extPosSign_insert_self (I : Finset ℕ+) (k : ℕ+) :
    extPosSign (insert k I) k = extPosSign I k := by simp [extPosSign, extPos_insert_self]

/-- Sign-anticommutation identity for inserting `a < b` and erasing `b`. -/
theorem extPosSign_insert_mul_eq_neg {I : Finset ℕ+} {a b : ℕ+} (ha : a ∉ I) (hab : a < b) :
    extPosSign I a * extPosSign (insert a I) b =
      -(extPosSign I b * extPosSign (I.erase b) a) := by
  simp only [extPosSign, extPos_insert_of_lt ha hab, extPos_erase_of_gt hab,
    ← Int.negOnePow_add, ← Nat.cast_add]
  rw [add_comm (extPos I b) (extPos I a), ← add_assoc, Nat.cast_add, Nat.cast_one,
    Int.negOnePow_succ]

/-! ### 2. The Algebra `LangFrobE2Alg R` and Tensor-Product Equivalence -/

/-- The **Eilenberg–Moore / Serre `E₂`-page polynomial-exterior algebra**
`R[c_1, c_2, …] ⊗_R Λ_R(e_1, e_2, …)` represented on its canonical monomial basis
`LangFrobMonom →₀ R` (`\label{def:ped-alg}`). -/
@[ext]
structure LangFrobE2Alg (R : Type*) [CommRing R] where
  /-- Underlying finitely supported coefficient function on `LangFrobMonom`. -/
  toFinsupp : LangFrobMonom →₀ R

namespace LangFrobE2Alg

variable {R : Type*} [CommRing R]

variable (R) in
/-- Monomial multiplication on the underlying `LangFrobMonom →₀ R` carrier. -/
def mulMonomRaw (m₁ m₂ : LangFrobMonom) : LangFrobMonom →₀ R := by
  classical
  exact if Disjoint m₁.2 m₂.2 then
    extSign m₁.2 m₂.2 • Finsupp.single (m₁.1 + m₂.1, m₁.2 ∪ m₂.2) (1 : R)
  else 0

variable (R) in
/-- Bilinear multiplication on the underlying `LangFrobMonom →₀ R` carrier. -/
def mulBilinRaw :
    (LangFrobMonom →₀ R) →ₗ[R] (LangFrobMonom →₀ R) →ₗ[R] (LangFrobMonom →₀ R) :=
  Finsupp.basisSingleOne.constr R fun m₁ ↦ Finsupp.basisSingleOne.constr R fun m₂ ↦
    mulMonomRaw R m₁ m₂

private lemma basisSingleOne_eq_single (m : LangFrobMonom) :
    (Finsupp.basisSingleOne (R := R) m) = Finsupp.single m (1 : R) := by
  simp [Finsupp.basisSingleOne]

private lemma mulBilinRaw_single (m₁ m₂ : LangFrobMonom) :
    mulBilinRaw R (Finsupp.single m₁ (1 : R)) (Finsupp.single m₂ (1 : R)) =
      mulMonomRaw R m₁ m₂ := by
  rw [← basisSingleOne_eq_single m₁, ← basisSingleOne_eq_single m₂]
  simp only [mulBilinRaw, Module.Basis.constr_basis]

private lemma mulBilinRaw_assoc_single (m₁ m₂ m₃ : LangFrobMonom) :
    mulBilinRaw R (mulBilinRaw R (Finsupp.basisSingleOne m₁) (Finsupp.basisSingleOne m₂))
        (Finsupp.basisSingleOne m₃) =
      mulBilinRaw R (Finsupp.basisSingleOne m₁)
        (mulBilinRaw R (Finsupp.basisSingleOne m₂) (Finsupp.basisSingleOne m₃)) := by
  classical
  rw [basisSingleOne_eq_single, basisSingleOne_eq_single, basisSingleOne_eq_single,
    mulBilinRaw_single, mulBilinRaw_single]
  dsimp only [mulMonomRaw]
  by_cases h12 : Disjoint m₁.2 m₂.2
  · by_cases h23 : Disjoint m₂.2 m₃.2
    · by_cases h13 : Disjoint m₁.2 m₃.2
      · have h12_3 : Disjoint (m₁.2 ∪ m₂.2) m₃.2 := Finset.disjoint_union_left.mpr ⟨h13, h23⟩
        have h1_23 : Disjoint m₁.2 (m₂.2 ∪ m₃.2) := Finset.disjoint_union_right.mpr ⟨h12, h13⟩
        simp only [h12, h23, ↓reduceIte, map_zsmul_unit, LinearMap.smul_apply]
        rw [mulBilinRaw_single (m₁.1 + m₂.1, m₁.2 ∪ m₂.2) m₃,
          mulBilinRaw_single m₁ (m₂.1 + m₃.1, m₂.2 ∪ m₃.2)]
        simp only [mulMonomRaw, h12_3, h1_23, ↓reduceIte, smul_smul, add_assoc, Finset.union_assoc]
        congr 1
        simp only [extSign, ← Int.negOnePow_add, ← Nat.cast_add]
        rw [extInv_assoc h12 h23, add_comm (extInv m₁.2 _)]
      · have h12_3 : ¬ Disjoint (m₁.2 ∪ m₂.2) m₃.2 := fun h ↦
          h13 (Finset.disjoint_union_left.mp h).1
        have h1_23 : ¬ Disjoint m₁.2 (m₂.2 ∪ m₃.2) := fun h ↦
          h13 (Finset.disjoint_union_right.mp h).2
        simp only [h12, h23, ↓reduceIte, map_zsmul_unit, LinearMap.smul_apply]
        rw [mulBilinRaw_single (m₁.1 + m₂.1, m₁.2 ∪ m₂.2) m₃,
          mulBilinRaw_single m₁ (m₂.1 + m₃.1, m₂.2 ∪ m₃.2)]
        simp only [mulMonomRaw, h12_3, h1_23, ↓reduceIte, smul_zero]
    · have h12_3 : ¬ Disjoint (m₁.2 ∪ m₂.2) m₃.2 := fun h ↦
        h23 (Finset.disjoint_union_left.mp h).2
      simp only [h12, h23, ↓reduceIte, map_zero, map_zsmul_unit, LinearMap.smul_apply]
      rw [mulBilinRaw_single (m₁.1 + m₂.1, m₁.2 ∪ m₂.2) m₃]
      simp only [mulMonomRaw, h12_3, ↓reduceIte, smul_zero]
  · by_cases h23 : Disjoint m₂.2 m₃.2
    · have h1_23 : ¬ Disjoint m₁.2 (m₂.2 ∪ m₃.2) := fun h ↦
        h12 (Finset.disjoint_union_right.mp h).1
      simp only [h12, h23, ↓reduceIte, map_zero, LinearMap.zero_apply, map_zsmul_unit]
      rw [mulBilinRaw_single m₁ (m₂.1 + m₃.1, m₂.2 ∪ m₃.2)]
      simp only [mulMonomRaw, h1_23, ↓reduceIte, smul_zero]
    · simp only [h12, h23, ↓reduceIte, map_zero, LinearMap.zero_apply]

instance : Ring (LangFrobE2Alg R) where
  zero := ⟨0⟩
  add x y := ⟨x.toFinsupp + y.toFinsupp⟩
  neg x := ⟨-x.toFinsupp⟩
  sub x y := ⟨x.toFinsupp - y.toFinsupp⟩
  nsmul n x := ⟨n • x.toFinsupp⟩
  zsmul z x := ⟨z • x.toFinsupp⟩
  one := ⟨Finsupp.single (0, ∅) (1 : R)⟩
  mul x y := ⟨mulBilinRaw R x.toFinsupp y.toFinsupp⟩
  add_assoc a b c := LangFrobE2Alg.ext (add_assoc a.toFinsupp b.toFinsupp c.toFinsupp)
  zero_add a := LangFrobE2Alg.ext (zero_add a.toFinsupp)
  add_zero a := LangFrobE2Alg.ext (add_zero a.toFinsupp)
  add_comm a b := LangFrobE2Alg.ext (add_comm a.toFinsupp b.toFinsupp)
  neg_add_cancel a := LangFrobE2Alg.ext (neg_add_cancel a.toFinsupp)
  sub_eq_add_neg a b := LangFrobE2Alg.ext (sub_eq_add_neg a.toFinsupp b.toFinsupp)
  nsmul_zero a := LangFrobE2Alg.ext (zero_nsmul a.toFinsupp)
  nsmul_succ n a := LangFrobE2Alg.ext (succ_nsmul a.toFinsupp n)
  zsmul_zero' a := LangFrobE2Alg.ext (zero_zsmul a.toFinsupp)
  zsmul_succ' n a := LangFrobE2Alg.ext (by
    change ((n.succ : ℕ) : ℤ) • a.toFinsupp = ((n : ℕ) : ℤ) • a.toFinsupp + a.toFinsupp
    rw [Nat.cast_succ, add_zsmul, one_zsmul])
  zsmul_neg' n a := LangFrobE2Alg.ext (by
    change Int.negSucc n • a.toFinsupp = -(((n.succ : ℕ) : ℤ) • a.toFinsupp)
    rw [Int.negSucc_eq, neg_zsmul, Nat.cast_succ])
  left_distrib a b c :=
    LangFrobE2Alg.ext (map_add (mulBilinRaw R a.toFinsupp) b.toFinsupp c.toFinsupp)
  right_distrib a b c := LangFrobE2Alg.ext <| by
    change mulBilinRaw R (a.toFinsupp + b.toFinsupp) c.toFinsupp =
      mulBilinRaw R a.toFinsupp c.toFinsupp + mulBilinRaw R b.toFinsupp c.toFinsupp
    rw [map_add, LinearMap.add_apply]
  zero_mul a := LangFrobE2Alg.ext <| by
    change mulBilinRaw R 0 a.toFinsupp = 0
    rw [map_zero, LinearMap.zero_apply]
  mul_zero a := LangFrobE2Alg.ext (map_zero (mulBilinRaw R a.toFinsupp))
  one_mul a := LangFrobE2Alg.ext <| LinearMap.congr_fun
    (Finsupp.basisSingleOne.ext
      (f₁ := mulBilinRaw R (Finsupp.single (0, ∅) (1 : R)))
      (f₂ := LinearMap.id) fun m ↦ by
      simp only [LinearMap.id_apply, basisSingleOne_eq_single]
      rw [mulBilinRaw_single (0, ∅) m]
      simp [mulMonomRaw, Finset.disjoint_empty_left, extSign, extInv_empty_left]) a.toFinsupp
  mul_one a := LangFrobE2Alg.ext <| LinearMap.congr_fun
    (Finsupp.basisSingleOne.ext
      (f₁ := (mulBilinRaw R).flip (Finsupp.single (0, ∅) (1 : R)))
      (f₂ := LinearMap.id) fun m ↦ by
      simp only [LinearMap.flip_apply, LinearMap.id_apply, basisSingleOne_eq_single]
      rw [mulBilinRaw_single m (0, ∅)]
      simp [mulMonomRaw, Finset.disjoint_empty_right, extSign, extInv_empty_right]) a.toFinsupp
  mul_assoc a b c := LangFrobE2Alg.ext <| by
    have h1 : ∀ m₁ m₂ : LangFrobMonom,
        mulBilinRaw R (mulBilinRaw R (Finsupp.basisSingleOne m₁) (Finsupp.basisSingleOne m₂))
            c.toFinsupp =
          mulBilinRaw R (Finsupp.basisSingleOne m₁)
            (mulBilinRaw R (Finsupp.basisSingleOne m₂) c.toFinsupp) := fun m₁ m₂ ↦
      LinearMap.congr_fun
        (Finsupp.basisSingleOne.ext
          (f₁ := mulBilinRaw R
            (mulBilinRaw R (Finsupp.basisSingleOne m₁) (Finsupp.basisSingleOne m₂)))
          (f₂ := mulBilinRaw R (Finsupp.basisSingleOne m₁) ∘ₗ
            mulBilinRaw R (Finsupp.basisSingleOne m₂))
          fun m₃ ↦ mulBilinRaw_assoc_single m₁ m₂ m₃) c.toFinsupp
    have h2 : ∀ m₁ : LangFrobMonom,
        mulBilinRaw R (mulBilinRaw R (Finsupp.basisSingleOne m₁) b.toFinsupp) c.toFinsupp =
          mulBilinRaw R (Finsupp.basisSingleOne m₁)
            (mulBilinRaw R b.toFinsupp c.toFinsupp) := fun m₁ ↦
      LinearMap.congr_fun
        (Finsupp.basisSingleOne.ext
          (f₁ := ((mulBilinRaw R).flip c.toFinsupp) ∘ₗ
            mulBilinRaw R (Finsupp.basisSingleOne m₁))
          (f₂ := mulBilinRaw R (Finsupp.basisSingleOne m₁) ∘ₗ
            ((mulBilinRaw R).flip c.toFinsupp))
          fun m₂ ↦ h1 m₁ m₂) b.toFinsupp
    exact LinearMap.congr_fun
      (Finsupp.basisSingleOne.ext
        (f₁ := ((mulBilinRaw R).flip c.toFinsupp) ∘ₗ ((mulBilinRaw R).flip b.toFinsupp))
        (f₂ := (mulBilinRaw R).flip (mulBilinRaw R b.toFinsupp c.toFinsupp)) h2) a.toFinsupp

instance : Module R (LangFrobE2Alg R) where
  smul r x := ⟨r • x.toFinsupp⟩
  one_smul x := LangFrobE2Alg.ext (one_smul R x.toFinsupp)
  mul_smul r s x := LangFrobE2Alg.ext (mul_smul r s x.toFinsupp)
  smul_zero r := LangFrobE2Alg.ext (smul_zero r)
  smul_add r x y := LangFrobE2Alg.ext (smul_add r x.toFinsupp y.toFinsupp)
  add_smul r s x := LangFrobE2Alg.ext (add_smul r s x.toFinsupp)
  zero_smul x := LangFrobE2Alg.ext (zero_smul R x.toFinsupp)

@[simp] theorem toFinsupp_zero : (0 : LangFrobE2Alg R).toFinsupp = 0 := by rfl
@[simp] theorem toFinsupp_add (x y : LangFrobE2Alg R) :
    (x + y).toFinsupp = x.toFinsupp + y.toFinsupp := by rfl
@[simp] theorem toFinsupp_smul (r : R) (x : LangFrobE2Alg R) :
    (r • x).toFinsupp = r • x.toFinsupp := by rfl
theorem toFinsupp_zsmul (z : ℤ) (x : LangFrobE2Alg R) :
    (z • x).toFinsupp = z • x.toFinsupp := by rfl
@[simp] theorem toFinsupp_units_zsmul (u : ℤˣ) (x : LangFrobE2Alg R) :
    (u • x).toFinsupp = u • x.toFinsupp := by rfl
@[simp] theorem toFinsupp_one :
    (1 : LangFrobE2Alg R).toFinsupp = Finsupp.single (0, ∅) (1 : R) := by rfl
@[simp] theorem toFinsupp_mul (x y : LangFrobE2Alg R) :
    (x * y).toFinsupp = mulBilinRaw R x.toFinsupp y.toFinsupp := by rfl
private lemma neg_units_zsmul {M : Type*} [AddCommGroup M] (u : ℤˣ) (x : M) :
    (-u) • x = -(u • x) := by simp [Units.smul_def]

instance : Algebra R (LangFrobE2Alg R) :=
  Algebra.ofModule (fun r x y ↦ LangFrobE2Alg.ext (by
    rw [toFinsupp_mul, toFinsupp_smul, toFinsupp_smul, toFinsupp_mul, map_smul,
      LinearMap.smul_apply]))
    (fun r x y ↦ LangFrobE2Alg.ext (by
      rw [toFinsupp_mul, toFinsupp_smul, toFinsupp_smul, toFinsupp_mul, map_smul]))

/-- Underlying finitely supported coefficient function as an `R`-linear equivalence. -/
def toFinsuppEquiv : LangFrobE2Alg R ≃ₗ[R] (LangFrobMonom →₀ R) where
  toFun x := x.toFinsupp
  invFun f := ⟨f⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

/-- Coefficient of a monomial `m` in `x : LangFrobE2Alg R`. -/
def coeff (x : LangFrobE2Alg R) (m : LangFrobMonom) : R := x.toFinsupp m
theorem coeff_eq_toFinsupp (x : LangFrobE2Alg R) (m : LangFrobMonom) :
    x.coeff m = x.toFinsupp m := by rfl

/-- Finite support of monomials appearing with nonzero coefficient in `x : LangFrobE2Alg R`. -/
def support (x : LangFrobE2Alg R) : Finset LangFrobMonom := x.toFinsupp.support

theorem ext_coeff {x y : LangFrobE2Alg R} (h : ∀ m, x.coeff m = y.coeff m) : x = y :=
  LangFrobE2Alg.ext (Finsupp.ext h)

@[simp] theorem mem_support_iff {x : LangFrobE2Alg R} {m : LangFrobMonom} :
    m ∈ x.support ↔ x.coeff m ≠ 0 :=
  Finsupp.mem_support_iff

@[simp] theorem support_zero : (0 : LangFrobE2Alg R).support = ∅ := by
  simp [support]

theorem support_add {x y : LangFrobE2Alg R} :
    (x + y).support ⊆ x.support ∪ y.support := by
  simpa [support] using Finsupp.support_add (g₁ := x.toFinsupp) (g₂ := y.toFinsupp)

theorem support_smul {r : R} {x : LangFrobE2Alg R} :
    (r • x).support ⊆ x.support := by
  simpa [support] using Finsupp.support_smul (b := r) (g := x.toFinsupp)

theorem support_finset_sum {ι : Type*} {s : Finset ι} {f : ι → LangFrobE2Alg R} :
    (∑ i ∈ s, f i).support ⊆ s.biUnion (fun i ↦ (f i).support) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.biUnion_insert]
    exact support_add.trans (Finset.union_subset_union_right ih)

@[simp] theorem coeff_zero (m : LangFrobMonom) : (0 : LangFrobE2Alg R).coeff m = 0 := by rfl
@[simp] theorem coeff_add (x y : LangFrobE2Alg R) (m : LangFrobMonom) :
    (x + y).coeff m = x.coeff m + y.coeff m := by simp [coeff]
@[simp] theorem coeff_smul (r : R) (x : LangFrobE2Alg R) (m : LangFrobMonom) :
    (r • x).coeff m = r * x.coeff m := by simp [coeff]

variable (R) in
/-- Monomial basis element `c^α ⊗ e_I` in `LangFrobE2Alg R` (`\label{def:ped-alg}`). -/
def monom (α : ℕ+ →₀ ℕ) (I : Finset ℕ+) : LangFrobE2Alg R :=
  ⟨Finsupp.single (α, I) (1 : R)⟩

@[simp] theorem toFinsupp_monom (α : ℕ+ →₀ ℕ) (I : Finset ℕ+) :
    (monom R α I).toFinsupp = Finsupp.single (α, I) (1 : R) := by rfl

theorem support_monom_subset (α : ℕ+ →₀ ℕ) (I : Finset ℕ+) :
    (monom R α I).support ⊆ {(α, I)} := by
  simpa [support, monom] using Finsupp.support_single_subset (a := (α, I)) (b := (1 : R))

variable (R) in
/-- Monomial basis `Basis LangFrobMonom R (LangFrobE2Alg R)` (`\label{def:ped-alg}`). -/
def monomBasis : Module.Basis LangFrobMonom R (LangFrobE2Alg R) :=
  Finsupp.basisSingleOne.map toFinsuppEquiv.symm

@[simp] theorem monomBasis_apply (m : LangFrobMonom) :
    monomBasis R m = monom R m.1 m.2 := by
  apply LangFrobE2Alg.ext
  exact basisSingleOne_eq_single m

@[simp] theorem monomBasis_constr_monom {M : Type*} [AddCommGroup M] [Module R M]
    (f : LangFrobMonom → M) (α : ℕ+ →₀ ℕ) (I : Finset ℕ+) :
    (monomBasis R).constr R f (monom R α I) = f (α, I) := by
  rw [← monomBasis_apply (α, I), Module.Basis.constr_basis]

variable (R) in
/-- Polynomial Chern generator `c_k` of bidegree `(2k, 0)` (`\label{def:ped-alg}`). -/
def cGen (k : ℕ+) : LangFrobE2Alg R := monom R (Finsupp.single k 1) ∅

variable (R) in
/-- Exterior unitary generator `e_k` of bidegree `(0, 2k - 1)` (`\label{def:ped-alg}`). -/
def eGen (k : ℕ+) : LangFrobE2Alg R := monom R 0 {k}

theorem support_cGen_subset (k : ℕ+) :
    (cGen R k).support ⊆ {(Finsupp.single k 1, ∅)} := support_monom_subset _ _

theorem support_eGen_subset (k : ℕ+) :
    (eGen R k).support ⊆ {(0, {k})} := support_monom_subset _ _

theorem one_def : (1 : LangFrobE2Alg R) = monom R 0 ∅ := LangFrobE2Alg.ext rfl

theorem monom_mul_monom (α β : ℕ+ →₀ ℕ) (I J : Finset ℕ+) :
    monom R α I * monom R β J =
      if Disjoint I J then extSign I J • monom R (α + β) (I ∪ J) else 0 := by
  classical
  apply LangFrobE2Alg.ext
  rw [toFinsupp_mul, toFinsupp_monom, toFinsupp_monom, mulBilinRaw_single]
  dsimp only [mulMonomRaw]
  split_ifs <;> simp [toFinsupp_units_zsmul, monom]

/-- Helper lifting a monomial-multiplicative linear map to an `R`-algebra homomorphism out of
`LangFrobE2Alg R`. -/
def algHomOfLinear {A : Type*} [Ring A] [Algebra R A] (f : LangFrobE2Alg R →ₗ[R] A)
    (h1 : f (monom R 0 ∅) = 1)
    (hmul : ∀ m₁ m₂ : LangFrobMonom,
      f (monom R m₁.1 m₁.2 * monom R m₂.1 m₂.2) = f (monom R m₁.1 m₁.2) * f (monom R m₂.1 m₂.2)) :
    LangFrobE2Alg R →ₐ[R] A :=
  AlgHom.ofLinearMap f (by rw [one_def]; exact h1) fun x y ↦ by
    have h2 : ∀ m₁ : LangFrobMonom,
        f ∘ₗ LinearMap.mulLeft R (monomBasis R m₁) =
          LinearMap.mulLeft R (f (monomBasis R m₁)) ∘ₗ f :=
      fun m₁ ↦ (monomBasis R).ext fun m₂ ↦ by
        simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, monomBasis_apply]
        exact hmul m₁ m₂
    have h3 : f ∘ₗ LinearMap.mulRight R y = LinearMap.mulRight R (f y) ∘ₗ f :=
      (monomBasis R).ext fun m₁ ↦ by
        simpa only [LinearMap.comp_apply, LinearMap.mulRight_apply, LinearMap.mulLeft_apply] using
          LinearMap.congr_fun (h2 m₁) y
    exact LinearMap.congr_fun h3 x

@[simp] theorem algHomOfLinear_apply {A : Type*} [Ring A] [Algebra R A]
    (f : LangFrobE2Alg R →ₗ[R] A) (h1 : f (monom R 0 ∅) = 1)
    (hmul : ∀ m₁ m₂ : LangFrobMonom,
      f (monom R m₁.1 m₁.2 * monom R m₂.1 m₂.2) = f (monom R m₁.1 m₁.2) * f (monom R m₂.1 m₂.2))
    (x : LangFrobE2Alg R) :
    algHomOfLinear f h1 hmul x = f x := by rfl

/-- Graded commutativity on monomials:
`monom α I * monom β J = (-1)^{|I| · |J|} monom β J * monom α I` (`\label{prop:ped-tensor}`). -/
theorem monom_mul_comm (α β : ℕ+ →₀ ℕ) (I J : Finset ℕ+) :
    monom R α I * monom R β J =
      ((I.card * J.card : ℕ) : ℤ).negOnePow • (monom R β J * monom R α I) := by
  classical
  rw [monom_mul_monom, monom_mul_monom]
  by_cases h : Disjoint I J
  · have h' : Disjoint J I := h.symm
    simp only [h, h', ↓reduceIte, smul_smul, add_comm α β, Finset.union_comm I J]
    congr 1
    simp only [extSign, ← Int.negOnePow_add, ← Nat.cast_add]
    rw [← extInv_add_comm h]
    have hev : ((extInv I J + extInv J I + extInv J I : ℕ) : ℤ) =
        (extInv I J : ℤ) + 2 * (extInv J I : ℤ) := by omega
    rw [hev, Int.negOnePow_add, Int.negOnePow_even (2 * (extInv J I : ℤ))
      ⟨(extInv J I : ℤ), by ring⟩, mul_one]
  · have h' : ¬ Disjoint J I := fun hji ↦ h hji.symm
    simp only [h, h', ↓reduceIte, smul_zero]

/-- Every polynomial generator `c_k` is central in `LangFrobE2Alg R` (`\label{prop:ped-tensor}`). -/
theorem cGen_mul_comm (k : ℕ+) (x : LangFrobE2Alg R) : cGen R k * x = x * cGen R k :=
  LinearMap.congr_fun ((monomBasis R).ext
    (f₁ := LinearMap.mulLeft R (cGen R k)) (f₂ := LinearMap.mulRight R (cGen R k)) fun m ↦ by
    simp only [LinearMap.mulLeft_apply, LinearMap.mulRight_apply, monomBasis_apply]
    rw [cGen, monom_mul_comm]
    simp) x

/-- Every exterior generator `e_k` squares to zero (`\label{prop:ped-tensor}`). -/
@[simp] theorem eGen_mul_self (k : ℕ+) : eGen R k * eGen R k = 0 := by
  rw [eGen, monom_mul_monom]
  simp

/-- Distinct exterior generators anticommute: `e_i * e_j = -(e_j * e_i)`
(`\label{prop:ped-tensor}`). -/
theorem eGen_mul_comm (i j : ℕ+) : eGen R i * eGen R j = -(eGen R j * eGen R i) := by
  rw [eGen, eGen, monom_mul_comm]
  simp

theorem monom_eq_poly_mul_ext (α : ℕ+ →₀ ℕ) (I : Finset ℕ+) :
    monom R α I = monom R α ∅ * monom R 0 I := by
  rw [monom_mul_monom]
  simp [extSign, extInv_empty_left]

private lemma sort_pairwise_lt (I : Finset ℕ+) : (I.sort (· ≤ ·)).Pairwise (· < ·) :=
  (List.pairwise_and_iff.mpr ⟨I.pairwise_sort (· ≤ ·), I.sort_nodup (· ≤ ·)⟩).imp
    fun ⟨hle, hne⟩ ↦ lt_of_le_of_ne hle hne

private lemma list_eq_of_perm_lt {L₁ L₂ : List ℕ+} (hp : L₁.Perm L₂)
    (h1 : L₁.Pairwise (· < ·)) (h2 : L₂.Pairwise (· < ·)) : L₁ = L₂ := by
  induction L₁ generalizing L₂ with
  | nil => exact hp.nil_eq
  | cons a t ih =>
    cases L₂ with
    | nil => cases hp.symm.nil_eq
    | cons b s =>
      rw [List.pairwise_cons] at h1 h2
      have ha : b ≤ a :=
        (List.mem_cons.mp (hp.mem_iff.mp List.mem_cons_self)).elim (fun h ↦ h ▸ le_rfl)
          (fun h ↦ le_of_lt (h2.1 a h))
      have hb : a ≤ b :=
        (List.mem_cons.mp (hp.symm.mem_iff.mp List.mem_cons_self)).elim (fun h ↦ h ▸ le_rfl)
          (fun h ↦ le_of_lt (h1.1 b h))
      obtain rfl : a = b := le_antisymm hb ha
      exact congrArg (a :: ·) (ih hp.cons_inv h1.2 h2.2)

private lemma sort_eq_of_pairwise_lt {s : Finset ℕ+} {L : List ℕ+} (hL : L.Pairwise (· < ·))
    (hmem : ∀ x, x ∈ s ↔ x ∈ L) : s.sort (· ≤ ·) = L :=
  list_eq_of_perm_lt
    ((List.perm_ext_iff_of_nodup (s.sort_nodup (· ≤ ·)) (hL.imp ne_of_lt)).mpr fun x ↦ by
      rw [Finset.mem_sort, hmem])
    (sort_pairwise_lt s) hL

theorem prod_sort_eGen (I : Finset ℕ+) :
    ((I.sort (· ≤ ·)).map (eGen R)).prod = monom R 0 I := by
  classical
  have hAux : ∀ (L : List ℕ+), L.Pairwise (· < ·) →
      (L.map (eGen R)).prod = monom R 0 L.toFinset := by
    intro L hL
    induction L with
    | nil => simp [one_def]
    | cons a t ih =>
      rw [List.pairwise_cons] at hL
      rw [List.map_cons, List.prod_cons, ih hL.2, List.toFinset_cons]
      have hdisj : Disjoint ({a} : Finset ℕ+) t.toFinset := by
        rw [Finset.disjoint_singleton_left, List.mem_toFinset]
        exact fun ha ↦ lt_irrefl a (hL.1 a ha)
      rw [eGen, monom_mul_monom]
      simp only [hdisj, ↓reduceIte, zero_add, Finset.singleton_union]
      have hinv : extInv {a} t.toFinset = 0 := by
        rw [extInv_singleton_left, extPos, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        exact fun x hx ↦ not_lt.mpr (le_of_lt (hL.1 x (List.mem_toFinset.mp hx)))
      simp [extSign, hinv]
  have h := hAux (I.sort (· ≤ ·)) (sort_pairwise_lt I)
  rwa [Finset.sort_toFinset] at h

private lemma basisMonomials_eq (α : ℕ+ →₀ ℕ) :
    MvPolynomial.basisMonomials ℕ+ R α = MvPolynomial.monomial α (1 : R) := rfl

variable (R) in
/-- Canonical `R`-algebra morphism `MvPolynomial ℕ+ R →ₐ[R] LangFrobE2Alg R` sending
`monomial α 1 ↦ monom α ∅` and `X k ↦ c_k` (`\label{prop:ped-tensor}`). -/
def polyToAlg : MvPolynomial ℕ+ R →ₐ[R] LangFrobE2Alg R :=
  AlgHom.ofLinearMap ((MvPolynomial.basisMonomials ℕ+ R).constr R fun α ↦ monom R α ∅)
    (by
      have h1 : (1 : MvPolynomial ℕ+ R) = MvPolynomial.basisMonomials ℕ+ R 0 := by
        rw [basisMonomials_eq, MvPolynomial.monomial_zero', map_one]
      rw [h1, Module.Basis.constr_basis, one_def])
    fun p q ↦ by
      have h2 : ∀ α : ℕ+ →₀ ℕ,
          ((MvPolynomial.basisMonomials ℕ+ R).constr R fun γ ↦ monom R γ ∅) ∘ₗ
              LinearMap.mulLeft R (MvPolynomial.basisMonomials ℕ+ R α) =
            LinearMap.mulLeft R (monom R α ∅) ∘ₗ
              ((MvPolynomial.basisMonomials ℕ+ R).constr R fun γ ↦ monom R γ ∅) :=
        fun α ↦ (MvPolynomial.basisMonomials ℕ+ R).ext fun β ↦ by
          simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, Module.Basis.constr_basis]
          rw [basisMonomials_eq, basisMonomials_eq, MvPolynomial.monomial_mul_monomial, one_mul,
            ← basisMonomials_eq (R := R) (α + β), Module.Basis.constr_basis, monom_mul_monom]
          simp [extSign, extInv_empty_left]
      have h3 : ((MvPolynomial.basisMonomials ℕ+ R).constr R fun γ ↦ monom R γ ∅) ∘ₗ
            LinearMap.mulRight R q =
          LinearMap.mulRight R (((MvPolynomial.basisMonomials ℕ+ R).constr R fun γ ↦ monom R γ ∅) q)
            ∘ₗ ((MvPolynomial.basisMonomials ℕ+ R).constr R fun γ ↦ monom R γ ∅) :=
        (MvPolynomial.basisMonomials ℕ+ R).ext fun α ↦ by
          simpa only [LinearMap.comp_apply, LinearMap.mulRight_apply, LinearMap.mulLeft_apply,
            Module.Basis.constr_basis] using LinearMap.congr_fun (h2 α) q
      exact LinearMap.congr_fun h3 p

@[simp] theorem polyToAlg_monomial_one (α : ℕ+ →₀ ℕ) :
    polyToAlg R (MvPolynomial.monomial α (1 : R)) = monom R α ∅ := by
  change (MvPolynomial.basisMonomials ℕ+ R).constr R _ (MvPolynomial.basisMonomials ℕ+ R α) = _
  simp only [Module.Basis.constr_basis]

@[simp] theorem polyToAlg_X (k : ℕ+) :
    polyToAlg R (MvPolynomial.X k) = cGen R k :=
  polyToAlg_monomial_one (Finsupp.single k 1)

variable (R) in
/-- Canonical `R`-algebra morphism `ExteriorAlgebra R (ℕ+ →₀ R) →ₐ[R] LangFrobE2Alg R`
sending `ι (single k 1) ↦ e_k` (`\label{prop:ped-tensor}`). -/
def exteriorToAlg :
    ExteriorAlgebra R (ℕ+ →₀ R) →ₐ[R] LangFrobE2Alg R :=
  ExteriorAlgebra.lift R
    ⟨Finsupp.linearCombination R (eGen R), fun v ↦ by
      classical
      have hSq : ∀ s : Finset ℕ+,
          (∑ k ∈ s, v k • eGen R k) * (∑ k ∈ s, v k • eGen R k) = 0 := fun s ↦ by
        refine Finset.induction_on s (by simp) fun a t ha ih ↦ ?_
        rw [Finset.sum_insert ha, add_mul, mul_add, mul_add, ih, add_zero,
          smul_mul_smul_comm, eGen_mul_self, smul_zero, zero_add,
          Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
        refine Finset.sum_eq_zero fun b _ ↦ ?_
        rw [smul_mul_smul_comm, smul_mul_smul_comm, mul_comm (v b) (v a), eGen_mul_comm a b,
          smul_neg, neg_add_cancel]
      simpa [Finsupp.linearCombination_apply, Finsupp.sum] using hSq v.support⟩

@[simp] theorem exteriorToAlg_ι_single (k : ℕ+) :
    exteriorToAlg R (ExteriorAlgebra.ι R (Finsupp.single k (1 : R))) = eGen R k := by
  simp [exteriorToAlg]

variable (R) in
/-- Ordered exterior product `∏_{k ∈ I} ι(single k 1)` in `ExteriorAlgebra R (ℕ+ →₀ R)`. -/
def extProdList (I : Finset ℕ+) :
    ExteriorAlgebra R (ℕ+ →₀ R) :=
  ((I.sort (· ≤ ·)).map fun k ↦ ExteriorAlgebra.ι R (Finsupp.single k (1 : R))).prod

/-- Applying an `R`-algebra endomorphism that fixes `ι (single k 1)` for all `k ∈ I` fixes
`extProdList R I`. -/
theorem map_extProdList_eq_self (f : ExteriorAlgebra R (ℕ+ →₀ R) →ₐ[R] ExteriorAlgebra R (ℕ+ →₀ R))
    {I : Finset ℕ+}
    (hf : ∀ k ∈ I,
      f (ExteriorAlgebra.ι R (Finsupp.single k (1 : R))) =
        ExteriorAlgebra.ι R (Finsupp.single k (1 : R))) :
    f (extProdList R I) = extProdList R I := by
  simp only [extProdList, map_list_prod, List.map_map]
  congr 1
  refine List.map_congr_left fun k hk ↦ ?_
  exact hf k ((Finset.mem_sort (· ≤ ·)).mp hk)

variable (R) in
private lemma extProdList_mul_extProdList (I J : Finset ℕ+) :
    extProdList R I * extProdList R J =
      if Disjoint I J then extSign I J • extProdList R (I ∪ J) else 0 := by
  classical
  have hSingle : ∀ (x : ℕ+) (M : List ℕ+), M.Pairwise (· < ·) →
      ExteriorAlgebra.ι R (Finsupp.single x (1 : R)) *
        (M.map fun k ↦ ExteriorAlgebra.ι R (Finsupp.single k (1 : R))).prod =
      if x ∉ M.toFinset then extPosSign M.toFinset x • extProdList R (insert x M.toFinset)
      else 0 := by
    intro x M hM
    induction M with
    | nil => simp [extPosSign, extPos, extProdList]
    | cons y r ihr =>
      rw [List.pairwise_cons] at hM
      rw [List.map_cons, List.prod_cons]
      rcases lt_trichotomy x y with hxy | rfl | hyx
      · have hxM : x ∉ (y :: r).toFinset := by
          simp only [List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, not_or]
          exact ⟨ne_of_lt hxy, fun hr ↦ lt_asymm hxy (hM.1 x hr)⟩
        have hpos0 : extPos (y :: r).toFinset x = 0 := by
          rw [extPos, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro z hz
          simp only [List.toFinset_cons, Finset.mem_insert, List.mem_toFinset] at hz
          exact hz.elim (fun h ↦ h ▸ not_lt.mpr (le_of_lt hxy))
            (fun h ↦ not_lt.mpr (le_of_lt (lt_trans hxy (hM.1 z h))))
        have hsort : (insert x (y :: r).toFinset).sort (· ≤ ·) = x :: y :: r :=
          sort_eq_of_pairwise_lt
            (List.pairwise_cons.mpr ⟨fun z hz ↦ (List.mem_cons.mp hz).elim (fun h ↦ h ▸ hxy)
              (fun h ↦ lt_trans hxy (hM.1 z h)), List.pairwise_cons.mpr hM⟩)
            (fun z ↦ by simp [List.toFinset_cons])
        simp only [hxM, not_false_eq_true, ↓reduceIte, extPosSign, hpos0, extProdList, hsort,
          List.map_cons, List.prod_cons]
        simp
      · rw [← mul_assoc, ExteriorAlgebra.ι_sq_zero (R := R) (Finsupp.single x (1 : R)), zero_mul]
        simp
      · have hanti : ExteriorAlgebra.ι R (Finsupp.single x (1 : R)) *
            ExteriorAlgebra.ι R (Finsupp.single y (1 : R)) =
          -(ExteriorAlgebra.ι R (Finsupp.single y (1 : R)) *
            ExteriorAlgebra.ι R (Finsupp.single x (1 : R))) := by
          have h0 := ExteriorAlgebra.ι_sq_zero (R := R)
            (Finsupp.single x (1 : R) + Finsupp.single y (1 : R))
          rw [map_add, add_mul, mul_add, mul_add, ExteriorAlgebra.ι_sq_zero (R := R),
            ExteriorAlgebra.ι_sq_zero (R := R), zero_add, add_zero] at h0
          exact eq_neg_of_add_eq_zero_left h0
        rw [← mul_assoc, hanti, neg_mul, mul_assoc, ihr hM.2]
        by_cases hxr : x ∈ r.toFinset
        · simp [hxr]
        · have hxM : x ∉ (y :: r).toFinset := by simp [List.toFinset_cons, ne_of_gt hyx, hxr]
          simp only [hxr, hxM, not_false_eq_true, ↓reduceIte, mul_smul_comm]
          rw [← neg_units_zsmul]
          have hpos : extPos (y :: r).toFinset x = extPos r.toFinset x + 1 := by
            rw [List.toFinset_cons]
            exact extPos_insert_of_lt
              (fun hyr ↦ lt_irrefl y (hM.1 y (List.mem_toFinset.mp hyr))) hyx
          have hsign : -(extPosSign r.toFinset x) = extPosSign (y :: r).toFinset x := by
            simp only [extPosSign, hpos, Nat.cast_add, Nat.cast_one, Int.negOnePow_succ]
          rw [hsign]
          congr 1
          have hsort : (insert x (y :: r).toFinset).sort (· ≤ ·) =
              y :: (insert x r.toFinset).sort (· ≤ ·) :=
            sort_eq_of_pairwise_lt
              (List.pairwise_cons.mpr ⟨fun z hz ↦ by
                rw [Finset.mem_sort, Finset.mem_insert, List.mem_toFinset] at hz
                exact hz.elim (fun h ↦ h ▸ hyx) (fun h ↦ hM.1 z h), sort_pairwise_lt _⟩)
              (fun z ↦ by
                simp only [Finset.mem_insert, List.toFinset_cons, List.mem_cons, Finset.mem_sort,
                  List.mem_toFinset]
                tauto)
          simp only [extProdList, hsort, List.map_cons, List.prod_cons]
  have hList : ∀ (L₁ L₂ : List ℕ+), L₁.Pairwise (· < ·) → L₂.Pairwise (· < ·) →
      (L₁.map fun k ↦ ExteriorAlgebra.ι R (Finsupp.single k (1 : R))).prod *
        (L₂.map fun k ↦ ExteriorAlgebra.ι R (Finsupp.single k (1 : R))).prod =
      if Disjoint L₁.toFinset L₂.toFinset then
        extSign L₁.toFinset L₂.toFinset • extProdList R (L₁.toFinset ∪ L₂.toFinset)
      else 0 := by
    intro L₁
    induction L₁ with
    | nil =>
      intro L₂ _ hL₂
      have hsort : L₂.toFinset.sort (· ≤ ·) = L₂ :=
        sort_eq_of_pairwise_lt hL₂ fun x ↦ List.mem_toFinset
      simp [extSign, extInv_empty_left, extProdList, hsort]
    | cons a t ih =>
      intro L₂ hL₁ hL₂
      rw [List.pairwise_cons] at hL₁
      rw [List.map_cons, List.prod_cons, mul_assoc, ih L₂ hL₁.2 hL₂]
      by_cases ht2 : Disjoint t.toFinset L₂.toFinset
      · simp only [ht2, ↓reduceIte, mul_smul_comm]
        have hS := hSingle a _ (sort_pairwise_lt (t.toFinset ∪ L₂.toFinset))
        rw [Finset.sort_toFinset] at hS
        change extSign t.toFinset L₂.toFinset •
            (ExteriorAlgebra.ι R (Finsupp.single a 1) *
              (((t.toFinset ∪ L₂.toFinset).sort (· ≤ ·)).map fun k ↦
                ExteriorAlgebra.ι R (Finsupp.single k 1)).prod) = _
        rw [hS]
        by_cases ha2 : a ∈ L₂.toFinset
        · simp [ha2]
        · have hat : a ∉ t.toFinset := fun h ↦ lt_irrefl a (hL₁.1 a (List.mem_toFinset.mp h))
          have hdisj : Disjoint (insert a t.toFinset) L₂.toFinset :=
            Finset.disjoint_insert_left.mpr ⟨ha2, ht2⟩
          have haU : a ∉ t.toFinset ∪ L₂.toFinset := by simp [hat, ha2]
          simp only [haU, List.toFinset_cons, hdisj, not_false_eq_true, ↓reduceIte, smul_smul,
            Finset.insert_union]
          congr 1
          have hposT : extPos t.toFinset a = 0 := by
            rw [extPos, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
            exact fun x hx ↦ not_lt.mpr (le_of_lt (hL₁.1 x (List.mem_toFinset.mp hx)))
          have hinv : extInv (insert a t.toFinset) L₂.toFinset =
              extInv t.toFinset L₂.toFinset + extPos L₂.toFinset a := by
            rw [← Finset.singleton_union,
              extInv_union_left (Finset.disjoint_singleton_left.mpr hat),
              extInv_singleton_left, add_comm]
          simp only [extSign, extPosSign, ← Int.negOnePow_add, ← Nat.cast_add,
            extPos_union ht2, hposT, zero_add, hinv]
      · simp [ht2]
  have h := hList (I.sort (· ≤ ·)) (J.sort (· ≤ ·)) (sort_pairwise_lt I) (sort_pairwise_lt J)
  simpa only [extProdList, Finset.sort_toFinset] using h

variable (R) in
/-- **Canonical Tensor-Product Algebra Equivalence**:
`R[c_1, c_2, …] ⊗_R Λ_R(e_1, e_2, …) ≃ₐ[R] LangFrobE2Alg R` (`\label{prop:ped-tensor}`). -/
def langFrobE2AlgEquivTensor :
    MvPolynomial ℕ+ R ⊗[R] ExteriorAlgebra R (ℕ+ →₀ R) ≃ₐ[R] LangFrobE2Alg R := by
  let toAlg : MvPolynomial ℕ+ R ⊗[R] ExteriorAlgebra R (ℕ+ →₀ R) →ₐ[R] LangFrobE2Alg R :=
    Algebra.TensorProduct.lift (polyToAlg R) (exteriorToAlg R) fun p q ↦ by
      change polyToAlg R p * exteriorToAlg R q = exteriorToAlg R q * polyToAlg R p
      exact LinearMap.congr_fun ((MvPolynomial.basisMonomials ℕ+ R).ext
        (f₁ := LinearMap.mulRight R (exteriorToAlg R q) ∘ₗ (polyToAlg R).toLinearMap)
        (f₂ := LinearMap.mulLeft R (exteriorToAlg R q) ∘ₗ (polyToAlg R).toLinearMap) fun α ↦ by
        simp only [LinearMap.comp_apply, LinearMap.mulRight_apply, LinearMap.mulLeft_apply,
          AlgHom.toLinearMap_apply, basisMonomials_eq, polyToAlg_monomial_one]
        exact LinearMap.congr_fun ((monomBasis R).ext
          (f₁ := LinearMap.mulLeft R (monom R α ∅))
          (f₂ := LinearMap.mulRight R (monom R α ∅)) fun m ↦ by
          simp only [LinearMap.mulLeft_apply, LinearMap.mulRight_apply, monomBasis_apply]
          rw [monom_mul_comm]
          simp) (exteriorToAlg R q)) p
  let invLin : LangFrobE2Alg R →ₗ[R] MvPolynomial ℕ+ R ⊗[R] ExteriorAlgebra R (ℕ+ →₀ R) :=
    (monomBasis R).constr R fun m ↦ MvPolynomial.monomial m.1 (1 : R) ⊗ₜ[R] extProdList R m.2
  let invAlg : LangFrobE2Alg R →ₐ[R] MvPolynomial ℕ+ R ⊗[R] ExteriorAlgebra R (ℕ+ →₀ R) :=
    algHomOfLinear invLin (by
      simp [invLin, extProdList, Algebra.TensorProduct.one_def]) fun m₁ m₂ ↦ by
      classical
      rw [monom_mul_monom]
      simp only [invLin, monomBasis_constr_monom, Algebra.TensorProduct.tmul_mul_tmul,
        MvPolynomial.monomial_mul_monomial, one_mul, extProdList_mul_extProdList]
      by_cases h : Disjoint m₁.2 m₂.2
      · simp only [h, ↓reduceIte, map_zsmul_unit, TensorProduct.tmul_smul, monomBasis_constr_monom]
        rfl
      · simp only [h, ↓reduceIte, map_zero, TensorProduct.tmul_zero]
  refine AlgEquiv.ofAlgHom toAlg invAlg ?_ ?_
  · refine AlgHom.ext fun x ↦ LinearMap.congr_fun
      ((monomBasis R).ext (f₁ := (toAlg.comp invAlg).toLinearMap) (f₂ := LinearMap.id) fun m ↦ ?_) x
    simp only [AlgHom.toLinearMap_apply, AlgHom.comp_apply, LinearMap.id_apply, monomBasis_apply,
      invAlg, algHomOfLinear_apply, invLin, monomBasis_constr_monom, toAlg,
      Algebra.TensorProduct.lift_tmul, polyToAlg_monomial_one, extProdList, map_list_prod,
      List.map_map]
    have hmap : ((fun y ↦ exteriorToAlg R y) ∘
        fun k ↦ ExteriorAlgebra.ι R (Finsupp.single k (1 : R))) = eGen R :=
      funext fun k ↦ exteriorToAlg_ι_single k
    rw [hmap, prod_sort_eGen, ← monom_eq_poly_mul_ext]
  · refine Algebra.TensorProduct.ext (MvPolynomial.algHom_ext fun k ↦ ?_)
      (ExteriorAlgebra.hom_ext <| Finsupp.lhom_ext' fun k ↦ LinearMap.ext_ring ?_)
    · simp [toAlg, invAlg, invLin, extProdList, MvPolynomial.X]
    · simp [toAlg, invAlg, invLin, eGen, extProdList, MvPolynomial.monomial_zero']

@[simp] theorem langFrobE2AlgEquivTensor_symm_monom (α : ℕ+ →₀ ℕ) (I : Finset ℕ+) :
    (langFrobE2AlgEquivTensor R).symm (monom R α I) =
      MvPolynomial.monomial α (1 : R) ⊗ₜ[R] extProdList R I := by simp [langFrobE2AlgEquivTensor]

@[simp] theorem langFrobE2AlgEquivTensor_X_tmul_one (k : ℕ+) :
    langFrobE2AlgEquivTensor R (MvPolynomial.X k ⊗ₜ[R] 1) = cGen R k := by
  simp [langFrobE2AlgEquivTensor]

@[simp] theorem langFrobE2AlgEquivTensor_one_tmul_ι (k : ℕ+) :
    langFrobE2AlgEquivTensor R (1 ⊗ₜ[R] ExteriorAlgebra.ι R (Finsupp.single k (1 : R))) =
      eGen R k := by simp [langFrobE2AlgEquivTensor]

/-! ### 3. Internal Grading, Bigrading, and Degreewise Finite-Dimensionality -/

private lemma units_zsmul_mem {S : Submodule R (LangFrobE2Alg R)} (u : ℤˣ)
    {x : LangFrobE2Alg R} (hx : x ∈ S) : u • x ∈ S := by
  rw [Units.smul_def, ← Int.cast_smul_eq_zsmul R]
  exact S.smul_mem _ hx

variable (R) in
/-- Degree-`n` homogeneous piece of `LangFrobE2Alg R` (`\label{def:ped-grading}`). -/
def totalGrading (n : ℤ) : Submodule R (LangFrobE2Alg R) where
  carrier := {x | ∀ m ∈ x.support, (totalDeg m : ℤ) = n}
  zero_mem' m hm := by simp [support_zero] at hm
  add_mem' {a b} ha hb m hm :=
    (Finset.mem_union.mp (support_add hm)).elim (ha m) (hb m)
  smul_mem' _ {_} ha m hm := ha m (support_smul hm)

variable (R) in
/-- Bidegree-`(p, t)` submodule of `LangFrobE2Alg R` (`\label{def:ped-grading}`). -/
def bidegPiece (p t : ℕ) : Submodule R (LangFrobE2Alg R) where
  carrier := {x | ∀ m ∈ x.support, baseDeg m = p ∧ fiberDeg m = t}
  zero_mem' m hm := by simp [support_zero] at hm
  add_mem' {a b} ha hb m hm :=
    (Finset.mem_union.mp (support_add hm)).elim (ha m) (hb m)
  smul_mem' _ {_} ha m hm := ha m (support_smul hm)

theorem mem_totalGrading_iff {n : ℤ} {x : LangFrobE2Alg R} :
    x ∈ totalGrading R n ↔ ∀ m ∈ x.support, (totalDeg m : ℤ) = n := by exact Iff.rfl
theorem mem_bidegPiece_iff {p t : ℕ} {x : LangFrobE2Alg R} :
    x ∈ bidegPiece R p t ↔ ∀ m ∈ x.support, baseDeg m = p ∧ fiberDeg m = t := by exact Iff.rfl

theorem mem_totalGrading_monom (α : ℕ+ →₀ ℕ) (I : Finset ℕ+) {n : ℤ}
    (h : (totalDeg (α, I) : ℤ) = n) : monom R α I ∈ totalGrading R n := fun m hm ↦ by
  rw [Finset.mem_singleton.mp (support_monom_subset α I hm), h]

theorem mem_bidegPiece_monom (α : ℕ+ →₀ ℕ) (I : Finset ℕ+) :
    monom R α I ∈ bidegPiece R (baseDeg (α, I)) (fiberDeg (α, I)) := fun m hm ↦ by
  rw [Finset.mem_singleton.mp (support_monom_subset α I hm)]
  exact ⟨rfl, rfl⟩

theorem cGen_mem_totalGrading (k : ℕ+) : cGen R k ∈ totalGrading R (2 * (k : ℕ) : ℤ) :=
  mem_totalGrading_monom _ _ (by simp [totalDeg, baseDeg, fiberDeg])
theorem eGen_mem_totalGrading (k : ℕ+) : eGen R k ∈ totalGrading R ((2 * (k : ℕ) - 1 : ℕ) : ℤ) :=
  mem_totalGrading_monom _ _ (by simp [totalDeg, baseDeg, fiberDeg])
theorem cGen_mem_bidegPiece (k : ℕ+) : cGen R k ∈ bidegPiece R (2 * (k : ℕ)) 0 := by
  simpa [cGen, baseDeg, fiberDeg] using mem_bidegPiece_monom (R := R) (Finsupp.single k 1) ∅
theorem eGen_mem_bidegPiece (k : ℕ+) : eGen R k ∈ bidegPiece R 0 (2 * (k : ℕ) - 1) := by
  simpa [eGen, baseDeg, fiberDeg] using mem_bidegPiece_monom (R := R) 0 {k}

theorem sum_monom_eq (x : LangFrobE2Alg R) :
    ∑ m ∈ x.support, x.coeff m • monom R m.1 m.2 = x := by
  apply LangFrobE2Alg.ext
  have hsum : (∑ m ∈ x.support, x.coeff m • monom R m.1 m.2).toFinsupp =
      ∑ m ∈ x.toFinsupp.support, x.toFinsupp m • Finsupp.single m (1 : R) := by
    change toFinsuppEquiv (∑ m ∈ x.support, x.coeff m • monom R m.1 m.2) = _
    rw [map_sum]
    simp [toFinsuppEquiv, coeff, support, monom]
  rw [hsum]
  simpa [Finsupp.sum, Finsupp.smul_single] using Finsupp.sum_single x.toFinsupp

instance instSetLikeGradedOneTotalGrading : SetLike.GradedOne (totalGrading R) where
  one_mem := by
    rw [one_def]
    exact mem_totalGrading_monom 0 ∅ (by simp [totalDeg])

instance instSetLikeGradedMulTotalGrading : SetLike.GradedMul (totalGrading R) where
  mul_mem {i j a b} ha hb := by
    classical
    rw [← sum_monom_eq a, ← sum_monom_eq b, Finset.sum_mul]
    refine Submodule.sum_mem _ fun m₁ hm₁ ↦ ?_
    rw [Finset.mul_sum]
    refine Submodule.sum_mem _ fun m₂ hm₂ ↦ ?_
    rw [smul_mul_smul_comm, monom_mul_monom]
    by_cases hd : Disjoint m₁.2 m₂.2
    · simp only [hd, ↓reduceIte]
      refine Submodule.smul_mem _ _ (units_zsmul_mem _ ?_)
      exact mem_totalGrading_monom _ _ (by rw [totalDeg_mul hd, Nat.cast_add, ha m₁ hm₁, hb m₂ hm₂])
    · simp only [hd, ↓reduceIte, smul_zero]
      exact zero_mem _

variable (R) in
/-- Direct-sum decomposition of an element of `LangFrobE2Alg R` into homogeneous pieces. -/
def decomposeTotal (x : LangFrobE2Alg R) :
    ⨁ n : ℤ, totalGrading R n := by
  classical
  exact ∑ m ∈ x.support,
    DirectSum.of (fun n : ℤ ↦ totalGrading R n) (totalDeg m : ℤ)
      ⟨x.coeff m • monom R m.1 m.2, Submodule.smul_mem _ _ (mem_totalGrading_monom m.1 m.2 rfl)⟩

instance instGradedAlgebraTotalGrading : GradedAlgebra (totalGrading R) where
  one_mem := SetLike.GradedOne.one_mem
  mul_mem := SetLike.GradedMul.mul_mem
  decompose' := decomposeTotal R
  left_inv x := by
    classical
    simp only [decomposeTotal, map_sum, DirectSum.coeAddMonoidHom_of]
    exact sum_monom_eq x
  right_inv y := by
    classical
    induction y using DirectSum.induction_on with
    | zero => simp [decomposeTotal]
    | of i z =>
      simp only [DirectSum.coeAddMonoidHom_of, decomposeTotal]
      rw [← Finset.sum_attach (z : LangFrobE2Alg R).support]
      have hterm : ∀ m ∈ (z : LangFrobE2Alg R).support.attach,
          DirectSum.of (fun n : ℤ ↦ totalGrading R n) (totalDeg m.1 : ℤ)
            ⟨(z : LangFrobE2Alg R).coeff m.1 • monom R m.1.1 m.1.2,
              Submodule.smul_mem _ _ (mem_totalGrading_monom m.1.1 m.1.2 rfl)⟩ =
          DirectSum.of (fun n : ℤ ↦ totalGrading R n) i
            ⟨(z : LangFrobE2Alg R).coeff m.1 • monom R m.1.1 m.1.2,
              Submodule.smul_mem _ _ (mem_totalGrading_monom m.1.1 m.1.2 (z.2 m.1 m.2))⟩ := by
        intro m _
        have hof : ∀ {a b : ℤ} (_ : a = b) (x : LangFrobE2Alg R)
            (ha : x ∈ totalGrading R a) (hb : x ∈ totalGrading R b),
            DirectSum.of (fun n : ℤ ↦ totalGrading R n) a ⟨x, ha⟩ =
              DirectSum.of (fun n : ℤ ↦ totalGrading R n) b ⟨x, hb⟩ := by
          rintro a _ rfl _ _ _
          rfl
        exact hof (z.2 m.1 m.2) _ _ _
      rw [Finset.sum_congr rfl hterm, ← map_sum]
      congr 1
      apply Subtype.ext
      simp only [Submodule.coe_sum]
      rw [Finset.sum_attach (f := fun m ↦ (z : LangFrobE2Alg R).coeff m • monom R m.1 m.2)]
      exact sum_monom_eq (z : LangFrobE2Alg R)
    | add y₁ y₂ h₁ h₂ =>
      simp only [map_add]
      have hadd : ∀ a b : LangFrobE2Alg R,
          decomposeTotal R (a + b) = decomposeTotal R a + decomposeTotal R b := fun a b ↦ by
        have hpart : ∀ c : LangFrobE2Alg R, ∀ s : Finset LangFrobMonom, c.support ⊆ s →
            decomposeTotal R c = ∑ m ∈ s,
              DirectSum.of (fun n : ℤ ↦ totalGrading R n) (totalDeg m : ℤ)
                ⟨c.coeff m • monom R m.1 m.2,
                  Submodule.smul_mem _ _ (mem_totalGrading_monom m.1 m.2 rfl)⟩ := fun c s hs ↦
          Finset.sum_subset hs fun m _ hm ↦ by
            have hc0 : c.coeff m = 0 := not_not.mp (mt mem_support_iff.mpr hm)
            have h0 : (⟨c.coeff m • monom R m.1 m.2,
                Submodule.smul_mem _ _ (mem_totalGrading_monom m.1 m.2 rfl)⟩ :
                totalGrading R (totalDeg m : ℤ)) = 0 := Subtype.ext (by simp [hc0])
            rw [h0, map_zero]
        let s := a.support ∪ b.support
        rw [hpart (a + b) s support_add, hpart a s Finset.subset_union_left,
          hpart b s Finset.subset_union_right, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [← map_add]
        congr 1
        apply Subtype.ext
        simp [add_smul]
      rw [hadd, h₁, h₂]

/-! ### 4. Adams–Frobenius Action and Koszul / Eilenberg–Moore Differential -/

variable (R) in
/-- **Adams–Frobenius endomorphism** `ψ^q : LangFrobE2Alg R →ₐ[R] LangFrobE2Alg R` acting by
`c_k ↦ q^k c_k` and `e_k ↦ e_k` (`\label{def:ped-diff}`). -/
def langFrobAdamsEnd (q : ℕ) :
    LangFrobE2Alg R →ₐ[R] LangFrobE2Alg R :=
  algHomOfLinear
    ((monomBasis R).constr R fun m ↦
      (m.1.prod fun k e ↦ ((q : R) ^ (k : ℕ)) ^ e) • monom R m.1 m.2)
    (by simp [one_def])
    fun m₁ m₂ ↦ by
      classical
      rw [monom_mul_monom]
      simp only [monomBasis_constr_monom, smul_mul_smul_comm, monom_mul_monom]
      by_cases h : Disjoint m₁.2 m₂.2
      · simp only [h, ↓reduceIte, map_zsmul_unit, monomBasis_constr_monom]
        rw [smul_comm (extSign m₁.2 m₂.2)]
        congr 2
        exact Finsupp.prod_add_index' (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _)
      · simp only [h, ↓reduceIte, map_zero, smul_zero]

@[simp] theorem langFrobAdamsEnd_cGen (q : ℕ) (k : ℕ+) :
    langFrobAdamsEnd R q (cGen R k) = ((q : R) ^ (k : ℕ)) • cGen R k := by
  simp [langFrobAdamsEnd, cGen, Finsupp.prod_single_index]

@[simp] theorem langFrobAdamsEnd_eGen (q : ℕ) (k : ℕ+) :
    langFrobAdamsEnd R q (eGen R k) = eGen R k := by
  simp [langFrobAdamsEnd, eGen]

/-- Weighted Koszul differential `d_w : LangFrobE2Alg R →ₗ[R] LangFrobE2Alg R` sending
`c_k ↦ 0` and `e_k ↦ w(k) • c_k` (`\label{def:ped-diff}`). -/
def diffWith (w : ℕ+ → R) : LangFrobE2Alg R →ₗ[R] LangFrobE2Alg R :=
  (monomBasis R).constr R fun m ↦
    ∑ k ∈ m.2, extPosSign m.2 k • w k • monom R (m.1 + Finsupp.single k 1) (m.2.erase k)

variable (R) in
/-- **Quillen's Eilenberg–Moore / Serre differential** `d_q` on `LangFrobE2Alg R` with
`d_q(c_k) = 0` and `d_q(e_k) = (q^k - 1) c_k = adamsOrder q k • c_k` (`\label{def:ped-diff}`). -/
abbrev langFrobDiff (q : ℕ) : LangFrobE2Alg R →ₗ[R] LangFrobE2Alg R :=
  diffWith fun k ↦ ((adamsOrder q (k : ℕ) : ℕ) : R)

theorem diffWith_monom (w : ℕ+ → R) (α : ℕ+ →₀ ℕ) (I : Finset ℕ+) :
    diffWith w (monom R α I) =
      ∑ k ∈ I, extPosSign I k • w k • monom R (α + Finsupp.single k 1) (I.erase k) :=
  monomBasis_constr_monom _ α I

@[simp] theorem diffWith_cGen (w : ℕ+ → R) (k : ℕ+) : diffWith w (cGen R k) = 0 := by
  rw [cGen, diffWith_monom]
  simp

@[simp] theorem diffWith_eGen (w : ℕ+ → R) (k : ℕ+) :
    diffWith w (eGen R k) = w k • cGen R k := by
  rw [eGen, diffWith_monom]
  simp [extPosSign, extPos, cGen, Finset.filter_singleton]

theorem langFrobDiff_cGen (q : ℕ) (k : ℕ+) : langFrobDiff R q (cGen R k) = 0 :=
  diffWith_cGen _ k

theorem langFrobDiff_eGen (q : ℕ) (k : ℕ+) :
    langFrobDiff R q (eGen R k) = ((adamsOrder q (k : ℕ) : ℕ) : R) • cGen R k :=
  diffWith_eGen _ k

/-- For `2 ≤ q`, `langFrobDiff R q (e_k) = ((q : R)^k - 1) • c_k` (`\label{def:ped-diff}`). -/
theorem langFrobDiff_eGen_eq_pow_sub_one {q : ℕ} (hq : 2 ≤ q) (k : ℕ+) :
    langFrobDiff R q (eGen R k) = ((q : R) ^ (k : ℕ) - 1) • cGen R k := by
  rw [langFrobDiff_eGen]
  have hnat : adamsOrder q (k : ℕ) + 1 = q ^ (k : ℕ) := (one_le_adamsOrder hq k.pos).2.2
  have hadd : ((adamsOrder q (k : ℕ) : ℕ) : R) + 1 = (q : R) ^ (k : ℕ) := by
    have := congrArg (Nat.cast (R := R)) hnat
    simpa [Nat.cast_add, Nat.cast_pow] using this
  rw [← hadd, add_sub_cancel_right]

private lemma totalDeg_diff_step (α : ℕ+ →₀ ℕ) {I : Finset ℕ+} {k : ℕ+} (hk : k ∈ I) :
    totalDeg (α + Finsupp.single k 1, I.erase k) = totalDeg (α, I) + 1 := by
  have hb : baseDeg (α + Finsupp.single k 1, I.erase k) = baseDeg (α, I) + 2 * (k : ℕ) := by
    rw [baseDeg_add α (Finsupp.single k 1) (I.erase k) I]
    simp [baseDeg]
  have hf : fiberDeg (α + Finsupp.single k 1, I.erase k) + (2 * (k : ℕ) - 1) = fiberDeg (α, I) := by
    change (I.erase k).sum (fun j ↦ 2 * (j : ℕ) - 1) + (2 * (k : ℕ) - 1) =
      I.sum (fun j ↦ 2 * (j : ℕ) - 1)
    rw [add_comm]
    exact Finset.add_sum_erase I (fun j ↦ 2 * (j : ℕ) - 1) hk
  have hkpos : 1 ≤ (k : ℕ) := k.pos
  unfold totalDeg
  omega

private lemma diffWith_sq_zero_monom (w : ℕ+ → R) (m : LangFrobMonom) :
    diffWith w (diffWith w (monom R m.1 m.2)) = 0 := by
  classical
  rw [diffWith_monom, map_sum]
  simp only [map_zsmul_unit, map_smul, diffWith_monom, Finset.smul_sum]
  let term : ℕ+ → ℕ+ → LangFrobE2Alg R := fun k j ↦
    extPosSign m.2 k • w k • extPosSign (m.2.erase k) j • w j •
      monom R (m.1 + Finsupp.single k 1 + Finsupp.single j 1) ((m.2.erase k).erase j)
  let P : Finset (ℕ+ × ℕ+) := m.2.offDiag
  have hEqSum : ∑ k ∈ m.2, ∑ j ∈ m.2.erase k, term k j = ∑ p ∈ P, term p.1 p.2 := by
    rw [Finset.sum_sigma']
    refine Finset.sum_bij (fun s _ ↦ (s.1, s.2))
      (fun s hs ↦ by
        simp only [Finset.mem_sigma, Finset.mem_erase] at hs
        exact Finset.mem_offDiag.mpr ⟨hs.1, hs.2.2, hs.2.1.symm⟩)
      (fun _ _ _ _ h ↦ Sigma.ext (congrArg Prod.fst h) (heq_of_eq (congrArg Prod.snd h)))
      (fun p hp ↦ by
        rw [Finset.mem_offDiag] at hp
        exact ⟨⟨p.1, p.2⟩,
          Finset.mem_sigma.mpr ⟨hp.1, Finset.mem_erase.mpr ⟨hp.2.2.symm, hp.2.1⟩⟩, rfl⟩)
      (fun _ _ ↦ rfl)
  change ∑ k ∈ m.2, ∑ j ∈ m.2.erase k, term k j = 0
  rw [hEqSum]
  have hsplit : P = P.filter (fun p ↦ p.1 < p.2) ∪ P.filter (fun p ↦ p.2 < p.1) := by
    ext p
    simp only [Finset.mem_union, Finset.mem_filter, P, Finset.mem_offDiag]
    exact ⟨fun hp ↦ (lt_or_gt_of_ne hp.2.2).elim (fun h ↦ Or.inl ⟨hp, h⟩) (fun h ↦ Or.inr ⟨hp, h⟩),
      fun hp ↦ hp.elim And.left And.left⟩
  have hdisj : Disjoint (P.filter fun p ↦ p.1 < p.2) (P.filter fun p ↦ p.2 < p.1) :=
    Finset.disjoint_left.2 fun p h1 h2 ↦
      lt_asymm (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
  have hswap : ∑ p ∈ P.filter (fun p ↦ p.2 < p.1), term p.1 p.2 =
      ∑ p ∈ P.filter (fun p ↦ p.1 < p.2), term p.2 p.1 := by
    refine Finset.sum_bij (fun p _ ↦ (p.2, p.1))
      (fun p hp ↦ by
        simp only [Finset.mem_filter, P, Finset.mem_offDiag] at hp ⊢
        exact ⟨⟨hp.1.2.1, hp.1.1, hp.1.2.2.symm⟩, hp.2⟩)
      (fun _ _ _ _ h ↦ Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))
      (fun q hq ↦ by
        simp only [Finset.mem_filter, P, Finset.mem_offDiag] at hq ⊢
        exact ⟨(q.2, q.1), ⟨⟨hq.1.2.1, hq.1.1, hq.1.2.2.symm⟩, hq.2⟩, rfl⟩)
      (fun _ _ ↦ rfl)
  rw [hsplit, Finset.sum_union hdisj, hswap, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun p hp ↦ ?_
  simp only [Finset.mem_filter, P, Finset.mem_offDiag] at hp
  have hpos1 := extPos_erase_of_lt hp.1.1 hp.2
  have hpos2 := extPos_erase_of_gt (I := m.2) hp.2
  have hsign : extPosSign m.2 p.2 * extPosSign (m.2.erase p.2) p.1 =
      -(extPosSign m.2 p.1 * extPosSign (m.2.erase p.1) p.2) := by
    simp only [extPosSign, ← Int.negOnePow_add, ← Nat.cast_add, hpos2]
    have heq : ((extPos m.2 p.2 + extPos m.2 p.1 : ℕ) : ℤ) =
        ((extPos m.2 p.1 + extPos (m.2.erase p.1) p.2 : ℕ) : ℤ) + 1 := by omega
    rw [heq, Int.negOnePow_succ]
  dsimp only [term]
  rw [add_right_comm m.1 (Finsupp.single p.2 1), Finset.erase_right_comm,
    smul_comm (w p.1), smul_comm (w p.2), smul_smul (extPosSign m.2 p.1),
    smul_smul (extPosSign m.2 p.2), smul_smul (w p.1), smul_smul (w p.2),
    mul_comm (w p.2) (w p.1), hsign, neg_units_zsmul, add_neg_cancel]

private lemma diffWith_leibniz_monom (w : ℕ+ → R) (m₁ m₂ : LangFrobMonom) :
    diffWith w (monom R m₁.1 m₁.2 * monom R m₂.1 m₂.2) =
      diffWith w (monom R m₁.1 m₁.2) * monom R m₂.1 m₂.2 +
        (totalDeg m₁ : ℤ).negOnePow • (monom R m₁.1 m₁.2 * diffWith w (monom R m₂.1 m₂.2)) := by
  classical
  rw [totalDeg_mod_two, monom_mul_monom, diffWith_monom, diffWith_monom, Finset.sum_mul,
    Finset.mul_sum, Finset.smul_sum]
  by_cases hdisj : Disjoint m₁.2 m₂.2
  · simp only [hdisj, ↓reduceIte, map_zsmul_unit, diffWith_monom, Finset.sum_union hdisj,
      smul_add, Finset.smul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk2 : k ∉ m₂.2 := Finset.disjoint_left.mp hdisj hk
      have hdisj' : Disjoint (m₁.2.erase k) m₂.2 := hdisj.mono_left (Finset.erase_subset k m₁.2)
      rw [smul_mul_assoc, smul_mul_assoc, monom_mul_monom]
      simp only [hdisj', ↓reduceIte]
      have heu : m₁.2.erase k ∪ m₂.2 = (m₁.2 ∪ m₂.2).erase k := by
        ext x
        by_cases hx : x = k <;> simp [hx, hk2]
      rw [heu, add_right_comm, smul_comm (w k), smul_smul, smul_smul]
      congr 1
      have hinv : extInv m₁.2 m₂.2 = extInv (m₁.2.erase k) m₂.2 + extPos m₂.2 k := by
        have hd : m₁.2 = {k} ∪ m₁.2.erase k := by
          rw [Finset.singleton_union, Finset.insert_erase hk]
        conv_lhs => rw [hd]
        rw [extInv_union_left (Finset.disjoint_singleton_left.mpr (Finset.notMem_erase k m₁.2)),
          extInv_singleton_left, add_comm]
      simp only [extSign, extPosSign, ← Int.negOnePow_add, ← Nat.cast_add, hinv,
        extPos_union hdisj]
      have hev : ((extInv (m₁.2.erase k) m₂.2 + extPos m₂.2 k +
          (extPos m₁.2 k + extPos m₂.2 k) : ℕ) : ℤ) =
          ((extPos m₁.2 k + extInv (m₁.2.erase k) m₂.2 : ℕ) : ℤ) + 2 * (extPos m₂.2 k : ℤ) := by
        omega
      rw [hev, Int.negOnePow_add, Int.negOnePow_even (2 * (extPos m₂.2 k : ℤ))
        ⟨(extPos m₂.2 k : ℤ), by ring⟩, mul_one]
    · refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk1 : k ∉ m₁.2 := Finset.disjoint_right.mp hdisj hk
      have hdisj' : Disjoint m₁.2 (m₂.2.erase k) := hdisj.mono_right (Finset.erase_subset k m₂.2)
      rw [mul_smul_comm, mul_smul_comm, monom_mul_monom]
      simp only [hdisj', ↓reduceIte]
      have hue : m₁.2 ∪ m₂.2.erase k = (m₁.2 ∪ m₂.2).erase k := by
        ext x
        by_cases hx : x = k <;> simp [hx, hk1]
      rw [hue, add_assoc, smul_comm (w k), smul_smul, smul_smul, smul_smul]
      congr 1
      have hinv : extInv m₁.2 m₂.2 =
          extInv m₁.2 (m₂.2.erase k) + (m₁.2.filter (k < ·)).card := by
        have hd : m₂.2 = {k} ∪ m₂.2.erase k := by
          rw [Finset.singleton_union, Finset.insert_erase hk]
        conv_lhs => rw [hd]
        rw [extInv_union_right m₁.2
          (Finset.disjoint_singleton_left.mpr (Finset.notMem_erase k m₂.2)),
          extInv_singleton_right, add_comm]
      have hcard := extPos_add_gt_card hk1
      simp only [extSign, extPosSign, ← Int.negOnePow_add, ← Nat.cast_add, hinv,
        extPos_union hdisj]
      congr 1
      omega
  · simp only [hdisj, ↓reduceIte, map_zero]
    obtain ⟨k₀, hk₀1, hk₀2⟩ := Finset.not_disjoint_iff.mp hdisj
    by_cases huniq : ∀ j, j ∈ m₁.2 → j ∈ m₂.2 → j = k₀
    · have hsum1 : ∀ k ∈ m₁.2, k ≠ k₀ →
          (extPosSign m₁.2 k • w k • monom R (m₁.1 + Finsupp.single k 1) (m₁.2.erase k)) *
            monom R m₂.1 m₂.2 = 0 := fun k _ hne ↦ by
        have hnd : ¬ Disjoint (m₁.2.erase k) m₂.2 :=
          Finset.not_disjoint_iff.mpr ⟨k₀, Finset.mem_erase.mpr ⟨hne.symm, hk₀1⟩, hk₀2⟩
        rw [smul_mul_assoc, smul_mul_assoc, monom_mul_monom]
        simp [hnd]
      have hsum2 : ∀ k ∈ m₂.2, k ≠ k₀ →
          (m₁.2.card : ℤ).negOnePow •
            (monom R m₁.1 m₁.2 *
              (extPosSign m₂.2 k • w k • monom R (m₂.1 + Finsupp.single k 1) (m₂.2.erase k))) =
            0 := fun k _ hne ↦ by
        have hnd : ¬ Disjoint m₁.2 (m₂.2.erase k) :=
          Finset.not_disjoint_iff.mpr ⟨k₀, hk₀1, Finset.mem_erase.mpr ⟨hne.symm, hk₀2⟩⟩
        rw [mul_smul_comm, mul_smul_comm, monom_mul_monom]
        simp [hnd]
      rw [Finset.sum_eq_single k₀ hsum1 (fun h ↦ (h hk₀1).elim),
        Finset.sum_eq_single k₀ hsum2 (fun h ↦ (h hk₀2).elim)]
      have hd1 : Disjoint (m₁.2.erase k₀) m₂.2 := Finset.disjoint_left.mpr fun j hj1 hj2 ↦
        (Finset.mem_erase.mp hj1).1 (huniq j (Finset.mem_erase.mp hj1).2 hj2)
      have hd2 : Disjoint m₁.2 (m₂.2.erase k₀) := Finset.disjoint_right.mpr fun j hj2 hj1 ↦
        (Finset.mem_erase.mp hj2).1 (huniq j hj1 (Finset.mem_erase.mp hj2).2)
      have hunion : m₁.2.erase k₀ ∪ m₂.2 = m₁.2 ∪ m₂.2.erase k₀ := by
        ext j
        by_cases hj : j = k₀
        · subst hj
          simp [hk₀1, hk₀2]
        · simp [hj]
      rw [smul_mul_assoc, smul_mul_assoc, mul_smul_comm, mul_smul_comm, monom_mul_monom,
        monom_mul_monom]
      simp only [hd1, hd2, ↓reduceIte]
      rw [hunion, add_right_comm m₁.1 (Finsupp.single k₀ 1), add_assoc m₁.1 m₂.1,
        smul_comm (w k₀), smul_comm (w k₀), smul_smul (extPosSign m₁.2 k₀),
        smul_smul (extPosSign m₂.2 k₀), smul_smul ((m₁.2.card : ℤ).negOnePow)]
      have hsign : (m₁.2.card : ℤ).negOnePow * (extPosSign m₂.2 k₀ * extSign m₁.2 (m₂.2.erase k₀)) =
          -(extPosSign m₁.2 k₀ * extSign (m₁.2.erase k₀) m₂.2) := by
        have hI1 : m₁.2 = {k₀} ∪ m₁.2.erase k₀ := by
          rw [Finset.singleton_union, Finset.insert_erase hk₀1]
        have hI2 : m₂.2 = {k₀} ∪ m₂.2.erase k₀ := by
          rw [Finset.singleton_union, Finset.insert_erase hk₀2]
        have hinv1 : extInv (m₁.2.erase k₀) m₂.2 =
            ((m₁.2.erase k₀).filter (k₀ < ·)).card + extInv (m₁.2.erase k₀) (m₂.2.erase k₀) := by
          conv_lhs => rw [hI2]
          rw [extInv_union_right _ (Finset.disjoint_singleton_left.mpr (Finset.notMem_erase _ _)),
            extInv_singleton_right]
        have hinv2 : extInv m₁.2 (m₂.2.erase k₀) =
            extPos (m₂.2.erase k₀) k₀ + extInv (m₁.2.erase k₀) (m₂.2.erase k₀) := by
          conv_lhs => rw [hI1]
          rw [extInv_union_left (Finset.disjoint_singleton_left.mpr (Finset.notMem_erase _ _)),
            extInv_singleton_left]
        have hcard1 : m₁.2.card = 1 + extPos m₁.2 k₀ + ((m₁.2.erase k₀).filter (k₀ < ·)).card := by
          have hc := extPos_add_gt_card (I := m₁.2.erase k₀) (k := k₀) (Finset.notMem_erase _ _)
          rw [extPos_erase_self] at hc
          have he := Finset.card_erase_add_one hk₀1
          omega
        simp only [extSign, extPosSign, ← Int.negOnePow_add, ← Nat.cast_add, hinv1, hinv2, hcard1,
          extPos_erase_self]
        have heq : ((1 + extPos m₁.2 k₀ + ((m₁.2.erase k₀).filter (k₀ < ·)).card +
            (extPos m₂.2 k₀ + (extPos m₂.2 k₀ + extInv (m₁.2.erase k₀) (m₂.2.erase k₀))) : ℕ) : ℤ) =
            ((extPos m₁.2 k₀ + (((m₁.2.erase k₀).filter (k₀ < ·)).card +
              extInv (m₁.2.erase k₀) (m₂.2.erase k₀)) : ℕ) : ℤ) +
              (2 * (extPos m₂.2 k₀ : ℤ) + 1) := by omega
        rw [heq, Int.negOnePow_add, Int.negOnePow_add,
          Int.negOnePow_even (2 * (extPos m₂.2 k₀ : ℤ)) ⟨(extPos m₂.2 k₀ : ℤ), by ring⟩, one_mul]
        simp
      rw [hsign, neg_units_zsmul, add_neg_cancel]
    · push Not at huniq
      obtain ⟨k₁, hk₁1, hk₁2, hne⟩ := huniq
      have h1 : ∑ k ∈ m₁.2,
          (extPosSign m₁.2 k • w k • monom R (m₁.1 + Finsupp.single k 1) (m₁.2.erase k)) *
            monom R m₂.1 m₂.2 = 0 := Finset.sum_eq_zero fun k _ ↦ by
        have hnd : ¬ Disjoint (m₁.2.erase k) m₂.2 := by
          rw [Finset.not_disjoint_iff]
          by_cases hk : k = k₀
          · exact ⟨k₁, Finset.mem_erase.mpr ⟨hk ▸ hne, hk₁1⟩, hk₁2⟩
          · exact ⟨k₀, Finset.mem_erase.mpr ⟨Ne.symm hk, hk₀1⟩, hk₀2⟩
        rw [smul_mul_assoc, smul_mul_assoc, monom_mul_monom]
        simp [hnd]
      have h2 : ∑ k ∈ m₂.2, (m₁.2.card : ℤ).negOnePow •
          (monom R m₁.1 m₁.2 *
            (extPosSign m₂.2 k • w k • monom R (m₂.1 + Finsupp.single k 1) (m₂.2.erase k))) =
          0 := Finset.sum_eq_zero fun k _ ↦ by
        have hnd : ¬ Disjoint m₁.2 (m₂.2.erase k) := by
          rw [Finset.not_disjoint_iff]
          by_cases hk : k = k₀
          · exact ⟨k₁, hk₁1, Finset.mem_erase.mpr ⟨hk ▸ hne, hk₁2⟩⟩
          · exact ⟨k₀, hk₀1, Finset.mem_erase.mpr ⟨Ne.symm hk, hk₀2⟩⟩
        rw [mul_smul_comm, mul_smul_comm, monom_mul_monom]
        simp [hnd]
      rw [h1, h2, add_zero]

/-- **DG Algebra Structure for `diffWith w`** (`\label{thm:ped-dga}`). -/
theorem isDGAlgebra_diffWith (w : ℕ+ → R) :
    TauCeti.IsDGAlgebra (totalGrading R) (diffWith w) where
  map_mem {p x} hx := by
    classical
    rw [← sum_monom_eq x, map_sum]
    refine Submodule.sum_mem _ fun m hm ↦ ?_
    rw [map_smul, diffWith_monom]
    refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun k hk ↦
      units_zsmul_mem _ (Submodule.smul_mem _ _ (mem_totalGrading_monom _ _ ?_)))
    rw [totalDeg_diff_step m.1 hk, Nat.cast_add, Nat.cast_one, hx m hm]
  sq_zero x :=
    LinearMap.congr_fun ((monomBasis R).ext fun m ↦ diffWith_sq_zero_monom w m :
      diffWith w ∘ₗ diffWith w = 0) x
  leibniz {p a} ha b := by
    classical
    conv_lhs => rw [← sum_monom_eq a, Finset.sum_mul, map_sum]
    conv_rhs =>
      rw [← sum_monom_eq a, map_sum, Finset.sum_mul, Finset.sum_mul, Finset.smul_sum,
        ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m₁ hm₁ ↦ ?_
    conv_lhs => rw [← sum_monom_eq b, Finset.mul_sum, map_sum]
    conv_rhs =>
      rw [← sum_monom_eq b, Finset.mul_sum, map_sum, Finset.mul_sum, Finset.smul_sum,
        ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m₂ _ ↦ ?_
    rw [smul_mul_smul_comm, map_smul, diffWith_leibniz_monom w m₁ m₂, ha m₁ hm₁,
      map_smul, map_smul, smul_mul_smul_comm, smul_mul_smul_comm, smul_add,
      smul_comm p.negOnePow (a.coeff m₁ * b.coeff m₂)]

variable (R) in
/-- **Quillen's Eilenberg–Moore / Serre DGA**: `(LangFrobE2Alg R, langFrobDiff R q)` is a
differential graded `R`-algebra (`\label{thm:ped-dga}`). -/
theorem isDGAlgebra_langFrobDiff (q : ℕ) :
    TauCeti.IsDGAlgebra (totalGrading R) (langFrobDiff R q) :=
  isDGAlgebra_diffWith _

end LangFrobE2Alg

end PaperLib.Algebra.KTheory.QuillenFiniteField.PolyExteriorDga
