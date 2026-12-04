module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.GroupTheory.Perm.Sign
public import Mathlib.LinearAlgebra.Trace

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Factorial.SuperFactorial
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Twisted Spinor Dirac Kernels, Parthasarathy Positivity, and the Covering Index for U(p, q)

Algebraic, Clifford-spinor, and covering-index foundations for the discrete series of U(p, q) over
U(p, q) / (U(p) x U(q)), following R. Parthasarathy (1972), Ann. of Math. (2) 96, 1-30, Theorem 1,
and M. Atiyah and W. Schmid (1977), Invent. Math. 42, 1-62, Theorem 4.1 and Section 5.
-/

@[expose] public section

open Finset
open Nat (choose)

namespace RepresentationTheory.RealReductive.DiracIndexKernel
/-! ### Part 1: Compact-Cartan root and weight geometry of U(p, q) -/
/-- Boolean indicator selecting the first p compact U(p) coordinates in Fin (p + q). -/
def isCompactCoord (p : ℕ) {q : ℕ} (i : Fin (p + q)) : Bool := decide (i.val < p)
/-- Left block inclusion lands in the U(p) compact coordinate block. -/
@[scoped simp] theorem isCompactCoord_castAdd (p q : ℕ) (a : Fin p) :
    isCompactCoord p (Fin.castAdd q a) = true := by simp [isCompactCoord, a.isLt]
/-- Full root set of gl(p + q, C), indexed by off-diagonal pairs in Fin (p + q). -/
def allRoots (p q : ℕ) : Finset (Fin (p + q) × Fin (p + q)) := univ.filter (fun α => α.1 ≠ α.2)
/-- Compact roots of u(p, q): off-diagonal pairs inside the same U(p) or U(q) block. -/
def compactRoots (p q : ℕ) : Finset (Fin (p + q) × Fin (p + q)) :=
  (allRoots p q).filter (fun α => isCompactCoord p α.1 = isCompactCoord p α.2)
/-- Noncompact roots of u(p, q): off-diagonal pairs crossing between U(p) and U(q) blocks. -/
def noncompactRoots (p q : ℕ) : Finset (Fin (p + q) × Fin (p + q)) :=
  (allRoots p q).filter (fun α => isCompactCoord p α.1 ≠ isCompactCoord p α.2)
/-- Compact and noncompact roots partition the full root set of gl(p + q, C). -/
theorem compactRoots_partition (p q : ℕ) :
    Disjoint (compactRoots p q) (noncompactRoots p q) ∧
      compactRoots p q ∪ noncompactRoots p q = allRoots p q :=
  ⟨disjoint_left.mpr fun _ hc hn => (mem_filter.mp hn).2 (mem_filter.mp hc).2,
   Finset.ext fun α => (Classical.em (isCompactCoord p α.1 = isCompactCoord p α.2)).elim
     (by simp [compactRoots, noncompactRoots, ·]) (by simp [compactRoots, noncompactRoots, ·])⟩
/-- Standard positive compact roots i < j inside U(p) x U(q). -/
def posCompactRoots (p q : ℕ) : Finset (Fin (p + q) × Fin (p + q)) :=
  (compactRoots p q).filter (fun α => α.1 < α.2)
/-- Standard holomorphic positive noncompact roots across U(p) and U(q). -/
def stdNoncompactRoots (p q : ℕ) : Finset (Fin (p + q) × Fin (p + q)) :=
  (noncompactRoots p q).filter (fun α => α.1 < α.2)
/-- Standard total positive roots i < j of gl(p + q, C). -/
def posStdRoots (p q : ℕ) : Finset (Fin (p + q) × Fin (p + q)) :=
  (allRoots p q).filter (fun α => α.1 < α.2)
/-- Standard positive roots split disjointly into positive compact and noncompact roots. -/
theorem posStdRoots_partition (p q : ℕ) :
    Disjoint (posCompactRoots p q) (stdNoncompactRoots p q) ∧
      posStdRoots p q = posCompactRoots p q ∪ stdNoncompactRoots p q :=
  ⟨Disjoint.mono (filter_subset _ _) (filter_subset _ _) (compactRoots_partition p q).1,
   Finset.ext fun α => (Classical.em (isCompactCoord p α.1 = isCompactCoord p α.2)).elim
     (by simp [posStdRoots, posCompactRoots, stdNoncompactRoots, compactRoots, noncompactRoots, ·])
     (by simp [posStdRoots, posCompactRoots, stdNoncompactRoots, compactRoots, noncompactRoots, ·])⟩
private theorem stdNoncompactImage (p q : ℕ) :
    stdNoncompactRoots p q =
      univ.image (fun ab : Fin p × Fin q => (Fin.castAdd q ab.1, Fin.natAdd p ab.2)) ∧
    Function.Injective (fun ab : Fin p × Fin q => (Fin.castAdd q ab.1, Fin.natAdd p ab.2)) := by
  refine ⟨Finset.ext fun ⟨i, j⟩ => ?_, fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h => ?_⟩
  · simp only [stdNoncompactRoots, noncompactRoots, allRoots, mem_filter, mem_univ, true_and,
      mem_image, Prod.mk.injEq]
    simp only [isCompactCoord]
    constructor
    · rintro ⟨⟨_, hdiff⟩, hij⟩
      have hi : i.val < p := by
        by_contra hge
        have hijv : i.val < j.val := hij
        exact hdiff (by simp [hge, show ¬ j.val < p by omega])
      have hj : ¬ j.val < p := fun hjlt => hdiff (by simp [hi, hjlt])
      refine ⟨(⟨i.val, hi⟩, ⟨j.val - p, by omega⟩), Fin.ext rfl, Fin.ext ?_⟩
      simp only [Fin.val_natAdd]
      omega
    · rintro ⟨⟨a, b⟩, rfl, rfl⟩
      have hlt : Fin.castAdd q a < Fin.natAdd p b :=
        Fin.lt_def.mpr (Nat.lt_of_lt_of_le a.isLt (Nat.le_add_right p b.val))
      exact ⟨⟨ne_of_lt hlt, by simp [a.isLt]⟩, hlt⟩
  · have h1 : a₁.val = a₂.val := by simpa using congrArg Fin.val (Prod.mk.inj h).1
    have h2 : p + b₁.val = p + b₂.val := by simpa using congrArg Fin.val (Prod.mk.inj h).2
    exact Prod.ext (Fin.ext h1) (Fin.ext (Nat.add_left_cancel h2))
/-- Complex dimension p q of U(p, q) / (U(p) x U(q)) given by #(stdNoncompactRoots p q). -/
theorem card_stdNoncompactRoots (p q : ℕ) : #(stdNoncompactRoots p q) = p * q := by
  rw [(stdNoncompactImage p q).1, card_image_of_injective _ (stdNoncompactImage p q).2]
  simp
/-- Total and compact positive root counts choose(p + q, 2) and choose(p, 2) + choose(q, 2). -/
theorem card_posRoots (p q : ℕ) :
    #(posStdRoots p q) = choose (p + q) 2 ∧ #(posCompactRoots p q) = choose p 2 + choose q 2 := by
  have hstd : #(posStdRoots p q) = choose (p + q) 2 := by
    have hrev : posStdRoots p q =
        univ.biUnion (fun j : Fin (p + q) => (Iio j).image (fun i => (i, j))) :=
      Finset.ext fun ⟨i, j⟩ => by
        simp only [posStdRoots, allRoots, mem_filter, mem_univ, true_and, mem_biUnion, mem_image,
          mem_Iio, Prod.mk.injEq]
        exact ⟨fun ⟨_, hij⟩ => ⟨j, i, hij, rfl, rfl⟩,
          fun ⟨_, _, hab, h1, h2⟩ => ⟨h1 ▸ h2 ▸ ne_of_lt hab, h1 ▸ h2 ▸ hab⟩⟩
    rw [hrev, card_biUnion]
    · have hs : (∑ j : Fin (p + q), #((Iio j).image (fun i => (i, j)))) =
          ∑ j : Fin (p + q), j.val := sum_congr rfl fun j _ => by
        rw [card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1), Fin.card_Iio]
      rw [hs, Fin.sum_univ_eq_sum_range (fun k => k), sum_range_id, ← Nat.choose_two_right]
    · intro j₁ _ j₂ _ hne
      refine disjoint_left.mpr fun α h1 h2 => ?_
      obtain ⟨_, _, rfl⟩ := mem_image.mp h1
      obtain ⟨_, _, heq⟩ := mem_image.mp h2
      exact hne (Prod.mk.inj heq).2.symm
  refine ⟨hstd, ?_⟩
  have hu : #(posStdRoots p q) = #(posCompactRoots p q) + #(stdNoncompactRoots p q) := by
    rw [(posStdRoots_partition p q).2, card_union_of_disjoint (posStdRoots_partition p q).1]
  rw [hstd, card_stdNoncompactRoots] at hu
  have hsum := sum_range_add (fun k => k) p q
  rw [sum_range_id, sum_range_id, sum_add_distrib, sum_const, card_range, smul_eq_mul,
    mul_comm q p, sum_range_id, ← Nat.choose_two_right, ← Nat.choose_two_right,
    ← Nat.choose_two_right] at hsum
  omega
/-- Root pairing w(alpha_1) - w(alpha_2) of a Cartan weight tuple w against a root pair alpha. -/
def rootPairing (R : Type*) [Sub R] {n : ℕ} (w : Fin n → R) (α : Fin n × Fin n) : R := w α.1 - w α.2
/-- Simplification rule for rootPairing evaluation. -/
@[scoped simp] theorem rootPairing_apply (R : Type*) [Sub R] {n : ℕ}
    (w : Fin n → R) (α : Fin n × Fin n) : rootPairing R w α = w α.1 - w α.2 := rfl
/-- Reversing a root pair negates the root pairing. -/
theorem rootPairing_swap (R : Type*) [AddGroup R] {n : ℕ} (w : Fin n → R) (α : Fin n × Fin n) :
    rootPairing R w (α.2, α.1) = -rootPairing R w α := by simp [rootPairing, neg_sub]
/-- Integer root vector e_{alpha.1} - e_{alpha.2} in Z^n. -/
def rootVec {n : ℕ} (α : Fin n × Fin n) : Fin n → ℤ :=
  fun i => (if i = α.1 then 1 else 0) - (if i = α.2 then 1 else 0)
/-- Standard Euclidean squared norm on Fin n -> R. -/
def euclidNormSq (R : Type*) [Semiring R] {n : ℕ} (w : Fin n → R) : R := ∑ i : Fin n, w i * w i
private theorem dotRootVec {R : Type*} [Ring R] {n : ℕ} (w : Fin n → R) (α : Fin n × Fin n) :
    (∑ i : Fin n, w i * (rootVec α i : R)) = rootPairing R w α := by
  simp only [rootVec, Int.cast_sub, mul_sub, sum_sub_distrib, rootPairing]
  have hs : ∀ k : Fin n, (∑ x : Fin n, w x * ↑(if x = k then (1 : ℤ) else 0)) = w k := fun k => by
    rw [sum_eq_single k (fun _ _ hb => by simp [hb]) (fun hm => (hm (mem_univ k)).elim)]
    simp
  rw [hs α.1, hs α.2]
/-- Every off-diagonal root vector has Euclidean squared norm equal to 2. -/
theorem euclidNormSq_rootVec {n : ℕ} {α : Fin n × Fin n} (hne : α.1 ≠ α.2) :
    euclidNormSq ℤ (rootVec α) = 2 := by
  rw [euclidNormSq, ← sum_subset (subset_univ ({α.1, α.2} : Finset (Fin n)))]
  · rw [sum_pair hne]
    simp [rootVec, hne, hne.symm]
  · intro x _ hx
    simp only [mem_insert, mem_singleton, not_or] at hx
    simp [rootVec, hx.1, hx.2]
private theorem sumRootVecFilter {n : ℕ} (P : Fin n × Fin n → Prop) [DecidablePred P] (i : Fin n) :
    (∑ α ∈ (univ.filter (fun α : Fin n × Fin n => α.1 ≠ α.2)).filter P, rootVec α i) =
      (#(univ.filter (fun j : Fin n => i ≠ j ∧ P (i, j))) : ℤ) -
        (#(univ.filter (fun j : Fin n => j ≠ i ∧ P (j, i))) : ℤ) := by
  simp only [rootVec, sum_sub_distrib, sum_boole]
  congr 2
  · refine card_bij (fun α _ => α.2) (fun α hα => ?_) (fun _ h₁ _ h₂ h =>
      Prod.ext ((mem_filter.mp h₁).2.symm.trans (mem_filter.mp h₂).2) h) (fun j hj => ?_)
    · simp only [mem_filter, mem_univ, true_and] at hα ⊢
      exact ⟨hα.2 ▸ hα.1.1, hα.2.symm ▸ hα.1.2⟩
    · simp only [mem_filter, mem_univ, true_and] at hj
      exact ⟨(i, j), by simp [hj.1, hj.2], rfl⟩
  · refine card_bij (fun α _ => α.1) (fun α hα => ?_) (fun _ h₁ _ h₂ h =>
      Prod.ext h ((mem_filter.mp h₁).2.symm.trans (mem_filter.mp h₂).2)) (fun j hj => ?_)
    · simp only [mem_filter, mem_univ, true_and] at hα ⊢
      exact ⟨hα.2 ▸ hα.1.1, hα.2.symm ▸ hα.1.2⟩
    · simp only [mem_filter, mem_univ, true_and] at hj
      exact ⟨(j, i), by simp [hj.1, hj.2], rfl⟩
/-- Doubled compact Weyl vector 2 rho_c in Z^(p + q). -/
def twoRhoCompact (p q : ℕ) : Fin (p + q) → ℤ := fun i =>
  if i.val < p then (p : ℤ) - 1 - 2 * (i.val : ℤ) else (q : ℤ) - 1 - 2 * ((i.val : ℤ) - (p : ℤ))
/-- Doubled standard noncompact Weyl vector 2 rho_n taking +q on U(p) and -p on U(q). -/
def twoRhoNoncompactStd (p q : ℕ) : Fin (p + q) → ℤ := fun i => if i.val < p then q else -p
/-- Doubled total standard Weyl vector 2 rho in Z^(p + q). -/
def twoRhoTotal (p q : ℕ) : Fin (p + q) → ℤ := fun i => (p + q : ℤ) - 1 - 2 * (i.val : ℤ)
/-- Exact integer Weyl decomposition 2 rho_c + 2 rho_n = 2 rho and root-sum realizations. -/
theorem twoRho_sum_identities (p q : ℕ) (i : Fin (p + q)) :
    twoRhoCompact p q i + twoRhoNoncompactStd p q i = twoRhoTotal p q i ∧
      twoRhoTotal p q i = ∑ α ∈ posStdRoots p q, rootVec α i ∧
      twoRhoNoncompactStd p q i = ∑ α ∈ stdNoncompactRoots p q, rootVec α i ∧
      twoRhoCompact p q i = ∑ α ∈ posCompactRoots p q, rootVec α i := by
  have hadd : twoRhoCompact p q i + twoRhoNoncompactStd p q i = twoRhoTotal p q i := by
    simp only [twoRhoCompact, twoRhoNoncompactStd, twoRhoTotal]
    split_ifs
    · ring
    · ring
  have htot : twoRhoTotal p q i = ∑ α ∈ posStdRoots p q, rootVec α i := by
    change twoRhoTotal p q i =
      ∑ α ∈ (univ.filter (fun α : Fin (p + q) × Fin (p + q) => α.1 ≠ α.2)).filter
        (fun α => α.1 < α.2), rootVec α i
    rw [sumRootVecFilter]
    have h1 : univ.filter (fun j : Fin (p + q) => i ≠ j ∧ i < j) = Ioi i := Finset.ext fun j => by
      simp only [mem_filter, mem_univ, true_and, mem_Ioi]
      exact ⟨And.right, fun h => ⟨ne_of_lt h, h⟩⟩
    have h2 : univ.filter (fun j : Fin (p + q) => j ≠ i ∧ j < i) = Iio i := Finset.ext fun j => by
      simp only [mem_filter, mem_univ, true_and, mem_Iio]
      exact ⟨And.right, fun h => ⟨ne_of_lt h, h⟩⟩
    rw [h1, h2, Fin.card_Ioi, Fin.card_Iio]
    have hi := i.isLt
    simp only [twoRhoTotal]
    omega
  have hnc : twoRhoNoncompactStd p q i = ∑ α ∈ stdNoncompactRoots p q, rootVec α i := by
    have hinj := (stdNoncompactImage p q).2
    rw [(stdNoncompactImage p q).1, sum_image (fun _ _ _ _ h => hinj h), Fintype.sum_prod_type]
    dsimp only
    simp only [rootVec, sum_sub_distrib]
    have h1 : (∑ x : Fin p, ∑ _ : Fin q, if i = Fin.castAdd q x then (1 : ℤ) else 0) =
        (q : ℤ) * ∑ x : Fin p, if i = Fin.castAdd q x then (1 : ℤ) else 0 := by
      rw [mul_sum]
      exact sum_congr rfl fun _ _ => by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    have h2 : (∑ _ : Fin p, ∑ y : Fin q, if i = Fin.natAdd p y then (1 : ℤ) else 0) =
        (p : ℤ) * ∑ y : Fin q, if i = Fin.natAdd p y then (1 : ℤ) else 0 := by
      rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [h1, h2]
    simp only [twoRhoNoncompactStd]
    split_ifs with hi
    · have hc : (∑ a : Fin p, if i = Fin.castAdd q a then (1 : ℤ) else 0) = 1 := by
        rw [sum_eq_single ⟨i.val, hi⟩ (fun b _ hb => by
          simp [show i ≠ Fin.castAdd q b from fun h =>
            hb (Fin.ext (by simpa using (congrArg Fin.val h).symm))])
          (fun hm => (hm (mem_univ _)).elim)]
        simp
      have hn : (∑ b : Fin q, if i = Fin.natAdd p b then (1 : ℤ) else 0) = 0 :=
        sum_eq_zero fun b _ => by
          simp [show i ≠ Fin.natAdd p b from fun h => by
            have hv := (congrArg Fin.val h).trans (Fin.val_natAdd p b)
            omega]
      rw [hc, hn]
      ring
    · have hc : (∑ a : Fin p, if i = Fin.castAdd q a then (1 : ℤ) else 0) = 0 :=
        sum_eq_zero fun a _ => by
          simp [show i ≠ Fin.castAdd q a from fun h => hi ((congrArg Fin.val h).symm ▸ a.isLt)]
      let b₀ : Fin q := ⟨i.val - p, by omega⟩
      have hb₀ : i = Fin.natAdd p b₀ := Fin.ext (by
        rw [Fin.val_natAdd]
        dsimp [b₀]
        omega)
      have hn : (∑ b : Fin q, if i = Fin.natAdd p b then (1 : ℤ) else 0) = 1 := by
        rw [hb₀, sum_eq_single b₀ (fun b _ hb => by
          simp [show Fin.natAdd p b₀ ≠ Fin.natAdd p b from fun h => by
            have hv := (Fin.val_natAdd p b₀).symm.trans
              ((congrArg Fin.val h).trans (Fin.val_natAdd p b))
            exact hb (Fin.ext (by omega))]) (fun hm => (hm (mem_univ _)).elim)]
        simp
      rw [hc, hn]
      ring
  refine ⟨hadd, htot, hnc, ?_⟩
  rw [(posStdRoots_partition p q).2, sum_union (posStdRoots_partition p q).1, ← hnc, ← hadd] at htot
  linarith
/-- Exact compact Weyl half-sum rho_c over an arbitrary field K. -/
def rhoCompact (K : Type*) [Field K] (p q : ℕ) : Fin (p + q) → K :=
  fun i => (twoRhoCompact p q i : K) / 2
/-- Exact standard noncompact Weyl half-sum rho_n over an arbitrary field K. -/
def rhoNoncompactStd (K : Type*) [Field K] (p q : ℕ) : Fin (p + q) → K :=
  fun i => ↑(twoRhoNoncompactStd p q i) / 2
/-- Exact total standard Weyl half-sum rho over an arbitrary field K. -/
def rhoTotal (K : Type*) [Field K] (p q : ℕ) : Fin (p + q) → K := fun i => ↑(twoRhoTotal p q i) / 2
/-- Field-valued Weyl half-sum decomposition and standard root pairing j - i. -/
theorem rhoTotal_decomposition_and_pairing (K : Type*) [Field K] [CharZero K]
    {p q : ℕ} (i j : Fin (p + q)) :
    rhoCompact K p q i + rhoNoncompactStd K p q i = rhoTotal K p q i ∧
      rootPairing K (rhoTotal K p q) (i, j) = (j.val : K) - (i.val : K) := by
  refine ⟨by simp only [rhoCompact, rhoNoncompactStd, rhoTotal, ← add_div, ← Int.cast_add,
    (twoRho_sum_identities p q i).1], ?_⟩
  simp only [rootPairing, rhoTotal, twoRhoTotal]
  push_cast
  field_simp [two_ne_zero]
  ring
/-- Doubled Harish-Chandra parameter 2 lambda = 2 mu + 2 rho_c in Z^(p + q). -/
def twoHCParam (p q : ℕ) (twoMu : Fin (p + q) → ℤ) : Fin (p + q) → ℤ :=
  fun i => twoMu i + twoRhoCompact p q i
/-- Parity condition for 2 mu to twist S_pm to a genuine bundle on U(p, q) / (U(p) x U(q)). -/
def IsSpinorParityTwisted (p q : ℕ) (twoMu : Fin (p + q) → ℤ) : Prop :=
  ∀ i : Fin (p + q), Even (twoMu i - twoRhoNoncompactStd p q i)
/-- Harish-Chandra rho-parity admissibility 2 lambda - 2 rho in (2 Z)^(p + q) for U(p, q). -/
def IsHCParityAdmissible (p q : ℕ) (twoLam : Fin (p + q) → ℤ) : Prop :=
  ∀ i : Fin (p + q), Even (twoLam i - twoRhoTotal p q i)
/-- Spinor parity equivalence: 2 mu twists S_pm iff 2 lambda = 2 mu + 2 rho_c is admissible. -/
theorem spinorParity_iff_hcParity (p q : ℕ) (twoMu : Fin (p + q) → ℤ) :
    IsSpinorParityTwisted p q twoMu ↔ IsHCParityAdmissible p q (twoHCParam p q twoMu) := by
  have hsub : ∀ i, twoHCParam p q twoMu i - twoRhoTotal p q i =
      twoMu i - twoRhoNoncompactStd p q i := fun i => by
    have h := (twoRho_sum_identities p q i).1
    simp only [twoHCParam]
    linarith
  simp only [IsSpinorParityTwisted, IsHCParityAdmissible, hsub]
/-- Real spinor bundle highest weight mu = nu + rho_n attached to an integral K-weight nu. -/
noncomputable def spinorTwistWeight (p q : ℕ) (nu : Fin (p + q) → ℤ) : Fin (p + q) → ℝ :=
  fun i => (nu i : ℝ) + rhoNoncompactStd ℝ p q i
/-- Harish-Chandra parameter lambda = mu + rho_c attached to a spinor twist weight mu. -/
noncomputable def hcParam (p q : ℕ) (mu : Fin (p + q) → ℝ) : Fin (p + q) → ℝ :=
  fun i => mu i + rhoCompact ℝ p q i
/-- Applying hcParam to spinorTwistWeight nu produces nu + rhoTotal with zero truncation. -/
theorem hcParam_spinorTwistWeight (p q : ℕ) (nu : Fin (p + q) → ℤ) (i : Fin (p + q)) :
    hcParam p q (spinorTwistWeight p q nu) i = (nu i : ℝ) + rhoTotal ℝ p q i := by
  simp only [hcParam, spinorTwistWeight, add_assoc]
  rw [add_comm (rhoNoncompactStd ℝ p q i), (rhoTotal_decomposition_and_pairing ℝ i i).1]
/-- Regular elliptic Harish-Chandra parameter predicate: nonzero pairing against all roots. -/
def IsRegularHC {p q : ℕ} (lam : Fin (p + q) → ℝ) : Prop :=
  ∀ α ∈ allRoots p q, rootPairing ℝ lam α ≠ 0
/-- A Harish-Chandra parameter is regular if and only if all p + q coordinates are distinct. -/
theorem isRegularHC_iff_injective {p q : ℕ} (lam : Fin (p + q) → ℝ) :
    IsRegularHC lam ↔ Function.Injective lam :=
  ⟨fun hreg i j hij => by
    by_contra hne
    exact hreg (i, j) (by simp [allRoots, hne]) (by simp [rootPairing, hij]),
   fun hinj _ hα hp => (mem_filter.mp hα).2 (hinj (sub_eq_zero.mp hp))⟩
/-- Compact dominance with respect to the standard positive compact roots of U(p) x U(q). -/
def IsCompactDominant {p q : ℕ} (w : Fin (p + q) → ℝ) : Prop :=
  ∀ α ∈ posCompactRoots p q, 0 ≤ rootPairing ℝ w α
private theorem halfSubPos {a b : ℤ} : (0 : ℝ) < (a : ℝ) / 2 - (b : ℝ) / 2 ↔ 0 < a - b := by
  refine ⟨fun h => (Int.cast_pos (R := ℝ)).mp ?_, fun h => ?_⟩
  · rw [Int.cast_sub]
    linarith
  · have hr : (0 : ℝ) < ((a - b : ℤ) : ℝ) := Int.cast_pos.mpr h
    rw [Int.cast_sub] at hr
    linarith
/-- Parity-admissible regular compact-dominant parameters yield compact-dominant spinor weights. -/
theorem compactDominant_spinorWeight_of_regular {p q : ℕ} (twoLam : Fin (p + q) → ℤ)
    (hpar : IsHCParityAdmissible p q twoLam) (hreg : IsRegularHC (fun i => (twoLam i : ℝ) / 2))
    (hdom : IsCompactDominant (fun i => (twoLam i : ℝ) / 2)) :
    IsCompactDominant (fun i => ((twoLam i - twoRhoCompact p q i : ℤ) : ℝ) / 2) := by
  intro α hα
  simp only [posCompactRoots, compactRoots, allRoots, mem_filter, mem_univ, true_and] at hα
  obtain ⟨⟨_, hsame⟩, hlt⟩ := hα
  have hiff : α.1.val < p ↔ α.2.val < p := decide_eq_decide.mp hsame
  let f : ℕ → ℤ := fun m => if hm : m < p + q then twoLam ⟨m, hm⟩ else 0
  have hstep : ∀ m ∈ Ico α.1.val α.2.val, 2 ≤ f m - f (m + 1) := by
    intro m hm
    rw [mem_Ico] at hm
    let u : Fin (p + q) := ⟨m, lt_trans hm.2 α.2.isLt⟩
    let v : Fin (p + q) := ⟨m + 1, lt_of_le_of_lt hm.2 α.2.isLt⟩
    have huv_lt : u < v := Fin.lt_def.mpr (Nat.lt_succ_self m)
    have huv_same : isCompactCoord p u = isCompactCoord p v := by
      by_cases hc1 : α.1.val < p
      · simp [isCompactCoord, u, v, lt_trans hm.2 (hiff.mp hc1), lt_of_le_of_lt hm.2 (hiff.mp hc1)]
      · simp [isCompactCoord, u, v, show ¬ m < p by omega, show ¬ m + 1 < p by omega]
    have hmem_c : (u, v) ∈ posCompactRoots p q := by
      simp [posCompactRoots, compactRoots, allRoots, ne_of_lt huv_lt, huv_same, huv_lt]
    have huv_z : 0 < twoLam u - twoLam v := halfSubPos.mp
      (lt_of_le_of_ne (hdom (u, v) hmem_c) (hreg (u, v) (by simp [allRoots, ne_of_lt huv_lt])).symm)
    obtain ⟨ku, hku⟩ := hpar u
    obtain ⟨kv, hkv⟩ := hpar v
    obtain ⟨t, ht⟩ : Even (twoLam u - twoLam v) := ⟨ku - kv + v.val - u.val, by
      simp only [twoRhoTotal] at hku hkv
      linarith⟩
    simp only [f, lt_trans hm.2 α.2.isLt, lt_of_le_of_lt hm.2 α.2.isLt, dite_true]
    change 2 ≤ twoLam u - twoLam v
    omega
  have htele : (∑ m ∈ Ico α.1.val α.2.val, (f m - f (m + 1))) = f α.1.val - f α.2.val := by
    simpa [sub_eq_add_neg, add_comm] using sum_Ico_sub (fun k => -f k) (Nat.le_of_lt hlt)
  have hle : ((α.2.val - α.1.val : ℕ) : ℤ) * 2 ≤ twoLam α.1 - twoLam α.2 := by
    have hs := sum_le_sum hstep
    rw [sum_const, Nat.card_Ico, nsmul_eq_mul, htele] at hs
    simpa [f, α.1.isLt, α.2.isLt] using hs
  have hrho : twoRhoCompact p q α.1 - twoRhoCompact p q α.2 = 2 * (α.2.val - α.1.val : ℤ) := by
    by_cases h1 : α.1.val < p
    · simp only [twoRhoCompact, h1, hiff.mp h1, ite_true]
      ring
    · simp only [twoRhoCompact, h1, mt hiff.mpr h1, ite_false]
      ring
  have hlt_v : α.1.val < α.2.val := hlt
  have hreal : (0 : ℝ) ≤ (((twoLam α.1 - twoRhoCompact p q α.1) -
      (twoLam α.2 - twoRhoCompact p q α.2) : ℤ) : ℝ) := by exact_mod_cast (by omega : (0 : ℤ) ≤ _)
  simp only [rootPairing]
  push_cast at hreal ⊢
  linarith
/-- Chamber-adapted positive roots where <lambda, alpha> > 0. -/
noncomputable def chamberPosRoots {p q : ℕ} (lam : Fin (p + q) → ℝ) :
    Finset (Fin (p + q) × Fin (p + q)) := (allRoots p q).filter (fun α => 0 < rootPairing ℝ lam α)
/-- Chamber-adapted positive noncompact roots where <lambda, beta> > 0. -/
noncomputable def chamberNoncompactPosRoots {p q : ℕ} (lam : Fin (p + q) → ℝ) :
    Finset (Fin (p + q) × Fin (p + q)) :=
  (noncompactRoots p q).filter (fun α => 0 < rootPairing ℝ lam α)
private theorem cardSymHalf {p q : ℕ} (S : Finset (Fin (p + q) × Fin (p + q)))
    (hsub : S ⊆ allRoots p q) (hsym : ∀ α ∈ S, (α.2, α.1) ∈ S)
    {lam : Fin (p + q) → ℝ} (hreg : IsRegularHC lam) :
    #(S.filter (fun α => 0 < rootPairing ℝ lam α)) = #(S.filter (fun α => α.1 < α.2)) := by
  refine card_bij (fun α _ => if α.1 < α.2 then α else (α.2, α.1)) ?_ ?_ ?_
  · intro α hα
    simp only [mem_filter] at hα ⊢
    have hne : α.1 ≠ α.2 := (mem_filter.mp (hsub hα.1)).2
    split_ifs with hlt
    · exact ⟨hα.1, hlt⟩
    · exact ⟨hsym α hα.1, lt_of_le_of_ne (not_lt.mp hlt) hne.symm⟩
  · intro α₁ hα₁ α₂ hα₂ heq
    simp only [mem_filter] at hα₁ hα₂
    have hor : α₁ = α₂ ∨ α₁ = (α₂.2, α₂.1) := by
      split_ifs at heq
      · exact Or.inl heq
      · exact Or.inr heq
      · exact Or.inr (Prod.ext (Prod.mk.inj heq).2 (Prod.mk.inj heq).1)
      · exact Or.inl (Prod.ext (Prod.mk.inj heq).2 (Prod.mk.inj heq).1)
    refine hor.resolve_right fun hsw => ?_
    rw [hsw, rootPairing_swap] at hα₁
    linarith [hα₁.2, hα₂.2]
  · intro β hβ
    simp only [mem_filter] at hβ
    rcases lt_or_gt_of_ne (hreg β (hsub hβ.1)) with hneg | hpos
    · refine ⟨(β.2, β.1), ?_, by simp [not_lt_of_gt hβ.2]⟩
      rw [mem_filter, rootPairing_swap]
      exact ⟨hsym β hβ.1, by linarith⟩
    · exact ⟨β, mem_filter.mpr ⟨hβ.1, hpos⟩, by simp [hβ.2]⟩
/-- Chamber positive and noncompact positive root counts choose(p + q, 2) and p q. -/
theorem card_chamberRoots {p q : ℕ} {lam : Fin (p + q) → ℝ} (hreg : IsRegularHC lam) :
    #(chamberPosRoots lam) = choose (p + q) 2 ∧ #(chamberNoncompactPosRoots lam) = p * q := by
  refine ⟨?_, ?_⟩
  · rw [chamberPosRoots, cardSymHalf (allRoots p q) Subset.rfl
      (fun α hα => by simp [allRoots, (mem_filter.mp hα).2.symm]) hreg]
    exact (card_posRoots p q).1
  · rw [chamberNoncompactPosRoots, cardSymHalf (noncompactRoots p q) (filter_subset _ _)
      (fun α hα => by
        simp only [noncompactRoots, allRoots, mem_filter] at hα ⊢
        exact ⟨⟨mem_univ _, hα.1.2.symm⟩, hα.2.symm⟩) hreg]
    exact card_stdNoncompactRoots p q
/-- Descending rank of coordinate i: count of indices j with lam i < lam j. -/
noncomputable def chamberRank {n : ℕ} (lam : Fin n → ℝ) (i : Fin n) : ℕ :=
  #(univ.filter (fun j : Fin n => lam i < lam j))
/-- Every descending rank chamberRank lam i is strictly bounded by n. -/
theorem chamberRank_lt {n : ℕ} (lam : Fin n → ℝ) (i : Fin n) : chamberRank lam i < n := by
  simpa [chamberRank] using card_lt_card ((ssubset_iff_of_subset
    (filter_subset (fun j => lam i < lam j) univ)).mpr ⟨i, mem_univ i, by simp⟩)
private theorem rankStrictAnti {n : ℕ} {lam : Fin n → ℝ} {i j : Fin n} (hlt : lam j < lam i) :
    chamberRank lam i < chamberRank lam j :=
  card_lt_card ((ssubset_iff_of_subset fun k hk => by
    simp only [mem_filter, mem_univ, true_and] at hk ⊢
    exact lt_trans hlt hk).mpr ⟨i, by simp [hlt], by simp⟩)
private noncomputable def rankPerm {p q : ℕ} {lam : Fin (p + q) → ℝ}
    (hreg : IsRegularHC lam) : Fin (p + q) ≃ Fin (p + q) :=
  Equiv.ofBijective (fun i => ⟨chamberRank lam i, chamberRank_lt lam i⟩)
    (Finite.injective_iff_bijective.mp fun i j hij => by
      have hv : chamberRank lam i = chamberRank lam j := congrArg Fin.val hij
      have hinj := (isRegularHC_iff_injective lam).mp hreg
      by_contra hne
      rcases lt_or_gt_of_ne (fun h => hne (hinj h)) with hlt | hgt
      · exact (ne_of_gt (rankStrictAnti hlt)) hv
      · exact (ne_of_lt (rankStrictAnti hgt)) hv)
/-- Chamber Weyl half-sum rho(lambda) over an arbitrary field K. -/
noncomputable def rhoChamber (K : Type*) [Field K] {p q : ℕ} (lam : Fin (p + q) → ℝ) :
    Fin (p + q) → K := fun i => ((∑ α ∈ chamberPosRoots lam, rootVec α i : ℤ) : K) / 2
/-- Chamber noncompact Weyl half-sum rho_n(lambda) over an arbitrary field K. -/
noncomputable def rhoNoncompactChamber (K : Type*) [Field K] {p q : ℕ} (lam : Fin (p + q) → ℝ) :
    Fin (p + q) → K := fun i => ((∑ α ∈ chamberNoncompactPosRoots lam, rootVec α i : ℤ) : K) / 2
/-- Field-valued chamber Weyl decomposition rho(lambda) = rho_c + rho_n(lambda). -/
theorem rhoChamber_eq_compact_add_noncompact (K : Type*) [Field K] {p q : ℕ} {lam : Fin (p + q) → ℝ}
    (hreg : IsRegularHC lam) (hdom : IsCompactDominant lam) (i : Fin (p + q)) :
    rhoChamber K lam i = rhoCompact K p q i + rhoNoncompactChamber K lam i := by
  have hc_eq : (compactRoots p q).filter (fun α => 0 < rootPairing ℝ lam α) = posCompactRoots p q :=
    Finset.ext fun α => by
      simp only [posCompactRoots, compactRoots, allRoots, mem_filter, mem_univ, true_and]
      refine ⟨fun ⟨⟨hne, hs⟩, hp⟩ => ⟨⟨hne, hs⟩, ?_⟩, fun ⟨⟨hne, hs⟩, hlt⟩ => ⟨⟨hne, hs⟩, ?_⟩⟩
      · by_contra hge
        have hrev := hdom (α.2, α.1) (by simp [posCompactRoots, compactRoots, allRoots, hne.symm,
          hs.symm, lt_of_le_of_ne (not_lt.mp hge) hne.symm])
        rw [rootPairing_swap] at hrev
        linarith
      · exact lt_of_le_of_ne (hdom α (by simp [posCompactRoots, compactRoots, allRoots, hne, hs,
          hlt])) (hreg α (by simp [allRoots, hne])).symm
  have hunion : chamberPosRoots lam = posCompactRoots p q ∪ chamberNoncompactPosRoots lam := by
    rw [← hc_eq]
    exact Finset.ext fun α => (Classical.em (isCompactCoord p α.1 = isCompactCoord p α.2)).elim
      (by simp [chamberPosRoots, chamberNoncompactPosRoots, compactRoots, noncompactRoots, ·])
      (by simp [chamberPosRoots, chamberNoncompactPosRoots, compactRoots, noncompactRoots, ·])
  have hdisj : Disjoint (posCompactRoots p q) (chamberNoncompactPosRoots lam) :=
    Disjoint.mono (filter_subset _ _) (filter_subset _ _) (compactRoots_partition p q).1
  simp only [rhoChamber, rhoCompact, rhoNoncompactChamber, ← add_div, ← Int.cast_add, hunion,
    sum_union hdisj, (twoRho_sum_identities p q i).2.2.2]
private theorem twoRhoChamberRank {p q : ℕ} {lam : Fin (p + q) → ℝ}
    (hreg : IsRegularHC lam) (i : Fin (p + q)) :
    (∑ α ∈ chamberPosRoots lam, rootVec α i) = twoRhoTotal p q (rankPerm hreg i) := by
  have hinj := (isRegularHC_iff_injective lam).mp hreg
  change (∑ α ∈ (univ.filter (fun α : Fin (p + q) × Fin (p + q) => α.1 ≠ α.2)).filter
    (fun α => 0 < rootPairing ℝ lam α), rootVec α i) = _
  rw [sumRootVecFilter]
  have h1 : univ.filter (fun j : Fin (p + q) => i ≠ j ∧ 0 < rootPairing ℝ lam (i, j)) =
      univ.filter (fun j : Fin (p + q) => lam j < lam i) :=
    filter_congr fun j _ => ⟨fun h => sub_pos.mp h.2,
      fun h => ⟨fun he => lt_irrefl _ (he ▸ h), sub_pos.mpr h⟩⟩
  have h2 : univ.filter (fun j : Fin (p + q) => j ≠ i ∧ 0 < rootPairing ℝ lam (j, i)) =
      univ.filter (fun j : Fin (p + q) => lam i < lam j) :=
    filter_congr fun j _ => ⟨fun h => sub_pos.mp h.2,
      fun h => ⟨fun he => lt_irrefl _ (he ▸ h), sub_pos.mpr h⟩⟩
  rw [h1, h2]
  have hu : (univ.filter (fun j : Fin (p + q) => lam j < lam i)) ∪
      insert i (univ.filter (fun j : Fin (p + q) => lam i < lam j)) = univ := Finset.ext fun j => by
    simp only [mem_union, mem_filter, mem_univ, true_and, mem_insert]
    by_cases hij : j = i
    · simp [hij]
    · exact (lt_or_gt_of_ne (fun h => hij (hinj h))).elim (by simp [·]) (by simp [hij, ·])
  have hd : Disjoint (univ.filter (fun j : Fin (p + q) => lam j < lam i))
      (insert i (univ.filter (fun j : Fin (p + q) => lam i < lam j))) :=
    disjoint_left.mpr fun j hj1 hj2 => by
      simp only [mem_filter, mem_univ, true_and, mem_insert] at hj1 hj2
      exact hj2.elim (fun he => lt_irrefl _ (he ▸ hj1)) (lt_asymm hj1)
  have hc := congrArg Finset.card hu
  rw [card_union_of_disjoint hd, card_insert_of_notMem (by simp), card_fin] at hc
  simp only [twoRhoTotal, rankPerm, Equiv.ofBijective_apply, chamberRank]
  omega
/-- Weyl-invariance of squared Weyl norm: ||rho(lambda)||^2 = ||rho||^2 for regular lambda. -/
theorem euclidNormSq_rhoChamber (K : Type*) [Field K] {p q : ℕ} {lam : Fin (p + q) → ℝ}
    (hreg : IsRegularHC lam) :
    euclidNormSq K (rhoChamber K lam) = euclidNormSq K (rhoTotal K p q) := by
  simp only [euclidNormSq, rhoChamber, twoRhoChamberRank hreg, rhoTotal]
  exact Equiv.sum_comp (rankPerm hreg)
    (fun j => ((twoRhoTotal p q j : K) / 2) * ((twoRhoTotal p q j : K) / 2))
/-- Discrete-series chambers W_G / W_K for U(p, q) as p-element rank subsets of Fin (p + q). -/
def discreteChambers (p q : ℕ) : Finset (Finset (Fin (p + q))) := powersetCard p univ
/-- The number of discrete-series Weyl chambers W_G / W_K for U(p, q) equals choose(p + q, p). -/
theorem card_discreteChambers (p q : ℕ) : #(discreteChambers p q) = choose (p + q) p := by
  rw [discreteChambers, card_powersetCard, card_fin]
/-- Rank subset of Fin (p + q) occupied by the p compact U(p) coordinates of lam. -/
noncomputable def chamberCompactPositions {p q : ℕ} (lam : Fin (p + q) → ℝ) :
    Finset (Fin (p + q)) :=
  univ.image (fun a : Fin p => ⟨chamberRank lam (Fin.castAdd q a), chamberRank_lt lam _⟩)
/-- Every regular Harish-Chandra parameter determines a valid p-element discrete-series chamber. -/
theorem chamberCompactPositions_mem_chambers {p q : ℕ} {lam : Fin (p + q) → ℝ}
    (hreg : IsRegularHC lam) : chamberCompactPositions lam ∈ discreteChambers p q := by
  rw [discreteChambers, mem_powersetCard]
  have hinj : Function.Injective (fun a : Fin p =>
      (⟨chamberRank lam (Fin.castAdd q a), chamberRank_lt lam _⟩ : Fin (p + q))) :=
    fun _ _ heq => Fin.ext (by simpa using congrArg Fin.val ((rankPerm hreg).injective heq))
  exact ⟨subset_univ _, by rw [chamberCompactPositions, card_image_of_injective _ hinj, card_fin]⟩
/-! ### Part 2: Concrete Clifford-spinor gradings and Parthasarathy's Dirac-Casimir square -/
/-- Even-cardinality spinor index subsets inside Finset (Fin p x Fin q). -/
def evenSpinorIndices (p q : ℕ) : Finset (Finset (Fin p × Fin q)) := univ.filter (fun S => Even #S)
/-- Odd-cardinality spinor index subsets inside Finset (Fin p x Fin q). -/
def oddSpinorIndices (p q : ℕ) : Finset (Finset (Fin p × Fin q)) := univ.filter (fun S => Odd #S)
/-- Even and odd spinor index sets partition all 2^(p q) subsets of Fin p x Fin q. -/
theorem spinorIndices_partition (p q : ℕ) :
    Disjoint (evenSpinorIndices p q) (oddSpinorIndices p q) ∧
      evenSpinorIndices p q ∪ oddSpinorIndices p q = univ :=
  ⟨disjoint_left.mpr fun _ he ho =>
    (Nat.not_odd_iff_even.mpr (mem_filter.mp he).2) (mem_filter.mp ho).2,
   Finset.ext fun S => by simp [evenSpinorIndices, oddSpinorIndices, Nat.even_or_odd #S]⟩
/-- Equal half-spinor chirality dimensions #(S_+) = #(S_-) and 2 * #(S_+) = 2^(p q). -/
theorem card_evenSpinorIndices_eq_odd {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) :
    #(evenSpinorIndices p q) = #(oddSpinorIndices p q) ∧
      2 * #(evenSpinorIndices p q) = 2 ^ (p * q) := by
  let β₀ : Fin p × Fin q := (⟨0, hp⟩, ⟨0, hq⟩)
  let tog : Finset (Fin p × Fin q) → Finset (Fin p × Fin q) :=
    fun S => if β₀ ∈ S then S.erase β₀ else insert β₀ S
  have htog : ∀ S, tog (tog S) = S := fun S => (Classical.em (β₀ ∈ S)).elim
    (fun hβ => by simp [tog, hβ, insert_erase hβ]) (fun hβ => by simp [tog, hβ, erase_insert hβ])
  have hcard : ∀ S, (#(tog S) + 1) % 2 = #S % 2 := fun S => by
    by_cases hβ : β₀ ∈ S
    · have hc := card_erase_add_one hβ
      simp only [tog, hβ, ite_true]
      omega
    · simp only [tog, hβ, ite_false, card_insert_of_notMem hβ]
      omega
  have heq : #(evenSpinorIndices p q) = #(oddSpinorIndices p q) := by
    refine card_bij (fun S _ => tog S) (fun S hS => ?_)
      (fun S₁ _ S₂ _ h => by rw [← htog S₁, ← htog S₂, h]) (fun T hT => ⟨tog T, ?_, htog T⟩)
    · simp only [evenSpinorIndices, oddSpinorIndices, mem_filter, mem_univ, true_and,
        Nat.even_iff, Nat.odd_iff] at hS ⊢
      have hk := hcard S
      omega
    · simp only [evenSpinorIndices, oddSpinorIndices, mem_filter, mem_univ, true_and,
        Nat.even_iff, Nat.odd_iff] at hT ⊢
      have hk := hcard T
      omega
  refine ⟨heq, ?_⟩
  have hu := congrArg Finset.card (spinorIndices_partition p q).2
  rw [card_union_of_disjoint (spinorIndices_partition p q).1, ← heq] at hu
  have huniv : #(univ : Finset (Finset (Fin p × Fin q))) = 2 ^ (p * q) := by
    simp [Fintype.card_finset, Fintype.card_prod]
  omega
/-- Koszul sign (-1)^#{gamma in S : rank gamma < rank beta} for exterior Clifford operators. -/
def koszulSign {p q : ℕ} (β : Fin p × Fin q) (S : Finset (Fin p × Fin q)) : ℂ :=
  (-1 : ℂ) ^ #(S.filter (fun γ => γ.1.val * q + γ.2.val < β.1.val * q + β.2.val))
/-- Koszul sign invariance under self-erase/insert and unit square koszulSign^2 = 1. -/
theorem koszulSign_properties {p q : ℕ} (β : Fin p × Fin q) (S : Finset (Fin p × Fin q)) :
    koszulSign β (S.erase β) = koszulSign β S ∧
      koszulSign β (insert β S) = koszulSign β S ∧ koszulSign β S * koszulSign β S = 1 := by
  have her : (S.erase β).filter (fun γ => γ.1.val * q + γ.2.val < β.1.val * q + β.2.val) =
      S.filter (fun γ => γ.1.val * q + γ.2.val < β.1.val * q + β.2.val) := Finset.ext fun γ => by
    simp only [mem_filter, mem_erase]
    exact ⟨fun ⟨⟨_, hm⟩, hlt⟩ => ⟨hm, hlt⟩,
      fun ⟨hm, hlt⟩ => ⟨⟨fun h => lt_irrefl _ (h ▸ hlt), hm⟩, hlt⟩⟩
  have hins : (insert β S).filter (fun γ => γ.1.val * q + γ.2.val < β.1.val * q + β.2.val) =
      S.filter (fun γ => γ.1.val * q + γ.2.val < β.1.val * q + β.2.val) := Finset.ext fun γ => by
    simp only [mem_filter, mem_insert]
    exact ⟨fun ⟨h, hlt⟩ => ⟨h.resolve_left (fun he => lt_irrefl _ (he ▸ hlt)), hlt⟩,
      fun ⟨hm, hlt⟩ => ⟨Or.inr hm, hlt⟩⟩
  have hsq : koszulSign β S * koszulSign β S = 1 := by
    let k := #(S.filter (fun γ => γ.1.val * q + γ.2.val < β.1.val * q + β.2.val))
    change (-1 : ℂ) ^ k * (-1 : ℂ) ^ k = 1
    rw [← pow_add, ← two_mul, pow_mul]
    norm_num
  exact ⟨by simp only [koszulSign, her], by simp only [koszulSign, hins], hsq⟩
private theorem pairRankNe {p q : ℕ} {β₁ β₂ : Fin p × Fin q} (hne : β₁ ≠ β₂) :
    β₁.1.val * q + β₁.2.val ≠ β₂.1.val * q + β₂.2.val := by
  intro h
  have hq : 0 < q := lt_of_le_of_lt (Nat.zero_le _) β₁.2.isLt
  have m1 : (β₁.1.val * q + β₁.2.val) % q = β₁.2.val := by
    rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt β₁.2.isLt]
  have m2 : (β₂.1.val * q + β₂.2.val) % q = β₂.2.val := by
    rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt β₂.2.isLt]
  have hb : β₁.2.val = β₂.2.val := by rw [← m1, ← m2, h]
  exact hne (Prod.ext (Fin.ext (Nat.eq_of_mul_eq_mul_right hq (by omega))) (Fin.ext hb))
private theorem koszulLtSwap {p q : ℕ} {β₁ β₂ : Fin p × Fin q}
    (hlt : β₁.1.val * q + β₁.2.val < β₂.1.val * q + β₂.2.val)
    (U : Finset (Fin p × Fin q)) (h₁ : β₁ ∉ U) :
    koszulSign β₁ (insert β₂ U) * koszulSign β₂ U +
      koszulSign β₂ (insert β₁ U) * koszulSign β₁ U = 0 := by
  have hc1 : (insert β₂ U).filter (fun γ => γ.1.val * q + γ.2.val < β₁.1.val * q + β₁.2.val) =
      U.filter (fun γ => γ.1.val * q + γ.2.val < β₁.1.val * q + β₁.2.val) := Finset.ext fun γ => by
    simp only [mem_filter, mem_insert]
    exact ⟨fun ⟨h, hγ⟩ => ⟨h.resolve_left (fun he => lt_asymm hlt (he ▸ hγ)), hγ⟩,
      fun ⟨hm, hγ⟩ => ⟨Or.inr hm, hγ⟩⟩
  have hi : (insert β₁ U).filter (fun γ => γ.1.val * q + γ.2.val < β₂.1.val * q + β₂.2.val) =
      insert β₁ (U.filter (fun γ => γ.1.val * q + γ.2.val < β₂.1.val * q + β₂.2.val)) :=
    Finset.ext fun γ => by
      simp only [mem_filter, mem_insert]
      exact ⟨fun ⟨h, hγ⟩ => h.elim Or.inl (fun hm => Or.inr ⟨hm, hγ⟩),
        fun h => h.elim (fun he => ⟨Or.inl he, he ▸ hlt⟩) (fun ⟨hm, hγ⟩ => ⟨Or.inr hm, hγ⟩)⟩
  have hc2 : #((insert β₁ U).filter (fun γ => γ.1.val * q + γ.2.val < β₂.1.val * q + β₂.2.val)) =
      #(U.filter (fun γ => γ.1.val * q + γ.2.val < β₂.1.val * q + β₂.2.val)) + 1 := by
    rw [hi, card_insert_of_notMem (by simp [h₁])]
  unfold koszulSign
  rw [hc1, hc2, pow_succ]
  ring
private theorem koszulSwapSign {p q : ℕ} {β₁ β₂ : Fin p × Fin q} (hne : β₁ ≠ β₂)
    (U : Finset (Fin p × Fin q)) (h₁ : β₁ ∉ U) (h₂ : β₂ ∉ U) :
    koszulSign β₁ (insert β₂ U) * koszulSign β₂ U +
      koszulSign β₂ (insert β₁ U) * koszulSign β₁ U = 0 := by
  rcases lt_or_gt_of_ne (pairRankNe hne) with hlt | hgt
  · exact koszulLtSwap hlt U h₁
  · rw [add_comm]
    exact koszulLtSwap hgt U h₂
/-- Exterior Clifford creation linear map on spinors Finset (Fin p x Fin q) -> C. -/
def cliffCreate {p q : ℕ} (β : Fin p × Fin q) :
    (Finset (Fin p × Fin q) → ℂ) →ₗ[ℂ] (Finset (Fin p × Fin q) → ℂ) where
  toFun ψ T := if β ∈ T then koszulSign β T * ψ (T.erase β) else 0
  map_add' _ _ := funext fun T =>
    (Classical.em (β ∈ T)).elim (fun h => by simp [h, mul_add]) (fun h => by simp [h])
  map_smul' _ _ := funext fun T =>
    (Classical.em (β ∈ T)).elim (fun h => by simp [h, mul_left_comm]) (fun h => by simp [h])
/-- Interior Clifford annihilation linear map on spinors Finset (Fin p x Fin q) -> C. -/
def cliffAnnih {p q : ℕ} (β : Fin p × Fin q) :
    (Finset (Fin p × Fin q) → ℂ) →ₗ[ℂ] (Finset (Fin p × Fin q) → ℂ) where
  toFun ψ T := if β ∉ T then koszulSign β T * ψ (insert β T) else 0
  map_add' _ _ := funext fun T =>
    (Classical.em (β ∈ T)).elim (fun h => by simp [h]) (fun h => by simp [h, mul_add])
  map_smul' _ _ := funext fun T =>
    (Classical.em (β ∈ T)).elim (fun h => by simp [h]) (fun h => by simp [h, mul_left_comm])
/-- Nilpotency and same-root canonical anticommutation for cliffCreate and cliffAnnih. -/
theorem cliffCreate_cliffAnnih_car_self {p q : ℕ} (β : Fin p × Fin q) :
    cliffCreate β ∘ₗ cliffCreate β = 0 ∧ cliffAnnih β ∘ₗ cliffAnnih β = 0 ∧
      cliffCreate β ∘ₗ cliffAnnih β + cliffAnnih β ∘ₗ cliffCreate β = LinearMap.id := by
  refine ⟨LinearMap.ext fun _ => funext fun T => ?_, LinearMap.ext fun _ => funext fun T => ?_,
    LinearMap.ext fun _ => funext fun T => ?_⟩
  · simp only [LinearMap.comp_apply, cliffCreate, LinearMap.coe_mk, AddHom.coe_mk,
      LinearMap.zero_apply, Pi.zero_apply]
    exact (Classical.em (β ∈ T)).elim (by simp [·, notMem_erase β T]) (by simp [·])
  · simp only [LinearMap.comp_apply, cliffAnnih, LinearMap.coe_mk, AddHom.coe_mk,
      LinearMap.zero_apply, Pi.zero_apply]
    exact (Classical.em (β ∈ T)).elim (by simp [·]) (by simp [·, mem_insert_self β T])
  · simp only [LinearMap.add_apply, LinearMap.comp_apply, cliffCreate, cliffAnnih,
      LinearMap.coe_mk, AddHom.coe_mk, LinearMap.id_apply, Pi.add_apply]
    obtain ⟨her, hins, hsq⟩ := koszulSign_properties β T
    by_cases h : β ∈ T
    · simp only [h, notMem_erase β T, not_false_eq_true, not_true_eq_false, ite_true, ite_false,
        add_zero, insert_erase h, her, ← mul_assoc, hsq, one_mul]
    · simp only [h, mem_insert_self β T, not_false_eq_true, ite_true, ite_false, zero_add,
        erase_insert h, hins, ← mul_assoc, hsq, one_mul]
/-- Distinct-root anticommutation laws for cliffCreate and cliffAnnih. -/
theorem cliffCreate_cliffAnnih_anticomm_of_ne {p q : ℕ} {β₁ β₂ : Fin p × Fin q} (hne : β₁ ≠ β₂) :
    cliffCreate β₁ ∘ₗ cliffCreate β₂ + cliffCreate β₂ ∘ₗ cliffCreate β₁ = 0 ∧
      cliffAnnih β₁ ∘ₗ cliffAnnih β₂ + cliffAnnih β₂ ∘ₗ cliffAnnih β₁ = 0 ∧
      cliffCreate β₁ ∘ₗ cliffAnnih β₂ + cliffAnnih β₂ ∘ₗ cliffCreate β₁ = 0 := by
  refine ⟨LinearMap.ext fun ψ => funext fun T => ?_, LinearMap.ext fun ψ => funext fun T => ?_,
    LinearMap.ext fun ψ => funext fun T => ?_⟩
  · simp only [LinearMap.add_apply, LinearMap.comp_apply, cliffCreate, LinearMap.coe_mk,
      AddHom.coe_mk, LinearMap.zero_apply, Pi.zero_apply, Pi.add_apply]
    by_cases h1 : β₁ ∈ T
    · by_cases h2 : β₂ ∈ T
      · have h2_er : β₂ ∈ T.erase β₁ := mem_erase.mpr ⟨hne.symm, h2⟩
        have h1_er : β₁ ∈ T.erase β₂ := mem_erase.mpr ⟨hne, h1⟩
        let U := (T.erase β₁).erase β₂
        have hU_c : (T.erase β₂).erase β₁ = U := erase_right_comm
        have hT1 : T = insert β₁ (insert β₂ U) := by rw [insert_erase h2_er, insert_erase h1]
        simp only [h1, h2, h2_er, h1_er, ite_true, hU_c]
        rw [show koszulSign β₁ T = koszulSign β₁ (insert β₂ U) by
            rw [hT1, (koszulSign_properties β₁ _).2.1],
          show koszulSign β₂ (T.erase β₁) = koszulSign β₂ U by
            rw [(insert_erase h2_er).symm, (koszulSign_properties β₂ _).2.1],
          show koszulSign β₂ T = koszulSign β₂ (insert β₁ U) by
            rw [hT1, insert_comm, (koszulSign_properties β₂ _).2.1],
          show koszulSign β₁ (T.erase β₂) = koszulSign β₁ U by
            rw [(insert_erase h1_er).symm, hU_c, (koszulSign_properties β₁ _).2.1]]
        linear_combination ψ U * koszulSwapSign hne U (by simp [U, mem_erase]) (notMem_erase β₂ _)
      · simp [h1, h2, show β₂ ∉ T.erase β₁ from fun hm => h2 (mem_of_mem_erase hm)]
    · exact (Classical.em (β₂ ∈ T)).elim
        (fun h2 => by simp [h1, h2, show β₁ ∉ T.erase β₂ from fun hm => h1 (mem_of_mem_erase hm)])
        (by simp [h1, ·])
  · simp only [LinearMap.add_apply, LinearMap.comp_apply, cliffAnnih, LinearMap.coe_mk,
      AddHom.coe_mk, LinearMap.zero_apply, Pi.zero_apply, Pi.add_apply]
    by_cases h1 : β₁ ∈ T
    · exact (Classical.em (β₂ ∈ T)).elim (by simp [h1, ·]) (by simp [h1, ·, mem_insert_of_mem h1])
    · by_cases h2 : β₂ ∈ T
      · simp [h1, h2, mem_insert_of_mem h2]
      · have h2i : β₂ ∉ insert β₁ T := by simp [mem_insert, hne.symm, h2]
        have h1i : β₁ ∉ insert β₂ T := by simp [mem_insert, hne, h1]
        simp only [h1, h2, h2i, h1i, not_false_eq_true, ite_true, insert_comm β₂ β₁ T]
        linear_combination ψ (insert β₁ (insert β₂ T)) * koszulSwapSign hne.symm T h2 h1
  · simp only [LinearMap.add_apply, LinearMap.comp_apply, cliffCreate, cliffAnnih,
      LinearMap.coe_mk, AddHom.coe_mk, LinearMap.zero_apply, Pi.zero_apply, Pi.add_apply]
    by_cases h1 : β₁ ∈ T
    · by_cases h2 : β₂ ∈ T
      · simp [h1, h2, mem_erase.mpr ⟨hne.symm, h2⟩]
      · have h2_er : β₂ ∉ T.erase β₁ := fun hm => h2 (mem_of_mem_erase hm)
        let U := T.erase β₁
        have hU1 : β₁ ∉ U := notMem_erase β₁ T
        have hT_eq : T = insert β₁ U := (insert_erase h1).symm
        have her_ins : (insert β₂ T).erase β₁ = insert β₂ U := by
          rw [hT_eq, insert_comm, erase_insert (by simp [mem_insert, hne, hU1])]
        simp only [h1, h2, h2_er, mem_insert_of_mem h1, not_false_eq_true, ite_true, her_ins]
        change koszulSign β₁ T * (koszulSign β₂ U * ψ (insert β₂ U)) +
          koszulSign β₂ T * (koszulSign β₁ (insert β₂ T) * ψ (insert β₂ U)) = 0
        rw [show koszulSign β₁ T = koszulSign β₁ U by rw [hT_eq, (koszulSign_properties β₁ U).2.1],
          show koszulSign β₂ T = koszulSign β₂ (insert β₁ U) by rw [hT_eq],
          show koszulSign β₁ (insert β₂ T) = koszulSign β₁ (insert β₂ U) by
            rw [hT_eq, insert_comm, (koszulSign_properties β₁ (insert β₂ U)).2.1]]
        linear_combination ψ (insert β₂ U) * (koszulSign β₁ U * koszulSign β₁ (insert β₂ U) *
          koszulSwapSign hne U hU1 h2_er -
          koszulSign β₁ U * koszulSign β₂ U * (koszulSign_properties β₁ (insert β₂ U)).2.2 -
          koszulSign β₂ (insert β₁ U) * koszulSign β₁ (insert β₂ U) *
            (koszulSign_properties β₁ U).2.2)
    · exact (Classical.em (β₂ ∈ T)).elim (by simp [h1, ·])
        (fun h2 => by simp [h1, h2, show β₁ ∉ insert β₂ T by simp [mem_insert, hne, h1]])
/-- Self-dual Clifford generator Gamma_beta = cliffCreate beta + cliffAnnih beta. -/
def cliffGamma {p q : ℕ} (β : Fin p × Fin q) :
    (Finset (Fin p × Fin q) → ℂ) →ₗ[ℂ] (Finset (Fin p × Fin q) → ℂ) := cliffCreate β + cliffAnnih β
/-- Clifford square law: every generator cliffGamma beta squares to the identity operator. -/
theorem cliffGamma_sq_id {p q : ℕ} (β : Fin p × Fin q) :
    cliffGamma β ∘ₗ cliffGamma β = LinearMap.id := by
  obtain ⟨hc, ha, hcar⟩ := cliffCreate_cliffAnnih_car_self β
  simp only [cliffGamma, LinearMap.add_comp, LinearMap.comp_add, hc, ha, zero_add, add_zero]
  rw [add_comm]
  exact hcar
/-- Distinct Clifford generators anticommute: Gamma_1 o Gamma_2 + Gamma_2 o Gamma_1 = 0. -/
theorem cliffGamma_anticomm_of_ne {p q : ℕ} {β₁ β₂ : Fin p × Fin q} (hne : β₁ ≠ β₂) :
    cliffGamma β₁ ∘ₗ cliffGamma β₂ + cliffGamma β₂ ∘ₗ cliffGamma β₁ = 0 := by
  obtain ⟨hc, ha, hca1⟩ := cliffCreate_cliffAnnih_anticomm_of_ne hne
  obtain ⟨_, _, hca2⟩ := cliffCreate_cliffAnnih_anticomm_of_ne hne.symm
  have hexp : cliffGamma β₁ ∘ₗ cliffGamma β₂ + cliffGamma β₂ ∘ₗ cliffGamma β₁ =
      (cliffCreate β₁ ∘ₗ cliffCreate β₂ + cliffCreate β₂ ∘ₗ cliffCreate β₁) +
      (cliffAnnih β₁ ∘ₗ cliffAnnih β₂ + cliffAnnih β₂ ∘ₗ cliffAnnih β₁) +
      (cliffCreate β₁ ∘ₗ cliffAnnih β₂ + cliffAnnih β₂ ∘ₗ cliffCreate β₁) +
      (cliffCreate β₂ ∘ₗ cliffAnnih β₁ + cliffAnnih β₁ ∘ₗ cliffCreate β₂) := by
    simp only [cliffGamma, LinearMap.add_comp, LinearMap.comp_add]
    abel
  rw [hexp, hc, ha, hca1, hca2]
  abel
/-- Spinor chirality grading operator acting by (-1)^(#S) on each exterior basis component S. -/
def chiralityGrading (p q : ℕ) :
    (Finset (Fin p × Fin q) → ℂ) →ₗ[ℂ] (Finset (Fin p × Fin q) → ℂ) where
  toFun ψ S := (-1 : ℂ) ^ (#S) * ψ S
  map_add' _ _ := funext fun _ => by simp [mul_add]
  map_smul' _ _ := funext fun _ => by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring
/-- Chirality involution and anticommutation with creation, annihilation, and Clifford gamma. -/
theorem chiralityGrading_swap {p q : ℕ} (β : Fin p × Fin q) :
    chiralityGrading p q ∘ₗ chiralityGrading p q = LinearMap.id ∧
      chiralityGrading p q ∘ₗ cliffCreate β = -(cliffCreate β ∘ₗ chiralityGrading p q) ∧
      chiralityGrading p q ∘ₗ cliffAnnih β = -(cliffAnnih β ∘ₗ chiralityGrading p q) ∧
      chiralityGrading p q ∘ₗ cliffGamma β = -(cliffGamma β ∘ₗ chiralityGrading p q) := by
  have hsq : chiralityGrading p q ∘ₗ chiralityGrading p q = LinearMap.id :=
    LinearMap.ext fun _ => funext fun _ => by
      simp only [LinearMap.comp_apply, chiralityGrading, LinearMap.coe_mk, AddHom.coe_mk,
        LinearMap.id_apply, ← mul_assoc, ← pow_add, ← two_mul, pow_mul]
      norm_num
  have hc : chiralityGrading p q ∘ₗ cliffCreate β = -(cliffCreate β ∘ₗ chiralityGrading p q) :=
    LinearMap.ext fun _ => funext fun T => by
      simp only [LinearMap.comp_apply, LinearMap.neg_apply, Pi.neg_apply, chiralityGrading,
        cliffCreate, LinearMap.coe_mk, AddHom.coe_mk]
      by_cases h : β ∈ T
      · simp only [h, ite_true, ← card_erase_add_one h, pow_succ]
        ring
      · simp [h]
  have ha : chiralityGrading p q ∘ₗ cliffAnnih β = -(cliffAnnih β ∘ₗ chiralityGrading p q) :=
    LinearMap.ext fun _ => funext fun T => by
      simp only [LinearMap.comp_apply, LinearMap.neg_apply, Pi.neg_apply, chiralityGrading,
        cliffAnnih, LinearMap.coe_mk, AddHom.coe_mk]
      by_cases h : β ∈ T
      · simp [h]
      · simp only [h, not_false_eq_true, ite_true, card_insert_of_notMem h, pow_succ]
        ring
  refine ⟨hsq, hc, ha, ?_⟩
  simp only [cliffGamma, LinearMap.comp_add, LinearMap.add_comp, hc, ha, neg_add_rev]
  abel
/-- Concrete non-scalar algebraic Dirac operator sum_{beta} c(beta) Gamma_beta on spinors. -/
def algebraicDiracOp {p q : ℕ} (coeff : Fin p × Fin q → ℝ) :
    (Finset (Fin p × Fin q) → ℂ) →ₗ[ℂ] (Finset (Fin p × Fin q) → ℂ) :=
  ∑ β : Fin p × Fin q, (coeff β : ℂ) • cliffGamma β
/-- Chirality anticommutation and Clifford-Lichnerowicz square of algebraicDiracOp. -/
theorem algebraicDiracOp_chirality_and_sq {p q : ℕ} (coeff : Fin p × Fin q → ℝ)
    (ψ : Finset (Fin p × Fin q) → ℂ) :
    chiralityGrading p q ∘ₗ algebraicDiracOp coeff =
      -(algebraicDiracOp coeff ∘ₗ chiralityGrading p q) ∧
      (algebraicDiracOp coeff ∘ₗ algebraicDiracOp coeff) ψ =
        (∑ β : Fin p × Fin q, (coeff β : ℂ) ^ 2) • ψ := by
  refine ⟨LinearMap.ext fun φ => ?_, ?_⟩
  · simp only [algebraicDiracOp, LinearMap.comp_apply, LinearMap.neg_apply, LinearMap.sum_apply,
      LinearMap.smul_apply, map_sum, map_smul, ← sum_neg_distrib]
    refine sum_congr rfl fun β _ => ?_
    have hsw := LinearMap.congr_fun (chiralityGrading_swap β).2.2.2 φ
    simp only [LinearMap.comp_apply, LinearMap.neg_apply] at hsw
    rw [hsw, smul_neg]
  · have hsq : (algebraicDiracOp coeff ∘ₗ algebraicDiracOp coeff) ψ =
        ∑ β₁ : Fin p × Fin q, ∑ β₂ : Fin p × Fin q,
          ((coeff β₁ : ℂ) * (coeff β₂ : ℂ)) • ((cliffGamma β₁ ∘ₗ cliffGamma β₂) ψ) := by
      simp only [algebraicDiracOp, LinearMap.comp_apply, LinearMap.sum_apply,
        LinearMap.smul_apply, map_sum, map_smul, smul_sum, smul_smul]
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by rw [mul_comm]
    have hcomm : (∑ β₁ : Fin p × Fin q, ∑ β₂ : Fin p × Fin q,
        ((coeff β₁ : ℂ) * (coeff β₂ : ℂ)) • ((cliffGamma β₂ ∘ₗ cliffGamma β₁) ψ)) =
        ∑ β₁ : Fin p × Fin q, ∑ β₂ : Fin p × Fin q,
          ((coeff β₁ : ℂ) * (coeff β₂ : ℂ)) • ((cliffGamma β₁ ∘ₗ cliffGamma β₂) ψ) := by
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by rw [mul_comm]
    have hsym : (2 : ℂ) • ((algebraicDiracOp coeff ∘ₗ algebraicDiracOp coeff) ψ) =
        ∑ β₁ : Fin p × Fin q, ∑ β₂ : Fin p × Fin q, ((coeff β₁ : ℂ) * (coeff β₂ : ℂ)) •
          ((cliffGamma β₁ ∘ₗ cliffGamma β₂ + cliffGamma β₂ ∘ₗ cliffGamma β₁) ψ) := by
      have htwo := (two_smul ℂ ((algebraicDiracOp coeff ∘ₗ algebraicDiracOp coeff) ψ)).trans
        (congrArg₂ (· + ·) hsq (hsq.trans hcomm.symm))
      rw [htwo, ← sum_add_distrib]
      refine sum_congr rfl fun _ _ => ?_
      rw [← sum_add_distrib]
      exact sum_congr rfl fun _ _ => by rw [LinearMap.add_apply, smul_add]
    have hin : ∀ β₁ : Fin p × Fin q, (∑ β₂ : Fin p × Fin q, ((coeff β₁ : ℂ) * (coeff β₂ : ℂ)) •
        ((cliffGamma β₁ ∘ₗ cliffGamma β₂ + cliffGamma β₂ ∘ₗ cliffGamma β₁) ψ)) =
        ((2 : ℂ) * (coeff β₁ : ℂ) ^ 2) • ψ := fun β₁ => by
      rw [Fintype.sum_eq_single β₁]
      · ext T
        simp only [cliffGamma_sq_id, LinearMap.add_apply, LinearMap.id_apply, Pi.smul_apply,
          Pi.add_apply, smul_eq_mul]
        ring
      · exact fun _ hne => by simp [cliffGamma_anticomm_of_ne (Ne.symm hne)]
    simp only [hin] at hsym
    rw [← sum_smul, ← mul_sum] at hsym
    ext T
    have hT := congrFun hsym T
    simp only [Pi.smul_apply, smul_eq_mul] at hT ⊢
    linear_combination (1 / 2 : ℂ) * hT
/-- Parthasarathy Casimir shift ||mu + rho_c||^2 - ||rho||^2 for a spinor twist weight mu. -/
noncomputable def casimirShift {p q : ℕ} (mu : Fin (p + q) → ℝ) : ℝ :=
  euclidNormSq ℝ (hcParam p q mu) - euclidNormSq ℝ (rhoTotal ℝ p q)
/-- Eigenvalue scalar of Parthasarathy's squared twisted Dirac operator on an isotypic summand. -/
noncomputable def twistedDiracSqEigenvalue {p q : ℕ} (omegaG : ℝ) (mu : Fin (p + q) → ℝ) : ℝ :=
  -omegaG + casimirShift mu
/-- Parthasarathy's Dirac-Casimir infinitesimal character identity for D_mu^2 = 0. -/
theorem parthasarathy_dirac_casimir_sq {p q : ℕ} (omegaG : ℝ) {mu : Fin (p + q) → ℝ}
    (hreg : IsRegularHC (hcParam p q mu)) :
    casimirShift mu =
      euclidNormSq ℝ (hcParam p q mu) - euclidNormSq ℝ (rhoChamber ℝ (hcParam p q mu)) ∧
      (twistedDiracSqEigenvalue omegaG mu = 0 ↔
        omegaG = euclidNormSq ℝ (hcParam p q mu) - euclidNormSq ℝ (rhoTotal ℝ p q)) := by
  refine ⟨by rw [casimirShift, euclidNormSq_rhoChamber ℝ hreg], ?_⟩
  simp only [twistedDiracSqEigenvalue, casimirShift]
  exact ⟨fun h => by linarith, fun h => by linarith⟩
/-- Shifted spinor weight lambda - rho_n(lambda) + sum_{beta in S} beta over S in Delta_n^+(lam). -/
noncomputable def spinorShiftedWeight {p q : ℕ} (lam : Fin (p + q) → ℝ)
    (S : Finset (Fin (p + q) × Fin (p + q))) : Fin (p + q) → ℝ :=
  fun i => lam i - rhoNoncompactChamber ℝ lam i + ∑ β ∈ S, (rootVec β i : ℝ)
/-- Complement identity for spinorShiftedWeight lam S - rho_n(lambda). -/
theorem spinorShiftedWeight_sub_rhoNoncompact {p q : ℕ} (lam : Fin (p + q) → ℝ)
    {S : Finset (Fin (p + q) × Fin (p + q))} (hS : S ⊆ chamberNoncompactPosRoots lam)
    (i : Fin (p + q)) :
    spinorShiftedWeight lam S i - rhoNoncompactChamber ℝ lam i =
      lam i - ∑ β ∈ chamberNoncompactPosRoots lam \ S, (rootVec β i : ℝ) := by
  have hsplit : (∑ β ∈ chamberNoncompactPosRoots lam, (rootVec β i : ℝ)) =
      (∑ β ∈ S, (rootVec β i : ℝ)) +
        ∑ β ∈ chamberNoncompactPosRoots lam \ S, (rootVec β i : ℝ) := by
    rw [← sum_union disjoint_sdiff, union_sdiff_of_subset hS]
  have hrho : 2 * rhoNoncompactChamber ℝ lam i =
      ∑ β ∈ chamberNoncompactPosRoots lam, (rootVec β i : ℝ) := by
    simp only [rhoNoncompactChamber, Int.cast_sum]
    ring
  simp only [spinorShiftedWeight]
  linarith
/-- Chamber-normalized positive-chirality spinor subsets (even codimension in Delta_n^+(lambda)). -/
noncomputable def plusSpinorSubsets {p q : ℕ} (lam : Fin (p + q) → ℝ) :
    Finset (Finset (Fin (p + q) × Fin (p + q))) :=
  (chamberNoncompactPosRoots lam).powerset.filter fun S => Even #(chamberNoncompactPosRoots lam \ S)
/-- Chamber-normalized negative-chirality spinor subsets (odd codimension in Delta_n^+(lambda)). -/
noncomputable def minusSpinorSubsets {p q : ℕ} (lam : Fin (p + q) → ℝ) :
    Finset (Finset (Fin (p + q) × Fin (p + q))) :=
  (chamberNoncompactPosRoots lam).powerset.filter fun S => Odd #(chamberNoncompactPosRoots lam \ S)
/-- Parthasarathy spectral gap ||lambda||^2 - ||v_S(lambda)||^2 on spinor subset S. -/
noncomputable def parthasarathyGap {p q : ℕ} (lam : Fin (p + q) → ℝ)
    (S : Finset (Fin (p + q) × Fin (p + q))) : ℝ :=
  euclidNormSq ℝ lam -
    euclidNormSq ℝ (fun i => spinorShiftedWeight lam S i - rhoNoncompactChamber ℝ lam i)
/-- Blattner top channel S = Delta_n^+(lambda) lies in plusSpinorSubsets with zero spectral gap. -/
theorem top_channel_plus_and_gap_zero {p q : ℕ} (lam : Fin (p + q) → ℝ) :
    chamberNoncompactPosRoots lam ∈ plusSpinorSubsets lam ∧
      chamberNoncompactPosRoots lam ∉ minusSpinorSubsets lam ∧
      parthasarathyGap lam (chamberNoncompactPosRoots lam) = 0 := by
  have htop : (fun i => spinorShiftedWeight lam (chamberNoncompactPosRoots lam) i -
      rhoNoncompactChamber ℝ lam i) = lam := funext fun i => by
    rw [spinorShiftedWeight_sub_rhoNoncompact lam Subset.rfl i]
    simp
  exact ⟨by simp [plusSpinorSubsets], by simp [minusSpinorSubsets],
    by simp [parthasarathyGap, htop]⟩
private theorem sumRootSqBound {n : ℕ} (T : Finset (Fin n × Fin n)) (hT : ∀ β ∈ T, β.1 ≠ β.2) :
    euclidNormSq ℝ (fun i => ∑ β ∈ T, (rootVec β i : ℝ)) ≤ 2 * (#T : ℝ) ^ 2 := by
  calc
    euclidNormSq ℝ (fun i => ∑ β ∈ T, (rootVec β i : ℝ))
        ≤ ∑ i : Fin n, (#T : ℝ) * ∑ β ∈ T, (rootVec β i : ℝ) * (rootVec β i : ℝ) :=
          sum_le_sum fun i _ => by
            simpa [sq] using sum_mul_sq_le_sq_mul_sq T (fun _ => 1) (fun β => (rootVec β i : ℝ))
    _ = (#T : ℝ) * ∑ β ∈ T, euclidNormSq ℝ (fun i => (rootVec β i : ℝ)) := by
          rw [← mul_sum, sum_comm]
          rfl
    _ = (#T : ℝ) * ∑ _β ∈ T, (2 : ℝ) := congrArg _ (sum_congr rfl fun β hβ => by
          have hz : (euclidNormSq ℤ (rootVec β) : ℝ) = 2 := by
            rw [euclidNormSq_rootVec (hT β hβ)]
            norm_num
          simpa [euclidNormSq] using hz)
    _ = 2 * (#T : ℝ) ^ 2 := by
          simp only [sum_const, nsmul_eq_mul]
          ring
/-- Sufficient regularity predicate in a chamber with margin <lambda, beta> > p q. -/
def IsSufficientlyRegularHC (p q : ℕ) (lam : Fin (p + q) → ℝ) : Prop :=
  IsRegularHC lam ∧ IsCompactDominant lam ∧
    ∀ β ∈ chamberNoncompactPosRoots lam, (p * q : ℝ) < rootPairing ℝ lam β
/-- Strict Parthasarathy minus-spinor positivity on the sufficiently regular chamber cone. -/
theorem parthasarathyGap_pos_of_suffRegular {p q : ℕ} {lam : Fin (p + q) → ℝ}
    (hsuff : IsSufficientlyRegularHC p q lam)
    {S : Finset (Fin (p + q) × Fin (p + q))} (hS : S ∈ minusSpinorSubsets lam) :
    0 < parthasarathyGap lam S := by
  obtain ⟨hreg, _, hmargin⟩ := hsuff
  obtain ⟨hsub, hodd⟩ := mem_filter.mp hS
  rw [mem_powerset] at hsub
  let T := chamberNoncompactPosRoots lam \ S
  have hT_ne : T.Nonempty := nonempty_iff_ne_empty.mpr fun he => by simp [T, he] at hodd
  have hT_pos : (0 : ℝ) < (#T : ℝ) := Nat.cast_pos.mpr hT_ne.card_pos
  have hT_le : (#T : ℝ) ≤ (p * q : ℝ) := by
    exact_mod_cast (card_le_card sdiff_subset).trans_eq (card_chamberRoots hreg).2
  have hnorm := sumRootSqBound T fun β hβ =>
    (mem_filter.mp (mem_filter.mp (mem_filter.mp (mem_sdiff.mp hβ).1).1).1).2
  have hpair : (p * q : ℝ) * (#T : ℝ) < ∑ β ∈ T, rootPairing ℝ lam β := by
    have hlt := sum_lt_sum_of_nonempty hT_ne fun β hβ => hmargin β (mem_sdiff.mp hβ).1
    simp only [sum_const, nsmul_eq_mul] at hlt
    linarith
  have hvec : (fun i => spinorShiftedWeight lam S i - rhoNoncompactChamber ℝ lam i) =
      fun i => lam i - ∑ β ∈ T, (rootVec β i : ℝ) :=
    funext (spinorShiftedWeight_sub_rhoNoncompact lam hsub)
  have hdot : (∑ i : Fin (p + q), lam i * ∑ β ∈ T, (rootVec β i : ℝ)) =
      ∑ β ∈ T, rootPairing ℝ lam β := by
    simp only [mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun β _ => dotRootVec lam β
  have hexp : parthasarathyGap lam S = 2 * (∑ β ∈ T, rootPairing ℝ lam β) -
      euclidNormSq ℝ (fun i => ∑ β ∈ T, (rootVec β i : ℝ)) := by
    rw [parthasarathyGap, hvec, ← hdot, euclidNormSq, euclidNormSq, euclidNormSq,
      mul_sum, ← sum_sub_distrib, ← sum_sub_distrib]
    exact sum_congr rfl fun _ _ => by ring
  rw [hexp]
  have hquad : 2 * (#T : ℝ) ^ 2 ≤ 2 * ((p * q : ℝ) * (#T : ℝ)) := by nlinarith
  linarith
/-- Untwisted virtual spinor rank #(S_+) - #(S_-) before curvature and K-twisting. -/
def untwistedSpinorVirtualRank (p q : ℕ) : ℤ :=
  (#(evenSpinorIndices p q) : ℤ) - (#(oddSpinorIndices p q) : ℤ)
/-- Untwisted virtual spinor rank and operator supertrace vanish whenever p, q >= 1. -/
theorem trace_chiralityGrading_eq_zero {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) :
    untwistedSpinorVirtualRank p q = 0 ∧
      LinearMap.trace ℂ (Finset (Fin p × Fin q) → ℂ) (chiralityGrading p q) = 0 := by
  refine ⟨by simp [untwistedSpinorVirtualRank, (card_evenSpinorIndices_eq_odd hp hq).1], ?_⟩
  let β₀ : Fin p × Fin q := (⟨0, hp⟩, ⟨0, hq⟩)
  have h1 : chiralityGrading p q = (chiralityGrading p q ∘ₗ cliffGamma β₀) ∘ₗ cliffGamma β₀ := by
    rw [LinearMap.comp_assoc, cliffGamma_sq_id, LinearMap.comp_id]
  have h2 : LinearMap.trace ℂ (Finset (Fin p × Fin q) → ℂ) (chiralityGrading p q) =
      -LinearMap.trace ℂ (Finset (Fin p × Fin q) → ℂ) (chiralityGrading p q) := by
    conv_lhs => rw [h1]
    rw [LinearMap.trace_comp_comm', (chiralityGrading_swap β₀).2.2.2, LinearMap.comp_neg, map_neg,
      ← LinearMap.comp_assoc, cliffGamma_sq_id, LinearMap.id_comp]
  linear_combination (1 / 2 : ℂ) * h2
/-! ### Part 3: Atiyah's covering L^2-index theorem and discrete-series formal dimension -/
/-- Alternating Weyl-Bott exponential character numerator on the compact Cartan torus. -/
noncomputable def weylBottNumerator {n : ℕ} (lam : Fin n → ℝ) (θ : Fin n → ℂ) : ℂ :=
  ∑ σ : Equiv.Perm (Fin n),
    (Equiv.Perm.sign σ : ℤ) • Complex.exp (∑ i : Fin n, (lam (σ i) : ℂ) * θ i)
/-- Weyl alternation of weylBottNumerator under permutation of the parameter coordinates. -/
theorem weylBottNumerator_perm {n : ℕ} (lam : Fin n → ℝ) (θ : Fin n → ℂ)
    (τ : Equiv.Perm (Fin n)) :
    weylBottNumerator (lam ∘ τ) θ = (Equiv.Perm.sign τ : ℤ) • weylBottNumerator lam θ := by
  rw [weylBottNumerator, weylBottNumerator,
    ← Equiv.sum_comp (Equiv.mulLeft τ) (fun σ => (Equiv.Perm.sign σ : ℤ) •
      Complex.exp (∑ i : Fin n, (lam (σ i) : ℂ) * θ i)), smul_sum]
  refine sum_congr rfl fun σ _ => ?_
  have hm : Equiv.mulLeft τ σ = τ * σ := rfl
  rw [hm, Equiv.Perm.sign.map_mul]
  exact (Int.units_eq_one_or (Equiv.Perm.sign τ)).elim (by simp [·]) (by simp [·, neg_smul])
/-- Singular-wall vanishing of weylBottNumerator when lam is not regular. -/
theorem weylBottNumerator_eq_zero_of_singular {p q : ℕ} {lam : Fin (p + q) → ℝ}
    (hsing : ¬ IsRegularHC lam) (θ : Fin (p + q) → ℂ) : weylBottNumerator lam θ = 0 := by
  rw [isRegularHC_iff_injective, Function.Injective] at hsing
  simp only [not_forall] at hsing
  obtain ⟨i, j, hij_eq, hij_ne⟩ := hsing
  have hsw : lam ∘ Equiv.swap i j = lam := funext fun k => (Classical.em (k = i)).elim
    (by simp [·, hij_eq]) fun hki => (Classical.em (k = j)).elim (by simp [·, hij_eq])
      (fun hkj => by simp [Equiv.swap_apply_of_ne_of_ne hki hkj])
  have hp := weylBottNumerator_perm lam θ (Equiv.swap i j)
  rw [hsw, Equiv.Perm.sign_swap hij_ne] at hp
  linear_combination (1 / 2 : ℂ) * (by simpa using hp : weylBottNumerator lam θ = -_)
/-- Top-degree Borel-Weil-Bott multilinear alternating Weyl character sum over Perm (Fin n). -/
def weylBottPolySum (K : Type*) [CommRing K] {n : ℕ} (lam : Fin n → K) : K :=
  ∑ σ : Equiv.Perm (Fin n), (Equiv.Perm.sign σ : ℤ) • ∏ i : Fin n, (-lam (σ i)) ^ (i : ℕ)
/-- Product of root pairings <lam, alpha> over a finite root set. -/
def weylNumerator (K : Type*) [CommRing K] {p q : ℕ}
    (roots : Finset (Fin (p + q) × Fin (p + q))) (lam : Fin (p + q) → K) : K :=
  ∏ α ∈ roots, rootPairing K lam α
/-- Product of Weyl half-sum pairings <rho, alpha> over a finite root set. -/
def weylDenominator (K : Type*) [CommRing K] {p q : ℕ}
    (roots : Finset (Fin (p + q) × Fin (p + q))) (rho : Fin (p + q) → K) : K :=
  ∏ α ∈ roots, rootPairing K rho α
/-- Vandermonde factorization equating weylBottPolySum to weylNumerator on posStdRoots. -/
theorem weylBottPolySum_eq_weylNumerator_std (K : Type*) [CommRing K] {p q : ℕ}
    (lam : Fin (p + q) → K) : weylBottPolySum K lam = weylNumerator K (posStdRoots p q) lam := by
  have hdet : weylBottPolySum K lam = (Matrix.vandermonde (fun i => -lam i)).det := by
    rw [Matrix.det_apply]
    rfl
  have hbi : posStdRoots p q =
      univ.biUnion (fun i : Fin (p + q) => (Ioi i).image (fun j => (i, j))) :=
    Finset.ext fun ⟨i, j⟩ => by
      simp only [posStdRoots, allRoots, mem_filter, mem_univ, true_and, mem_biUnion, mem_image,
        mem_Ioi, Prod.mk.injEq]
      exact ⟨fun ⟨_, hij⟩ => ⟨i, j, hij, rfl, rfl⟩,
        fun ⟨_, _, hab, h1, h2⟩ => ⟨h1 ▸ h2 ▸ ne_of_lt hab, h1 ▸ h2 ▸ hab⟩⟩
  rw [hdet, Matrix.det_vandermonde]
  simp only [neg_sub_neg, weylNumerator, rootPairing, hbi]
  rw [prod_biUnion]
  · refine prod_congr rfl fun i _ => ?_
    rw [prod_image]
    exact fun _ _ _ _ h => (Prod.mk.inj h).2
  · intro i₁ _ i₂ _ hne
    refine disjoint_left.mpr fun α h1 h2 => ?_
    obtain ⟨_, _, rfl⟩ := mem_image.mp h1
    obtain ⟨_, _, heq⟩ := mem_image.mp h2
    exact hne (Prod.mk.inj heq).1.symm
/-- Standard and chamber Weyl denominators equal the Barnes superfactorial prod_{k < p+q} k!. -/
theorem weylDenominator_chamber_eq_prod_factorial (K : Type*) [Field K] [CharZero K]
    {p q : ℕ} {lam : Fin (p + q) → ℝ} (hreg : IsRegularHC lam) :
    weylDenominator K (posStdRoots p q) (rhoTotal K p q) =
      (∏ k : Fin (p + q), (Nat.factorial k.val : K)) ∧
      (∀ α ∈ chamberPosRoots lam, rootPairing K (rhoChamber K lam) α ≠ 0) ∧
      weylDenominator K (chamberPosRoots lam) (rhoChamber K lam) =
        ∏ k : Fin (p + q), (Nat.factorial k.val : K) := by
  have hstd : weylDenominator K (posStdRoots p q) (rhoTotal K p q) =
      ∏ k : Fin (p + q), (Nat.factorial k.val : K) := by
    have heq : weylDenominator K (posStdRoots p q) (rhoTotal K p q) =
        (Matrix.vandermonde (fun i : Fin (p + q) => (i.val : K))).det := by
      change weylNumerator K (posStdRoots p q) (rhoTotal K p q) = _
      rw [← weylBottPolySum_eq_weylNumerator_std]
      have hd : weylBottPolySum K (rhoTotal K p q) =
          (Matrix.vandermonde (fun i => -rhoTotal K p q i)).det := by
        rw [Matrix.det_apply]
        rfl
      have hsh : (fun i : Fin (p + q) => -rhoTotal K p q i) =
          fun i : Fin (p + q) => (i.val : K) - ((p + q : K) - 1) / 2 := funext fun i => by
        simp only [rhoTotal, twoRhoTotal]
        push_cast
        field_simp [two_ne_zero]
        ring
      rw [hd, hsh, Matrix.det_vandermonde_sub]
    rw [heq]
    rcases Nat.eq_zero_or_pos (p + q) with hz | hp
    · have _hemp : IsEmpty (Fin (p + q)) := ⟨fun i => absurd i.isLt (by omega)⟩
      simp [Matrix.det_vandermonde]
    · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hp)
      let e : Fin (p + q) ≃ Fin (m + 1) := finCongr hm
      have hv : (Matrix.vandermonde (fun i : Fin (p + q) => (i.val : K))).det =
          (Matrix.vandermonde (fun i : Fin (m + 1) => (i.val : K))).det := by
        rw [Matrix.det_vandermonde, Matrix.det_vandermonde]
        refine (Equiv.prod_comp e.symm _).symm.trans (prod_congr rfl fun i _ => ?_)
        have hi : Ioi (e.symm i) = (Ioi i).map e.symm.toEmbedding := Finset.ext fun j => by
          simp only [mem_Ioi, mem_map, Equiv.coe_toEmbedding]
          exact ⟨fun hj => ⟨e j, Fin.lt_def.mpr hj, e.symm_apply_apply j⟩,
            fun ⟨k, hk, hek⟩ => hek ▸ Fin.lt_def.mpr hk⟩
        rw [hi, prod_map]
        exact prod_congr rfl fun _ _ => rfl
      have hp' : (∏ k : Fin (p + q), (Nat.factorial k.val : K)) =
          ∏ k : Fin (m + 1), (Nat.factorial k.val : K) :=
        (Equiv.prod_comp e.symm _).symm.trans (prod_congr rfl fun _ _ => rfl)
      rw [hv, hp', Matrix.det_vandermonde_id_eq_superFactorial, ← Nat.prod_range_succ_factorial,
        Nat.cast_prod, ← Fin.prod_univ_eq_prod_range (fun k => (Nat.factorial k : K)) (m + 1)]
  let e := rankPerm hreg
  have hrho : rhoChamber K lam = fun i => rhoTotal K p q (e i) :=
    funext fun i => by simp [rhoChamber, rhoTotal, twoRhoChamberRank hreg, e]
  have hbij : chamberPosRoots lam = (posStdRoots p q).image (fun β => (e.symm β.1, e.symm β.2)) :=
    Finset.ext fun ⟨i, j⟩ => by
      simp only [chamberPosRoots, posStdRoots, allRoots, mem_filter, mem_univ, true_and,
        mem_image, Prod.mk.injEq]
      simp only [rootPairing]
      constructor
      · rintro ⟨_, hp⟩
        have hlt_r : e i < e j := Fin.lt_def.mpr (rankStrictAnti (by linarith))
        exact ⟨(e i, e j), ⟨ne_of_lt hlt_r, hlt_r⟩, e.symm_apply_apply i, e.symm_apply_apply j⟩
      · rintro ⟨⟨a, b⟩, ⟨_, hab⟩, rfl, rfl⟩
        have hinj := (isRegularHC_iff_injective lam).mp hreg
        have hne_ij : e.symm a ≠ e.symm b := fun h => (ne_of_lt hab) (e.symm.injective h)
        refine ⟨hne_ij, ?_⟩
        by_contra hle
        have hgt := rankStrictAnti (lt_of_le_of_ne (by linarith) (fun h => hne_ij (hinj h)))
        have ha : chamberRank lam (e.symm a) = a.val := congrArg Fin.val (e.apply_symm_apply a)
        have hb : chamberRank lam (e.symm b) = b.val := congrArg Fin.val (e.apply_symm_apply b)
        rw [ha, hb] at hgt
        exact lt_asymm hab hgt
  refine ⟨hstd, fun α hα => ?_, ?_⟩
  · obtain ⟨β, hβ, rfl⟩ := mem_image.mp (hbij ▸ hα)
    rw [hrho, rootPairing_apply, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    have hs := (rhoTotal_decomposition_and_pairing K β.1 β.2).2
    rw [rootPairing_apply] at hs
    rw [hs]
    exact fun hz => (ne_of_gt (mem_filter.mp hβ).2)
      (Fin.ext (Nat.cast_injective (R := K) (sub_eq_zero.mp hz)))
  · rw [hbij, weylDenominator, prod_image (fun _ _ _ _ heq =>
      Prod.ext (e.symm.injective (Prod.mk.inj heq).1) (e.symm.injective (Prod.mk.inj heq).2))]
    exact (prod_congr rfl fun x _ => by simp [hrho, rootPairing]).trans hstd
/-- Chamber inversion sign (-1)^#{alpha in posStdRoots : <lam, alpha> < 0}. -/
noncomputable def chamberSign {p q : ℕ} (lam : Fin (p + q) → ℝ) : ℤ :=
  (-1 : ℤ) ^ #((posStdRoots p q).filter (fun α => rootPairing ℝ lam α < 0))
/-- Signed Weyl-Bott polynomial sum equals the positive chamber Weyl numerator. -/
theorem chamberSign_mul_weylBottPolySum {p q : ℕ} {lam : Fin (p + q) → ℝ}
    (hreg : IsRegularHC lam) :
    (chamberSign lam : ℝ) * weylBottPolySum ℝ lam = weylNumerator ℝ (chamberPosRoots lam) lam := by
  let P := (posStdRoots p q).filter (fun α => 0 < rootPairing ℝ lam α)
  let N := (posStdRoots p q).filter (fun α => rootPairing ℝ lam α < 0)
  have hd1 : Disjoint P N := disjoint_left.mpr fun _ hP hN => by
    linarith [(mem_filter.mp hP).2, (mem_filter.mp hN).2]
  have hu1 : P ∪ N = posStdRoots p q := Finset.ext fun α => by
    simp only [P, N, mem_union, mem_filter]
    exact ⟨fun h => h.elim And.left And.left, fun hα =>
      (lt_or_gt_of_ne (hreg α (mem_filter.mp hα).1)).elim (fun hn => Or.inr ⟨hα, hn⟩)
        (fun hp => Or.inl ⟨hα, hp⟩)⟩
  let sw : Fin (p + q) × Fin (p + q) → Fin (p + q) × Fin (p + q) := fun α => (α.2, α.1)
  have hd2 : Disjoint P (N.image sw) := disjoint_left.mpr fun _ hP hS => by
    obtain ⟨β, hβ, rfl⟩ := mem_image.mp hS
    exact lt_asymm (mem_filter.mp (mem_filter.mp hP).1).2 (mem_filter.mp (mem_filter.mp hβ).1).2
  have hc : chamberPosRoots lam = P ∪ N.image sw := Finset.ext fun ⟨i, j⟩ => by
    simp only [chamberPosRoots, P, N, posStdRoots, allRoots, mem_union, mem_filter, mem_univ,
      true_and, mem_image, sw, Prod.mk.injEq]
    simp only [rootPairing]
    exact ⟨fun ⟨hne, hp⟩ => (lt_or_gt_of_ne hne).elim (fun hlt => Or.inl ⟨⟨hne, hlt⟩, hp⟩)
      (fun hgt => Or.inr ⟨(j, i), ⟨⟨hne.symm, hgt⟩, by linarith⟩, rfl, rfl⟩),
      fun h => h.elim (fun ⟨⟨hne, _⟩, hp⟩ => ⟨hne, hp⟩)
        (fun ⟨_, ⟨⟨hne, _⟩, hn⟩, h1, h2⟩ => h1 ▸ h2 ▸ ⟨hne.symm, by linarith⟩)⟩
  rw [weylBottPolySum_eq_weylNumerator_std, weylNumerator, ← hu1, prod_union hd1, hc,
    weylNumerator, prod_union hd2, prod_image (fun _ _ _ _ h =>
      Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1),
    prod_congr rfl fun x _ => (rootPairing_swap ℝ lam x).trans (neg_eq_neg_one_mul _),
    prod_mul_distrib, prod_const]
  simp only [chamberSign, N, Int.cast_pow, Int.cast_neg, Int.cast_one]
  ring
/-- Chamber Weyl dimension ratio prod_{alpha in roots} <lam, alpha> / prod_{k < p + q} k! over K. -/
def chamberWeylRatio (K : Type*) [Field K] {p q : ℕ}
    (roots : Finset (Fin (p + q) × Fin (p + q))) (lam : Fin (p + q) → K) : K :=
  weylNumerator K roots lam * ∏ k : Fin (p + q), (1 / (Nat.factorial k.val : K))
/-- In characteristic zero, chamberWeylRatio equals weylNumerator divided by weylDenominator. -/
theorem chamberWeylRatio_eq_div_weylDenominator (K : Type*) [Field K] [CharZero K]
    {p q : ℕ} {lam : Fin (p + q) → ℝ} (hreg : IsRegularHC lam) (lamK : Fin (p + q) → K) (d : K)
    (hd_eq : d = weylDenominator K (chamberPosRoots lam) (rhoChamber K lam)) (hd : d ≠ 0) :
    chamberWeylRatio K (chamberPosRoots lam) lamK =
      weylNumerator K (chamberPosRoots lam) lamK / d := by
  have h1 : (∏ k : Fin (p + q), 1 / (Nat.factorial k.val : K) * (Nat.factorial k.val : K)) = 1 :=
    prod_eq_one fun k _ => one_div_mul_cancel (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k.val))
  rw [eq_div_iff hd, hd_eq, (weylDenominator_chamber_eq_prod_factorial K hreg).2.2,
    chamberWeylRatio, mul_assoc, ← prod_mul_distrib, h1, mul_one]
/-- Strict positivity of chamberWeylRatio over R on every chamber positive root set. -/
theorem chamberWeylRatio_pos {p q : ℕ} (lam : Fin (p + q) → ℝ) :
    0 < chamberWeylRatio ℝ (chamberPosRoots lam) lam :=
  mul_pos (prod_pos fun _ hα => (mem_filter.mp hα).2)
    (prod_pos fun k _ => one_div_pos.mpr (Nat.cast_pos.mpr (Nat.factorial_pos k.val)))
/-- Atiyah-Hirzebruch covolume proportionality constant (2 pi)^(-p q) on U(p, q). -/
noncomputable def atiyahCovolume (p q : ℕ) : ℝ := ((1 / 2 : ℝ) * (1 / Real.pi)) ^ (p * q)
/-- Strict positivity of the Atiyah-Hirzebruch covolume constant (2 pi)^(-p q) > 0. -/
theorem atiyahCovolume_pos (p q : ℕ) : 0 < atiyahCovolume p q :=
  pow_pos (mul_pos (by norm_num) (one_div_pos.mpr Real.pi_pos)) (p * q)
/-- Formal discrete-series von Neumann dimension d_{p,q}(lambda) = c_{p,q} * chamberWeylRatio. -/
noncomputable def formalDimension {p q : ℕ}
    (roots : Finset (Fin (p + q) × Fin (p + q))) (lam : Fin (p + q) → ℝ) : ℝ :=
  atiyahCovolume p q * chamberWeylRatio ℝ roots lam
/-- Covering L^2-index defined from the signed alternating Weyl-Bott character sum. -/
noncomputable def atiyahCoveringIndex (p q : ℕ) (lam : Fin (p + q) → ℝ) : ℝ :=
  atiyahCovolume p q * (((chamberSign lam : ℝ) * weylBottPolySum ℝ lam) *
    ∏ k : Fin (p + q), (1 / (Nat.factorial k.val : ℝ)))
/-- Equivariant von Neumann index dim_{vN} ker(D_mu^+) - dim_{vN} ker(D_mu^-). -/
def vnEquivariantIndex (vnPlus vnMinus : ℝ) : ℝ := vnPlus - vnMinus
/-- Atiyah's covering L^2-index identity and strict positivity on every regular parameter. -/
theorem atiyahCoveringIndex_eq_formalDimension {p q : ℕ} {lam : Fin (p + q) → ℝ}
    (hreg : IsRegularHC lam) :
    atiyahCoveringIndex p q lam = formalDimension (chamberPosRoots lam) lam ∧
      0 < formalDimension (chamberPosRoots lam) lam ∧
      vnEquivariantIndex (formalDimension (chamberPosRoots lam) lam) 0 =
        atiyahCoveringIndex p q lam :=
  have heq : atiyahCoveringIndex p q lam = formalDimension (chamberPosRoots lam) lam := by
    simp [atiyahCoveringIndex, formalDimension, chamberWeylRatio,
      chamberSign_mul_weylBottPolySum hreg]
  ⟨heq, mul_pos (atiyahCovolume_pos p q) (chamberWeylRatio_pos lam),
   by simp [vnEquivariantIndex, heq]⟩
/-- Unconditional positivity of dim_{vN} ker(D_mu^+) for any regular Harish-Chandra parameter. -/
theorem vnDimPlus_pos_of_coveringIndex {p q : ℕ} {lam : Fin (p + q) → ℝ}
    (hreg : IsRegularHC lam) {vnPlus vnMinus : ℝ} (hminus : 0 ≤ vnMinus)
    (hind : vnEquivariantIndex vnPlus vnMinus = atiyahCoveringIndex p q lam) : 0 < vnPlus := by
  obtain ⟨heq, hpos, _⟩ := atiyahCoveringIndex_eq_formalDimension hreg
  rw [vnEquivariantIndex, heq] at hind
  linarith
/-- Atiyah-Schmid discrete-series L^2-harmonic spinor realization theorem on U(p, q). -/
theorem atiyah_schmid_discrete_series_realization {p q : ℕ} {lam : Fin (p + q) → ℝ}
    (hsuff : IsSufficientlyRegularHC p q lam) (vnPlus : ℝ)
    (vnMinusChannel : Finset (Fin (p + q) × Fin (p + q)) → ℝ)
    (hchan_nonneg : ∀ S ∈ minusSpinorSubsets lam, 0 ≤ vnMinusChannel S)
    (hchan_ker : ∀ S ∈ minusSpinorSubsets lam, parthasarathyGap lam S * vnMinusChannel S ≤ 0)
    (hind : vnEquivariantIndex vnPlus (∑ S ∈ minusSpinorSubsets lam, vnMinusChannel S) =
      atiyahCoveringIndex p q lam) :
    (∑ S ∈ minusSpinorSubsets lam, vnMinusChannel S) = 0 ∧
      vnEquivariantIndex vnPlus 0 = formalDimension (chamberPosRoots lam) lam ∧
      vnPlus = formalDimension (chamberPosRoots lam) lam ∧ 0 < vnPlus := by
  have hmz : (∑ S ∈ minusSpinorSubsets lam, vnMinusChannel S) = 0 :=
    sum_eq_zero fun S hS => by
      nlinarith [parthasarathyGap_pos_of_suffRegular hsuff hS, hchan_nonneg S hS, hchan_ker S hS]
  obtain ⟨heq, hpos, _⟩ := atiyahCoveringIndex_eq_formalDimension hsuff.1
  rw [hmz, heq] at hind
  have hv : vnPlus = formalDimension (chamberPosRoots lam) lam := by
    simpa [vnEquivariantIndex] using hind
  exact ⟨hmz, hind, hv, hv.symm ▸ hpos⟩
/-- General singular-wall vanishing when <lam, alpha> = 0 on any root in roots. -/
theorem formalDimension_eq_zero_of_rootWall {p q : ℕ}
    {roots : Finset (Fin (p + q) × Fin (p + q))} {lam : Fin (p + q) → ℝ}
    {α : Fin (p + q) × Fin (p + q)} (hα : α ∈ roots) (hwall : rootPairing ℝ lam α = 0) :
    chamberWeylRatio ℝ roots lam = 0 ∧ formalDimension roots lam = 0 := by
  have hn : weylNumerator ℝ roots lam = 0 := prod_eq_zero hα hwall
  simp [chamberWeylRatio, formalDimension, hn]
/-! ### Part 4: Multi-rank ground realizations (U(1, 1), U(2, 1), U(2, 2)) and sharpness -/
private theorem regOfDouble {p q : ℕ} {twoLam : Fin (p + q) → ℤ}
    (hinj : ∀ i j : Fin (p + q), twoLam i = twoLam j → i = j) :
    IsRegularHC (fun i => (twoLam i : ℝ) / 2) := by
  rw [isRegularHC_iff_injective]
  exact fun i j hij => hinj i j (Int.cast_injective (by linarith : (twoLam i : ℝ) = (twoLam j : ℝ)))
private theorem domOfDouble {p q : ℕ} {twoLam : Fin (p + q) → ℤ}
    (hdom : ∀ α ∈ posCompactRoots p q, 0 ≤ twoLam α.1 - twoLam α.2) :
    IsCompactDominant (fun i => (twoLam i : ℝ) / 2) := fun α hα => by
  have hz : (0 : ℝ) ≤ ((twoLam α.1 - twoLam α.2 : ℤ) : ℝ) := by exact_mod_cast hdom α hα
  simp only [rootPairing]
  push_cast at hz
  linarith
private theorem suffRegOfDouble {p q : ℕ} {twoLam : Fin (p + q) → ℤ}
    (hinj : ∀ i j : Fin (p + q), twoLam i = twoLam j → i = j)
    (hdom : ∀ α ∈ posCompactRoots p q, 0 ≤ twoLam α.1 - twoLam α.2)
    (hnc : ∀ β ∈ noncompactRoots p q, 0 < twoLam β.1 - twoLam β.2 →
      2 * (p * q : ℤ) < twoLam β.1 - twoLam β.2) :
    IsSufficientlyRegularHC p q (fun i => (twoLam i : ℝ) / 2) := by
  refine ⟨regOfDouble hinj, domOfDouble hdom, fun β hβ => ?_⟩
  obtain ⟨hmem, hpos⟩ := mem_filter.mp hβ
  have hlt : ((2 * (p * q : ℤ) : ℤ) : ℝ) < ((twoLam β.1 - twoLam β.2 : ℤ) : ℝ) :=
    Int.cast_lt.mpr (hnc β hmem (halfSubPos.mp hpos))
  simp only [rootPairing]
  push_cast at hlt
  linarith
private theorem eqPosRoots {p q : ℕ} (v : Fin (p + q) → ℤ) {S : Finset (Fin (p + q) × Fin (p + q))}
    (h : (allRoots p q).filter (fun α => 0 < v α.1 - v α.2) = S) :
    chamberPosRoots (fun i => (v i : ℝ) / 2) = S := (filter_congr fun _ _ => halfSubPos).trans h
private theorem eqNcRoots {p q : ℕ} (v : Fin (p + q) → ℤ) {S : Finset (Fin (p + q) × Fin (p + q))}
    (h : (noncompactRoots p q).filter (fun α => 0 < v α.1 - v α.2) = S) :
    chamberNoncompactPosRoots (fun i => (v i : ℝ) / 2) = S :=
  (filter_congr fun _ _ => halfSubPos).trans h
/-- Doubled Harish-Chandra parameter (3, -1) for a holomorphic discrete series of U(1, 1). -/
def u11HolomorphicDoubleHC : Fin (1 + 1) → ℤ := ![3, -1]
/-- Holomorphic discrete-series Harish-Chandra parameter (3/2, -1/2) of U(1, 1). -/
noncomputable def u11HolomorphicHC : Fin (1 + 1) → ℝ := fun i => (u11HolomorphicDoubleHC i : ℝ) / 2
/-- Antiholomorphic discrete-series Harish-Chandra parameter (-1/2, 3/2) of U(1, 1). -/
noncomputable def u11AntiholomorphicHC : Fin (1 + 1) → ℝ := fun i => ↑((![-1, 3] : Fin _ → ℤ) i) / 2
/-- Spinor twist parity and Harish-Chandra rho-parity witnesses for U(1, 1). -/
theorem u11Holomorphic_parity :
    IsSpinorParityTwisted 1 1 u11HolomorphicDoubleHC ∧
      IsHCParityAdmissible 1 1 u11HolomorphicDoubleHC :=
  ⟨fun i => Int.even_iff.mpr ((by decide :
      ∀ j : Fin (1 + 1), (u11HolomorphicDoubleHC j - twoRhoNoncompactStd 1 1 j) % 2 = 0) i),
   fun i => Int.even_iff.mpr ((by decide :
      ∀ j : Fin (1 + 1), (u11HolomorphicDoubleHC j - twoRhoTotal 1 1 j) % 2 = 0) i)⟩
/-- Regularity and sufficient regularity of both U(1, 1) ground Harish-Chandra parameters. -/
theorem u11_both_chambers_suffRegular :
    IsRegularHC u11HolomorphicHC ∧ IsSufficientlyRegularHC 1 1 u11HolomorphicHC ∧
      IsSufficientlyRegularHC 1 1 u11AntiholomorphicHC :=
  ⟨regOfDouble (by decide), suffRegOfDouble (by decide) (by decide) (by decide),
   suffRegOfDouble (by decide) (by decide) (by decide)⟩
/-- Exact chamber count 2 and Weyl ratio values 2 for both chambers of U(1, 1). -/
theorem u11_chambers_and_weylRatios :
    #(discreteChambers 1 1) = 2 ∧
      chamberWeylRatio ℝ (chamberPosRoots u11HolomorphicHC) u11HolomorphicHC = 2 ∧
      chamberWeylRatio ℝ (chamberPosRoots u11AntiholomorphicHC) u11AntiholomorphicHC = 2 := by
  have hr1 : chamberPosRoots u11HolomorphicHC = {(0, 1)} :=
    eqPosRoots u11HolomorphicDoubleHC (by decide)
  have hr2 : chamberPosRoots u11AntiholomorphicHC = {(1, 0)} :=
    eqPosRoots (p := 1) (q := 1) ![-1, 3] (by decide)
  have hfac : (∏ k : Fin (1 + 1), (1 / (Nat.factorial k.val : ℝ))) = 1 := by
    rw [Fin.prod_univ_succ, Fin.prod_univ_one]
    norm_num
  refine ⟨(card_discreteChambers 1 1).trans (by decide), ?_, ?_⟩
  · rw [chamberWeylRatio, hr1, hfac]
    simp only [weylNumerator, prod_singleton, rootPairing, u11HolomorphicHC, u11HolomorphicDoubleHC]
    norm_num
  · rw [chamberWeylRatio, hr2, hfac]
    simp only [weylNumerator, prod_singleton, rootPairing, u11AntiholomorphicHC]
    norm_num
/-- Holomorphic chamber Harish-Chandra parameter (6, 3, -1) of U(2, 1). -/
noncomputable def u21HolomorphicHC : Fin (2 + 1) → ℝ := fun i => ↑((![12, 6, -2] : Fin _ → ℤ) i) / 2
/-- Non-holomorphic middle discrete-series Harish-Chandra parameter (5, -3, 1) of U(2, 1). -/
noncomputable def u21MiddleHC : Fin (2 + 1) → ℝ := fun i => ↑((![10, -6, 2] : Fin _ → ℤ) i) / 2
/-- Antiholomorphic chamber Harish-Chandra parameter (2, -2, 6) of U(2, 1). -/
noncomputable def u21AntiholomorphicHC : Fin (2 + 1) → ℝ :=
  fun i => ↑((![4, -4, 12] : Fin _ → ℤ) i) / 2
/-- Compact dominance and sufficient regularity across all three chambers of U(2, 1). -/
theorem u21_all_three_chambers_suffRegular :
    IsCompactDominant u21MiddleHC ∧ IsSufficientlyRegularHC 2 1 u21HolomorphicHC ∧
      IsSufficientlyRegularHC 2 1 u21MiddleHC ∧ IsSufficientlyRegularHC 2 1 u21AntiholomorphicHC :=
  ⟨domOfDouble (by decide), suffRegOfDouble (by decide) (by decide) (by decide),
   suffRegOfDouble (by decide) (by decide) (by decide),
   suffRegOfDouble (by decide) (by decide) (by decide)⟩
/-- All choose(3, 2) = 3 chambers of U(2, 1), realizing the non-holomorphic middle chamber. -/
theorem u21_nonholomorphic_middle_chamber :
    #(discreteChambers 2 1) = 3 ∧ (0, 2) ∈ chamberNoncompactPosRoots u21MiddleHC ∧
      (2, 1) ∈ chamberNoncompactPosRoots u21MiddleHC ∧
      0 < formalDimension (chamberPosRoots u21MiddleHC) u21MiddleHC := by
  have hnc : chamberNoncompactPosRoots u21MiddleHC = {(0, 2), (2, 1)} :=
    eqNcRoots (p := 2) (q := 1) ![10, -6, 2] (by decide)
  exact ⟨(card_discreteChambers 2 1).trans (by decide), hnc ▸ by decide, hnc ▸ by decide,
    (atiyahCoveringIndex_eq_formalDimension u21_all_three_chambers_suffRegular.2.2.1.1).2.1⟩
/-- Alternating non-holomorphic discrete-series Harish-Chandra parameter of U(2, 2). -/
noncomputable def u22AlternatingHC : Fin (2 + 2) → ℝ :=
  fun i => ↑((![29, -1, 19, -21] : Fin _ → ℤ) i) / 2
/-- Sufficient regularity and choose(4, 2) = 6 chamber count for U(2, 2). -/
theorem u22_chambers_and_suffRegular :
    #(discreteChambers 2 2) = 6 ∧ IsSufficientlyRegularHC 2 2 u22AlternatingHC ∧
      0 < formalDimension (chamberPosRoots u22AlternatingHC) u22AlternatingHC := by
  have hsuff : IsSufficientlyRegularHC 2 2 u22AlternatingHC :=
    suffRegOfDouble (by decide) (by decide) (by decide)
  exact ⟨(card_discreteChambers 2 2).trans (by decide), hsuff,
    (atiyahCoveringIndex_eq_formalDimension hsuff.1).2.1⟩
/-- Singular Harish-Chandra wall parameter (-1/2, -1/2) on U(1, 1) (Sharpness Counterexample 1). -/
noncomputable def u11SingularWallHC : Fin (1 + 1) → ℝ := ![-1 / 2, -1 / 2]
/-- Sharpness 1: vanishing root pairing, Weyl ratio, and formal dimension on u11SingularWallHC. -/
theorem u11SingularWall_vanishing :
    rootPairing ℝ u11SingularWallHC (0, 1) = 0 ∧
      chamberWeylRatio ℝ (posStdRoots 1 1) u11SingularWallHC = 0 ∧
      formalDimension (posStdRoots 1 1) u11SingularWallHC = 0 := by
  have hw : rootPairing ℝ u11SingularWallHC (0, 1) = 0 := by simp [rootPairing, u11SingularWallHC]
  have hz := formalDimension_eq_zero_of_rootWall (by decide : (0, 1) ∈ posStdRoots 1 1) hw
  exact ⟨hw, hz.1, hz.2⟩
/-- Sharpness 1 companion: u11SingularWallHC fails Harish-Chandra regularity. -/
theorem u11SingularWall_not_regular : ¬ IsRegularHC u11SingularWallHC :=
  fun hreg => hreg (0, 1) (by decide) u11SingularWall_vanishing.1
/-- Near-wall regular parameter (1/2, -1/2) of U(1, 1) (Sharpness Counterexample 2a). -/
noncomputable def u11NearWallHC : Fin (1 + 1) → ℝ := fun i => ↑((![1, -1] : Fin _ → ℤ) i) / 2
/-- Near-wall regular middle parameter (1, -1, 0) of U(2, 1) (Sharpness Counterexample 2b). -/
noncomputable def u21NearWallMiddleHC : Fin (2 + 1) → ℝ :=
  fun i => ↑((![2, -2, 0] : Fin _ → ℤ) i) / 2
/-- Sharpness 2a: u11NearWallHC is regular yet has zero Parthasarathy gap on empty in I_-. -/
theorem u11NearWall_gap_zero :
    IsRegularHC u11NearWallHC ∧ ∅ ∈ minusSpinorSubsets u11NearWallHC ∧
      parthasarathyGap u11NearWallHC ∅ = 0 := by
  have hnc : chamberNoncompactPosRoots u11NearWallHC = {(0, 1)} :=
    eqNcRoots (p := 1) (q := 1) ![1, -1] (by decide)
  refine ⟨regOfDouble (by decide), by simp [minusSpinorSubsets, hnc], ?_⟩
  rw [parthasarathyGap]
  simp only [spinorShiftedWeight_sub_rhoNoncompact u11NearWallHC (empty_subset _), hnc,
    euclidNormSq, Fin.sum_univ_succ, sdiff_empty, sum_singleton, u11NearWallHC, rootVec]
  norm_num
/-- Sharpness 2a companion: u11NearWallHC fails IsSufficientlyRegularHC. -/
theorem u11NearWall_not_suffRegular : ¬ IsSufficientlyRegularHC 1 1 u11NearWallHC := fun hsuff =>
  (ne_of_gt (parthasarathyGap_pos_of_suffRegular hsuff u11NearWall_gap_zero.2.1))
    u11NearWall_gap_zero.2.2
/-- Sharpness 2b: u21NearWallMiddleHC is regular in the middle chamber yet has zero gap. -/
theorem u21NearWallMiddle_gap_zero :
    IsRegularHC u21NearWallMiddleHC ∧
      ({(2, 1)} : Finset (Fin (2 + 1) × Fin (2 + 1))) ∈ minusSpinorSubsets u21NearWallMiddleHC ∧
      parthasarathyGap u21NearWallMiddleHC {(2, 1)} = 0 := by
  have hnc : chamberNoncompactPosRoots u21NearWallMiddleHC = {(0, 2), (2, 1)} :=
    eqNcRoots (p := 2) (q := 1) ![2, -2, 0] (by decide)
  have hsdiff : chamberNoncompactPosRoots u21NearWallMiddleHC \ {(2, 1)} = {(0, 2)} :=
    hnc ▸ by decide
  have hsub : ({(2, 1)} : Finset (Fin (2 + 1) × Fin (2 + 1))) ⊆
      chamberNoncompactPosRoots u21NearWallMiddleHC := hnc ▸ by decide
  refine ⟨regOfDouble (by decide), by simp [minusSpinorSubsets, hsub, hsdiff], ?_⟩
  rw [parthasarathyGap]
  simp only [spinorShiftedWeight_sub_rhoNoncompact u21NearWallMiddleHC hsub, hsdiff, euclidNormSq,
    Fin.sum_univ_succ, sum_singleton, u21NearWallMiddleHC, rootVec]
  norm_num
/-- Sharpness 2b companion: u21NearWallMiddle_gap_zero refutes IsSufficientlyRegularHC. -/
theorem u21NearWallMiddle_not_suffRegular : ¬ IsSufficientlyRegularHC 2 1 u21NearWallMiddleHC :=
  fun hsuff => (ne_of_gt (parthasarathyGap_pos_of_suffRegular hsuff u21NearWallMiddle_gap_zero.2.1))
    u21NearWallMiddle_gap_zero.2.2
/-- Sharpness 3: chirality cancellation on U(2, 2) with half-spinor dimension 8. -/
theorem u22_chirality_cancellation :
    #(evenSpinorIndices 2 2) = 8 ∧ #(oddSpinorIndices 2 2) = 8 ∧
      untwistedSpinorVirtualRank 2 2 = 0 ∧
      LinearMap.trace ℂ (Finset (Fin 2 × Fin 2) → ℂ) (chiralityGrading 2 2) = 0 := by
  obtain ⟨heq, h2⟩ := card_evenSpinorIndices_eq_odd (p := 2) (q := 2) (by decide) (by decide)
  obtain ⟨hrank, htr⟩ := trace_chiralityGrading_eq_zero (p := 2) (q := 2) (by decide) (by decide)
  exact ⟨by omega, by omega, hrank, htr⟩

end RepresentationTheory.RealReductive.DiracIndexKernel
