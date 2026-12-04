module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Ring.InfiniteSum
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Fin.Tuple.NatAntidiagonal
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Finset.Powerset
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.Topology.Algebra.InfiniteSum.Constructions
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt
public import Mathlib.Topology.Algebra.InfiniteSum.Ring

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Explicit Schur Evaluation of Spherical Whittaker Functions on $\mathrm{GL}_n$
Division-free Jacobi-Trudi and Weyl alternant evaluations of unramified spherical Whittaker
functions on $\mathrm{GL}_n$ (Shintani 1976 and Casselman-Shalika 1980) and Rankin-Selberg series.
-/
@[expose] public section
namespace RepresentationTheory.PAdicGroups.SchurWhittakerEval
open scoped Matrix
/-! ### Dominant Torus Cocharacters, Shifts, and Weyl Half-Sum Pairing -/
/-- Dominant cocharacter condition $a_0 \ge a_1 \ge \dots \ge a_{n-1}$ on $\mathbb{Z}^n$. -/
def IsDominantCochar {n : ℕ} (a : Fin n → ℤ) : Prop := Antitone a
/-- Constructive decidability of `IsDominantCochar` on finite integer tuples. -/
scoped instance instDecidableIsDominantCochar {n : ℕ} (a : Fin n → ℤ) :
    Decidable (IsDominantCochar a) := inferInstanceAs (Decidable (Antitone a))
/-- Dominant nonnegative partition condition $a_0 \ge \dots \ge a_{n-1} \ge 0$. -/
def IsPartitionCochar {n : ℕ} (a : Fin n → ℤ) : Prop := Antitone a ∧ ∀ i : Fin n, 0 ≤ a i
/-- Total degree $\sum_{i=0}^{n-1} a_i$ corresponding to the determinant valuation. -/
def cocharWeight {n : ℕ} (a : Fin n → ℤ) : ℤ := ∑ i : Fin n, a i
/-- Uniform central cocharacter shift $a_i \mapsto a_i + c$ for $c \in \mathbb{Z}$. -/
def shiftCochar {n : ℕ} (c : ℤ) (a : Fin n → ℤ) : Fin n → ℤ := fun i ↦ a i + c
/-- Minuscule subset shift adding $1$ at each coordinate in $I \subseteq \mathrm{Fin}\, n$. -/
def minusculeShift {n : ℕ} (I : Finset (Fin n)) (a : Fin n → ℤ) : Fin n → ℤ :=
  fun i ↦ a i + if i ∈ I then 1 else 0
/-- Pairing $\sum_{0 \le i < j < n} (a_i - a_j)$ with the sum of positive roots. -/
def weylHalfSumPairing {n : ℕ} (a : Fin n → ℤ) : ℤ :=
  ∑ i : Fin n, ∑ j ∈ Finset.Ioi i, (a i - a j)
/-- The zero cocharacter lies in the dominant cone. -/
theorem isDominantCochar_zero (n : ℕ) : IsDominantCochar (0 : Fin n → ℤ) := fun _ _ _ ↦ le_refl 0
/-- The zero cocharacter is a dominant nonnegative partition. -/
theorem isPartitionCochar_zero (n : ℕ) : IsPartitionCochar (0 : Fin n → ℤ) :=
  ⟨isDominantCochar_zero n, fun _ ↦ le_refl 0⟩
/-- Evaluation of a shifted cocharacter at coordinate $i$. -/
@[scoped simp]
theorem shiftCochar_apply {n : ℕ} (c : ℤ) (a : Fin n → ℤ) (i : Fin n) :
    shiftCochar c a i = a i + c := rfl
/-- Uniform central shifts preserve and reflect dominance. -/
theorem isDominantCochar_shiftCochar_iff {n : ℕ} (c : ℤ) (a : Fin n → ℤ) :
    IsDominantCochar (shiftCochar c a) ↔ IsDominantCochar a :=
  ⟨fun h _ _ hij ↦ Int.le_of_add_le_add_right (h hij),
    fun h _ _ hij ↦ Int.add_le_add_right (h hij) c⟩
/-- Subtracting the minimum coordinate yields a dominant nonnegative partition. -/
theorem isPartitionCochar_shiftCochar_inf {n : ℕ} {a : Fin (n + 1) → ℤ} (ha : IsDominantCochar a) :
    IsPartitionCochar (shiftCochar (-Finset.univ.inf' Finset.univ_nonempty a) a) := by
  refine ⟨(isDominantCochar_shiftCochar_iff _ a).mpr ha, fun i ↦ ?_⟩
  have hle := Finset.inf'_le a (Finset.mem_univ i)
  simp only [shiftCochar_apply]
  omega
/-- Empty minuscule shift acts as the identity. -/
@[scoped simp]
theorem minusculeShift_empty {n : ℕ} (a : Fin n → ℤ) : minusculeShift ∅ a = a :=
  funext fun _ ↦ by simp [minusculeShift]
/-- Weight transformation under central and minuscule shifts. -/
theorem cocharWeight_shifts {n : ℕ} (c : ℤ) (I : Finset (Fin n)) (a : Fin n → ℤ) :
    cocharWeight (shiftCochar c a) = cocharWeight a + (n : ℤ) * c ∧
      cocharWeight (minusculeShift I a) = cocharWeight a + (I.card : ℤ) :=
  ⟨by simp [cocharWeight, shiftCochar, Finset.sum_add_distrib],
    by simp [cocharWeight, minusculeShift, Finset.sum_add_distrib]⟩
/-- The Weyl half-sum pairing is additive in the cocharacter. -/
theorem weylHalfSumPairing_add {n : ℕ} (a b : Fin n → ℤ) :
    weylHalfSumPairing (a + b) = weylHalfSumPairing a + weylHalfSumPairing b := by
  simp only [weylHalfSumPairing, Pi.add_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
/-- The Weyl half-sum pairing is invariant under uniform central shifts. -/
@[scoped simp]
theorem weylHalfSumPairing_shiftCochar {n : ℕ} (c : ℤ) (a : Fin n → ℤ) :
    weylHalfSumPairing (shiftCochar c a) = weylHalfSumPairing a := by
  simp only [weylHalfSumPairing, shiftCochar]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
/-- Linear weight expansion $\sum_{i < j} (a_i - a_j) = \sum_{i=0}^{n-1} (n - 1 - 2i) a_i$. -/
theorem weylHalfSumPairing_eq_linear_sum {n : ℕ} (a : Fin n → ℤ) :
    weylHalfSumPairing a = ∑ i : Fin n, ((n : ℤ) - 1 - 2 * (i : ℤ)) * a i := by
  unfold weylHalfSumPairing
  have hsplit : (∑ i : Fin n, ∑ j ∈ Finset.Ioi i, (a i - a j)) =
      (∑ i : Fin n, ∑ _j ∈ Finset.Ioi i, a i) - ∑ i : Fin n, ∑ j ∈ Finset.Ioi i, a j := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_sub_distrib _ _
  have hswap : (∑ i : Fin n, ∑ j ∈ Finset.Ioi i, a j) =
      ∑ j : Fin n, ∑ _i ∈ Finset.Iio j, a j := by
    trans ∑ i : Fin n, ∑ j : Fin n, if i < j then a j else 0
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_filter]
      exact congrArg₂ Finset.sum (Finset.ext fun _ ↦ by simp) rfl
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← Finset.sum_filter]
      exact congrArg₂ Finset.sum (Finset.ext fun _ ↦ by simp) rfl
  rw [hsplit, hswap, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_const, Finset.sum_const, Fin.card_Ioi, Fin.card_Iio, nsmul_eq_mul, nsmul_eq_mul]
  have hi : (i : ℕ) < n := i.isLt
  rw [show ((n - 1 - (i : ℕ) : ℕ) : ℤ) = (n : ℤ) - 1 - (i : ℤ) by omega]
  ring
private theorem exists_adjacent_lt_of_not_dominant {n : ℕ} {b : Fin n → ℤ}
    (hb : ¬ IsDominantCochar b) :
    ∃ (r : ℕ) (hr : r + 1 < n), b ⟨r, Nat.lt_of_succ_lt hr⟩ < b ⟨r + 1, hr⟩ := by
  by_contra hno
  push Not at hno
  refine hb fun i j hij ↦ ?_
  have hstep : ∀ (d r : ℕ) (hr : r + d < n),
      b ⟨r + d, hr⟩ ≤ b ⟨r, Nat.lt_of_le_of_lt (Nat.le_add_right r d) hr⟩ := fun d ↦
    Nat.recOn d (fun _ _ ↦ le_rfl) fun d ih r hr ↦
      (hno (r + d) hr).trans (ih r (Nat.lt_of_succ_lt hr))
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (show (i : ℕ) ≤ (j : ℕ) from hij)
  have hjd : (i : ℕ) + d < n := by omega
  have hres := hstep d i hjd
  rw [show (⟨(i : ℕ) + d, hjd⟩ : Fin n) = j from Fin.ext hd.symm,
    show (⟨(i : ℕ), Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hjd⟩ : Fin n) = i from
      Fin.ext rfl] at hres
  exact hres
/-! ### Complete Homogeneous and Elementary Symmetric Polynomials -/
/-- Complete homogeneous symmetric polynomial $h_m(\alpha) = \sum_{|e|=m} \alpha^e$. -/
def completeSymPoly {K : Type*} [CommRing K] {n : ℕ} (α : Fin n → K) (m : ℕ) : K :=
  ∑ e ∈ Finset.Nat.antidiagonalTuple n m, ∏ i : Fin n, α i ^ e i
/-- Integer-indexed extension $h_z(\alpha)$ vanishing for negative degree $z < 0$. -/
def completeSymInt {K : Type*} [CommRing K] {n : ℕ} (α : Fin n → K) : ℤ → K
  | Int.ofNat m => completeSymPoly α m
  | Int.negSucc _ => 0
/-- Elementary symmetric polynomial $e_k(\alpha) = \sum_{|I|=k} \prod_{i \in I} \alpha_i$. -/
def elemSymPoly {K : Type*} [CommRing K] {n : ℕ} (α : Fin n → K) (k : ℕ) : K :=
  ∑ I ∈ (Finset.univ : Finset (Fin n)).powersetCard k, ∏ i ∈ I, α i
/-- Degree-$0$ complete homogeneous symmetric polynomial equals $1$. -/
@[scoped simp]
theorem completeSymPoly_zero {K : Type*} [CommRing K] {n : ℕ} (α : Fin n → K) :
    completeSymPoly α 0 = 1 := by
  simp [completeSymPoly, Finset.Nat.antidiagonalTuple_zero_right]
private theorem completeSymPoly_succ_sub {K : Type*} [CommRing K] {n : ℕ}
    (α : Fin (n + 1) → K) (j : Fin (n + 1)) (m : ℕ) : completeSymPoly α (m + 1) =
      completeSymPoly (α ∘ j.succAbove) (m + 1) + α j * completeSymPoly α m := by
  unfold completeSymPoly
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.Nat.antidiagonalTuple (n + 1) (m + 1))
    (fun e ↦ e j = 0)]
  congr 1
  · refine Finset.sum_bij (fun e _ ↦ e ∘ j.succAbove) ?_
      (fun e₁ he₁ e₂ he₂ h ↦ funext fun k ↦ if hkj : k = j then
        hkj ▸ (Finset.mem_filter.mp he₁).2.trans (Finset.mem_filter.mp he₂).2.symm
        else (Fin.exists_succAbove_eq hkj).elim fun i hi ↦ hi ▸ congrFun h i) ?_ fun e he ↦ ?_
    · intro e he
      rw [Finset.mem_filter, Finset.Nat.mem_antidiagonalTuple] at he
      rw [Finset.Nat.mem_antidiagonalTuple]
      have hsum := Fin.sum_univ_succAbove e j
      dsimp only [Function.comp_apply]
      omega
    · intro d hd
      rw [Finset.Nat.mem_antidiagonalTuple] at hd
      refine ⟨Fin.insertNth (α := fun _ ↦ ℕ) j 0 d, ?_,
        funext fun i ↦ Fin.insertNth_apply_succAbove (α := fun _ ↦ ℕ) j 0 d i⟩
      rw [Finset.mem_filter, Finset.Nat.mem_antidiagonalTuple, Fin.sum_univ_succAbove _ j,
        Fin.insertNth_apply_same (α := fun _ ↦ ℕ) j 0 d,
        show (fun i ↦ Fin.insertNth (α := fun _ ↦ ℕ) j 0 d (j.succAbove i)) = d from
          funext fun i ↦ Fin.insertNth_apply_succAbove (α := fun _ ↦ ℕ) j 0 d i, hd]
      exact ⟨by omega, rfl⟩
    · rw [Fin.prod_univ_succAbove _ j, (Finset.mem_filter.mp he).2, pow_zero, one_mul]
      rfl
  · rw [Finset.mul_sum]
    have hupd_sum : ∀ (f : Fin (n + 1) → ℕ) (v : ℕ),
        (∑ i, Function.update f j v i) + f j = (∑ i, f i) + v := fun f v ↦ by
      rw [Fin.sum_univ_succAbove _ j, Fin.sum_univ_succAbove f j, Function.update_self,
        Finset.sum_congr rfl fun i _ ↦ Function.update_of_ne (Fin.succAbove_ne j i) v f]
      omega
    refine Finset.sum_bij (fun e _ ↦ Function.update e j (e j - 1)) ?_ ?_ ?_ fun e he ↦ ?_
    · intro e he
      rw [Finset.mem_filter, Finset.Nat.mem_antidiagonalTuple] at he
      rw [Finset.Nat.mem_antidiagonalTuple]
      have hs := hupd_sum e (e j - 1)
      omega
    · intro e₁ he₁ e₂ he₂ h
      rw [Finset.mem_filter] at he₁ he₂
      refine funext fun i ↦ if hij : i = j then ?_ else by
        simpa [Function.update_of_ne hij] using congrFun h i
      subst hij
      have hi := congrFun h i
      simp only [Function.update_self] at hi
      omega
    · intro d hd
      rw [Finset.Nat.mem_antidiagonalTuple] at hd
      refine ⟨Function.update d j (d j + 1), ?_, funext fun i ↦
        if hij : i = j then hij ▸ by simp else by simp [Function.update_of_ne hij]⟩
      rw [Finset.mem_filter, Finset.Nat.mem_antidiagonalTuple]
      have hs := hupd_sum d (d j + 1)
      exact ⟨by omega, by simp⟩
    · rw [Finset.mem_filter] at he
      have hpr : (∏ x : Fin n, α (j.succAbove x) ^ Function.update e j (e j - 1) (j.succAbove x)) =
          ∏ x : Fin n, α (j.succAbove x) ^ e (j.succAbove x) :=
        Finset.prod_congr rfl fun i _ ↦ by rw [Function.update_of_ne (Fin.succAbove_ne j i)]
      rw [Fin.prod_univ_succAbove (fun i ↦ α i ^ e i) j,
        Fin.prod_univ_succAbove (fun i ↦ α i ^ Function.update e j (e j - 1) i) j,
        Function.update_self, hpr, ← mul_assoc, ← pow_succ', show e j - 1 + 1 = e j by omega]
/-- Degree-$1$ complete homogeneous symmetric polynomial equals $\sum_i \alpha_i$. -/
theorem completeSymPoly_one {K : Type*} [CommRing K] :
    ∀ {n : ℕ} (α : Fin n → K), completeSymPoly α 1 = ∑ i : Fin n, α i
  | 0, α => by simp [completeSymPoly]
  | _ + 1, α => by
    rw [completeSymPoly_succ_sub α 0 0, completeSymPoly_zero, mul_one, Fin.succAbove_zero,
      completeSymPoly_one (α ∘ Fin.succ), Fin.sum_univ_succ, add_comm]
    rfl
/-- Permutation invariance of complete homogeneous symmetric polynomials. -/
theorem completeSymPoly_perm {K : Type*} [CommRing K] {n : ℕ} (σ : Equiv.Perm (Fin n))
    (α : Fin n → K) (m : ℕ) : completeSymPoly (α ∘ σ) m = completeSymPoly α m :=
  Finset.sum_bij (fun e _ ↦ e ∘ σ.symm)
    (fun e he ↦ Finset.Nat.mem_antidiagonalTuple.mpr
      ((Equiv.sum_comp σ.symm e).trans (Finset.Nat.mem_antidiagonalTuple.mp he)))
    (fun _ _ _ _ h ↦ funext fun i ↦ by simpa using congrFun h (σ i))
    (fun e he ↦ ⟨e ∘ σ, Finset.Nat.mem_antidiagonalTuple.mpr
      ((Equiv.sum_comp σ e).trans (Finset.Nat.mem_antidiagonalTuple.mp he)),
      funext fun _ ↦ by simp⟩)
    (fun e _ ↦ (Finset.prod_congr rfl fun _ _ ↦ by simp).trans
      (Equiv.prod_comp σ fun j ↦ α j ^ e (σ.symm j)))
/-- Evaluation of `completeSymInt` on natural casts. -/
@[scoped simp]
theorem completeSymInt_natCast {K : Type*} [CommRing K] {n : ℕ} (α : Fin n → K) (m : ℕ) :
    completeSymInt α (m : ℤ) = completeSymPoly α m := rfl
/-- Vanishing of `completeSymInt` at negative integers. -/
theorem completeSymInt_of_lt_zero {K : Type*} [CommRing K] {n : ℕ} (α : Fin n → K) :
    ∀ {z : ℤ}, z < 0 → completeSymInt α z = 0
  | Int.ofNat m, hz => absurd hz (Int.not_lt.mpr (Int.natCast_nonneg m))
  | Int.negSucc _, _ => rfl
/-- Permutation invariance of `completeSymInt`. -/
theorem completeSymInt_perm {K : Type*} [CommRing K] {n : ℕ} (σ : Equiv.Perm (Fin n))
    (α : Fin n → K) : ∀ z : ℤ, completeSymInt (α ∘ σ) z = completeSymInt α z
  | Int.ofNat m => completeSymPoly_perm σ α m
  | Int.negSucc _ => rfl
private theorem map_completeSymPoly {K L : Type*} [CommRing K] [CommRing L] (f : K →+* L)
    {n : ℕ} (α : Fin n → K) (m : ℕ) : f (completeSymPoly α m) = completeSymPoly (f ∘ α) m := by
  simp [completeSymPoly, map_sum, map_prod]
private theorem map_completeSymInt {K L : Type*} [CommRing K] [CommRing L] (f : K →+* L)
    {n : ℕ} (α : Fin n → K) : ∀ z : ℤ, f (completeSymInt α z) = completeSymInt (f ∘ α) z
  | Int.ofNat m => map_completeSymPoly f α m
  | Int.negSucc _ => by simp [completeSymInt]
private theorem map_elemSymPoly {K L : Type*} [CommRing K] [CommRing L] (f : K →+* L)
    {n : ℕ} (α : Fin n → K) (k : ℕ) : f (elemSymPoly α k) = elemSymPoly (f ∘ α) k := by
  simp [elemSymPoly, map_sum, map_prod]
/-- Degree-$0$ elementary symmetric polynomial equals $1$. -/
@[scoped simp]
theorem elemSymPoly_zero {K : Type*} [CommRing K] {n : ℕ} (α : Fin n → K) :
    elemSymPoly α 0 = 1 := by simp [elemSymPoly]
/-- Degree-$1$ and top-degree evaluations of `elemSymPoly`. -/
theorem elemSymPoly_one_and_top {K : Type*} [CommRing K] {n : ℕ} (α : Fin n → K) :
    elemSymPoly α 1 = (∑ i : Fin n, α i) ∧ elemSymPoly α n = ∏ i : Fin n, α i := by
  refine ⟨by simp [elemSymPoly, Finset.powersetCard_one], ?_⟩
  unfold elemSymPoly
  rw [show (Finset.univ : Finset (Fin n)).powersetCard n = {Finset.univ} by
    simpa using Finset.powersetCard_self (Finset.univ : Finset (Fin n)), Finset.sum_singleton]
/-- Permutation invariance of elementary symmetric polynomials. -/
theorem elemSymPoly_perm {K : Type*} [CommRing K] {n : ℕ} (σ : Equiv.Perm (Fin n))
    (α : Fin n → K) (k : ℕ) : elemSymPoly (α ∘ σ) k = elemSymPoly α k :=
  Finset.sum_bij (fun I _ ↦ I.map σ.toEmbedding)
    (fun _ hI ↦ Finset.mem_powersetCard.mpr
      ⟨Finset.subset_univ _, (Finset.card_map _).trans (Finset.mem_powersetCard.mp hI).2⟩)
    (fun I₁ _ I₂ _ h ↦ Finset.ext fun x ↦ by
      have hx : σ x ∈ I₁.map σ.toEmbedding ↔ σ x ∈ I₂.map σ.toEmbedding := by rw [h]
      simpa using hx)
    (fun J hJ ↦ ⟨J.map σ.symm.toEmbedding, Finset.mem_powersetCard.mpr
      ⟨Finset.subset_univ _, (Finset.card_map _).trans (Finset.mem_powersetCard.mp hJ).2⟩,
      Finset.ext fun _ ↦ by simp⟩)
    (fun I _ ↦ (Finset.prod_map I σ.toEmbedding α).symm)
private theorem completeSymInt_sub_mul_succAbove {K : Type*} [CommRing K] {n : ℕ}
    (α : Fin (n + 1) → K) (j : Fin (n + 1)) : ∀ z : ℤ,
    completeSymInt α z - α j * completeSymInt α (z - 1) = completeSymInt (α ∘ j.succAbove) z
  | Int.ofNat 0 => by
    rw [show completeSymInt α ((Int.ofNat 0) - 1) = 0 from rfl]
    simp [completeSymInt]
  | Int.ofNat (m + 1) => by
    change completeSymPoly α (m + 1) - α j * completeSymInt α (((m + 1 : ℕ) : ℤ) - 1) =
      completeSymPoly (α ∘ j.succAbove) (m + 1)
    rw [show ((m + 1 : ℕ) : ℤ) - 1 = (m : ℤ) by omega, completeSymInt_natCast,
      completeSymPoly_succ_sub α j m]
    ring
  | Int.negSucc m => by
    rw [completeSymInt_of_lt_zero α (Int.negSucc_lt_zero m), completeSymInt_of_lt_zero α (by omega),
      completeSymInt_of_lt_zero (α ∘ j.succAbove) (Int.negSucc_lt_zero m)]
    ring
private theorem elemSymPoly_succ_zero {K : Type*} [CommRing K] {k : ℕ}
    (β : Fin (k + 1) → K) (s : ℕ) : elemSymPoly β (s + 1) =
      elemSymPoly (β ∘ Fin.succ) (s + 1) + (β 0) * elemSymPoly (β ∘ Fin.succ) s := by
  unfold elemSymPoly
  have huniv : (Finset.univ : Finset (Fin (k + 1))) =
      insert (0 : Fin (k + 1)) ((Finset.univ : Finset (Fin k)).map (Fin.succEmb k)) :=
    Finset.ext fun x ↦ Fin.cases (by simp) (fun _ ↦ by simp) x
  have hnotmem : (0 : Fin (k + 1)) ∉ (Finset.univ : Finset (Fin k)).map (Fin.succEmb k) := by simp
  rw [huniv, Finset.powersetCard_succ_insert hnotmem,
    Finset.sum_union (Finset.disjoint_left.mpr fun I hI₁ hI₂ ↦ by
      obtain ⟨J, _, rfl⟩ := Finset.mem_image.mp hI₂
      exact hnotmem ((Finset.mem_powersetCard.mp hI₁).1 (Finset.mem_insert_self 0 J)))]
  congr 1
  · rw [Finset.powersetCard_map, Finset.sum_map]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp [Finset.mapEmbedding_apply]
  · rw [Finset.sum_image fun J₁ hJ₁ J₂ hJ₂ heq ↦ by
      rw [Finset.mem_coe, Finset.mem_powersetCard] at hJ₁ hJ₂
      simpa [Finset.erase_insert fun h0 ↦ hnotmem (hJ₁.1 h0),
        Finset.erase_insert fun h0 ↦ hnotmem (hJ₂.1 h0)] using congrArg (·.erase 0) heq,
      Finset.powersetCard_map, Finset.sum_map, Finset.mul_sum]
    refine Finset.sum_congr rfl fun J _ ↦ ?_
    change ∏ i ∈ insert (0 : Fin (k + 1)) (J.map (Fin.succEmb k)), β i =
      (β 0) * ∏ i ∈ J, (β ∘ Fin.succ) i
    rw [Finset.prod_insert fun hmem ↦
      hnotmem (Finset.map_subset_map.mpr (Finset.subset_univ J) hmem), Finset.prod_map]
    rfl
private theorem elemSymPoly_eq_zero_of_gt {K : Type*} [CommRing K] {k s : ℕ}
    (β : Fin k → K) (hks : k < s) : elemSymPoly β s = 0 := by
  unfold elemSymPoly
  rw [Finset.powersetCard_eq_empty.mpr (by simpa using hks), Finset.sum_empty]
private theorem alternating_complete_elem_eq_zero {K : Type*} [CommRing K] :
    ∀ {k : ℕ} (β : Fin k → K) {d : ℕ}, 0 < d → ∑ s ∈ Finset.range (k + 1),
      (-1 : K) ^ s * completeSymInt β ((d : ℤ) - (s : ℤ)) * elemSymPoly β s = 0
  | 0, β, d, hd => by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
    rw [Finset.sum_range_one]
    change ((-1 : K) ^ 0) * completeSymPoly β (m + 1) * elemSymPoly β 0 = 0
    simp [completeSymPoly]
  | k + 1, β, d, hd => by
    rw [Finset.sum_range_succ']
    simp only [pow_zero, one_mul, Nat.cast_zero, sub_zero, elemSymPoly_zero, mul_one]
    have hsplit : (∑ s ∈ Finset.range (k + 1),
          (-1 : K) ^ (s + 1) * completeSymInt β ((d : ℤ) - ↑(s + 1)) * elemSymPoly β (s + 1)) =
        (∑ s ∈ Finset.range (k + 1), (-1 : K) ^ (s + 1) * completeSymInt β ((d : ℤ) - ↑(s + 1)) *
          elemSymPoly (β ∘ Fin.succ) (s + 1)) +
        ∑ s ∈ Finset.range (k + 1), (-1 : K) ^ (s + 1) * completeSymInt β ((d : ℤ) - ↑(s + 1)) *
          ((β 0) * elemSymPoly (β ∘ Fin.succ) s) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [elemSymPoly_succ_zero β s]
      ring
    rw [hsplit, Finset.sum_range_succ,
      elemSymPoly_eq_zero_of_gt (β ∘ Fin.succ) (Nat.lt_succ_self k), mul_zero, add_zero]
    have hfirst : (∑ x ∈ Finset.range k, (-1 : K) ^ (x + 1) *
          completeSymInt β ((d : ℤ) - ↑(x + 1)) * elemSymPoly (β ∘ Fin.succ) (x + 1)) +
        completeSymInt β (d : ℤ) = ∑ s ∈ Finset.range (k + 1),
          (-1 : K) ^ s * completeSymInt β ((d : ℤ) - (s : ℤ)) * elemSymPoly (β ∘ Fin.succ) s := by
      rw [Finset.sum_range_succ']
      simp
    have hstep : (∑ s ∈ Finset.range (k + 1), (-1 : K) ^ s * completeSymInt β ((d : ℤ) - (s : ℤ)) *
          elemSymPoly (β ∘ Fin.succ) s) +
        ∑ s ∈ Finset.range (k + 1), (-1 : K) ^ (s + 1) * completeSymInt β ((d : ℤ) - ↑(s + 1)) *
          ((β 0) * elemSymPoly (β ∘ Fin.succ) s) = ∑ s ∈ Finset.range (k + 1), (-1 : K) ^ s *
          completeSymInt (β ∘ Fin.succ) ((d : ℤ) - (s : ℤ)) * elemSymPoly (β ∘ Fin.succ) s := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      have hsucc := completeSymInt_sub_mul_succAbove β 0 ((d : ℤ) - (s : ℤ))
      rw [Fin.succAbove_zero] at hsucc
      rw [show (d : ℤ) - ↑(s + 1) = (d : ℤ) - (s : ℤ) - 1 by omega, pow_succ, ← hsucc]
      ring
    linear_combination hfirst + hstep + alternating_complete_elem_eq_zero (β ∘ Fin.succ) hd
private theorem sum_completeSymInt_elemSymPoly_succAbove {K : Type*} [CommRing K] {m : ℕ}
    (α : Fin (m + 1) → K) (j : Fin (m + 1)) : ∀ M : ℕ, ∑ s ∈ Finset.range (m + 1),
      (-1 : K) ^ s * completeSymInt α ((M : ℤ) - (s : ℤ)) *
        elemSymPoly (α ∘ j.succAbove) s = α j ^ M
  | 0 => by
    rw [Finset.sum_range_succ', Finset.sum_eq_zero fun s _ ↦ by
      rw [completeSymInt_of_lt_zero α (by omega), mul_zero, zero_mul]]
    simp [completeSymInt]
  | M + 1 => by
    have hdiff : (∑ s ∈ Finset.range (m + 1), (-1 : K) ^ s *
          completeSymInt α (((M + 1 : ℕ) : ℤ) - (s : ℤ)) * elemSymPoly (α ∘ j.succAbove) s) -
        α j * (∑ s ∈ Finset.range (m + 1), (-1 : K) ^ s * completeSymInt α ((M : ℤ) - (s : ℤ)) *
          elemSymPoly (α ∘ j.succAbove) s) = ∑ s ∈ Finset.range (m + 1), (-1 : K) ^ s *
          completeSymInt (α ∘ j.succAbove) (((M + 1 : ℕ) : ℤ) - (s : ℤ)) *
          elemSymPoly (α ∘ j.succAbove) s := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      have hrec := completeSymInt_sub_mul_succAbove α j (((M + 1 : ℕ) : ℤ) - (s : ℤ))
      rw [show ((M + 1 : ℕ) : ℤ) - (s : ℤ) - 1 = (M : ℤ) - (s : ℤ) by omega] at hrec
      rw [← hrec]
      ring
    rw [alternating_complete_elem_eq_zero (α ∘ j.succAbove) (Nat.succ_pos M)] at hdiff
    rw [sub_eq_zero.mp hdiff, sum_completeSymInt_elemSymPoly_succAbove α j M, pow_succ']
/-! ### Jacobi-Trudi Schur Polynomials, Weyl Alternants, and Pieri Recurrence -/
/-- Jacobi-Trudi matrix $(h_{a_i - i + j}(\alpha))_{0 \le i, j < n}$. -/
def jacobiTrudiMatrix {K : Type*} [CommRing K] {n : ℕ} (a : Fin n → ℤ)
    (α : Fin n → K) : Matrix (Fin n) (Fin n) K :=
  Matrix.of fun i j ↦ completeSymInt α (a i - (i : ℤ) + (j : ℤ))
/-- Division-free Schur polynomial $s_a(\alpha) = \det(h_{a_i - i + j}(\alpha))$. -/
def schurPoly {K : Type*} [CommRing K] {n : ℕ} (a : Fin n → ℤ) (α : Fin n → K) : K :=
  (jacobiTrudiMatrix a α).det
/-- Descending Vandermonde matrix $(\alpha_j^{n - 1 - i})_{0 \le i, j < n}$. -/
def vandermondeDescMatrix {K : Type*} [CommRing K] {n : ℕ}
    (α : Fin n → K) : Matrix (Fin n) (Fin n) K :=
  Matrix.of fun i j ↦ α j ^ (n - 1 - (i : ℕ))
/-- Polynomial Weyl alternant matrix $(\alpha_j^{\lambda_i + n - 1 - i})_{0 \le i, j < n}$. -/
def weylAlternantNatMatrix {K : Type*} [CommRing K] {n : ℕ} (lam : Fin n → ℕ)
    (α : Fin n → K) : Matrix (Fin n) (Fin n) K :=
  Matrix.of fun i j ↦ α j ^ (lam i + (n - 1 - (i : ℕ)))
/-- Determinant of the Jacobi-Trudi matrix at the zero cocharacter equals $1$. -/
@[scoped simp]
theorem jacobiTrudiMatrix_zero_det {K : Type*} [CommRing K] {n : ℕ} (α : Fin n → K) :
    (jacobiTrudiMatrix 0 α).det = 1 := by
  have htri : (jacobiTrudiMatrix 0 α).IsUpperTriangular := fun i j hij ↦ by
    simp only [jacobiTrudiMatrix, Matrix.of_apply, Pi.zero_apply]
    have hij_nat : (j : ℕ) < (i : ℕ) := hij
    exact completeSymInt_of_lt_zero α (by omega)
  rw [Matrix.det_of_isUpperTriangular htri]
  exact Finset.prod_eq_one fun _ _ ↦ by simp [jacobiTrudiMatrix, completeSymInt]
/-- Normalization $s_0(\alpha) = 1$ at the zero cocharacter. -/
@[scoped simp]
theorem schurPoly_zero {K : Type*} [CommRing K] {n : ℕ} (α : Fin n → K) :
    schurPoly 0 α = 1 := jacobiTrudiMatrix_zero_det α
/-- Single-row Schur polynomial $s_{(m, 0, \dots, 0)}(\alpha) = h_m(\alpha)$ for $n \ge 1$. -/
theorem schurPoly_singleRow {K : Type*} [CommRing K] {n : ℕ} (hn : 0 < n) (m : ℕ)
    (α : Fin n → K) : schurPoly (Pi.single ⟨0, hn⟩ (m : ℤ)) α = completeSymPoly α m := by
  unfold schurPoly
  have htri : (jacobiTrudiMatrix (Pi.single ⟨0, hn⟩ (m : ℤ)) α).IsUpperTriangular :=
    fun i j hij ↦ by
      simp only [jacobiTrudiMatrix, Matrix.of_apply]
      have hij_nat : (j : ℕ) < (i : ℕ) := hij
      rw [Pi.single_eq_of_ne (Fin.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le j) hij_nat))]
      exact completeSymInt_of_lt_zero α (by omega)
  rw [Matrix.det_of_isUpperTriangular htri, Finset.prod_eq_single ⟨0, hn⟩
    (fun i _ hi0 ↦ by simp [jacobiTrudiMatrix, Pi.single_eq_of_ne hi0, completeSymInt])
    (fun hmem ↦ False.elim (hmem (Finset.mem_univ _)))]
  simp [jacobiTrudiMatrix]
/-- Symmetric group invariance $s_a(\alpha \circ \sigma) = s_a(\alpha)$ of `schurPoly`. -/
theorem schurPoly_perm {K : Type*} [CommRing K] {n : ℕ} (σ : Equiv.Perm (Fin n))
    (a : Fin n → ℤ) (α : Fin n → K) : schurPoly a (α ∘ σ) = schurPoly a α :=
  congrArg Matrix.det (Matrix.ext fun i j ↦ completeSymInt_perm σ α (a i - (i : ℤ) + (j : ℤ)))
/-- RingHom functoriality of `schurPoly`. -/
theorem map_schurPoly {K L : Type*} [CommRing K] [CommRing L] (f : K →+* L)
    {n : ℕ} (a : Fin n → ℤ) (α : Fin n → K) : f (schurPoly a α) = schurPoly a (f ∘ α) :=
  (f.map_det _).trans (congrArg Matrix.det
    (Matrix.ext fun _ _ ↦ by simp [jacobiTrudiMatrix, map_completeSymInt]))
/-- At $\lambda = 0$, the polynomial Weyl alternant matrix is the descending Vandermonde. -/
@[scoped simp]
theorem weylAlternantNatMatrix_zero {K : Type*} [CommRing K] {n : ℕ} (α : Fin n → K) :
    weylAlternantNatMatrix 0 α = vandermondeDescMatrix α :=
  Matrix.ext fun _ _ ↦ by simp [weylAlternantNatMatrix, vandermondeDescMatrix]
private theorem vandermondeDescMatrix_eq_reindex {K : Type*} [CommRing K] {n : ℕ}
    (α : Fin n → K) : vandermondeDescMatrix α =
      Matrix.reindex Fin.revPerm Fin.revPerm ((Matrix.vandermonde (α ∘ Fin.revPerm))ᵀ) :=
  Matrix.ext fun _ _ ↦ by
    simp [vandermondeDescMatrix, Matrix.reindex_apply, Matrix.submatrix_apply,
      Matrix.vandermonde_apply, Fin.val_rev, Nat.sub_sub, Nat.add_comm]
/-- Product formula $\det(\alpha_j^{n-1-i}) = \prod_{i < j} (\alpha_i - \alpha_j)$. -/
theorem vandermondeDescMatrix_det {K : Type*} [CommRing K] {n : ℕ} (α : Fin n → K) :
    (vandermondeDescMatrix α).det = ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (α i - α j) := by
  rw [vandermondeDescMatrix_eq_reindex α, Matrix.det_reindex_self, Matrix.det_transpose,
    Matrix.det_vandermonde]
  have hpf : ∀ (f : Fin n → Fin n → K), (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, f i j) =
      ∏ p ∈ (Finset.univ : Finset (Fin n × Fin n)).filter (fun p ↦ p.1 < p.2), f p.1 p.2 := by
    intro f
    rw [Finset.prod_filter, Fintype.prod_prod_type]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [← Finset.prod_filter]
    exact congrArg₂ Finset.prod (Finset.ext fun _ ↦ by simp) rfl
  rw [hpf (fun i j ↦ (α ∘ Fin.revPerm) j - (α ∘ Fin.revPerm) i), hpf (fun i j ↦ α i - α j)]
  refine Finset.prod_bij (fun p _ ↦ (Fin.rev p.2, Fin.rev p.1))
    (fun p hp ↦ Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, Fin.rev_lt_rev.mpr (Finset.mem_filter.mp hp).2⟩)
    (fun _ _ _ _ h ↦ Prod.ext (Fin.rev_inj.mp (congrArg Prod.snd h))
      (Fin.rev_inj.mp (congrArg Prod.fst h)))
    (fun q hq ↦ ⟨(Fin.rev q.2, Fin.rev q.1), Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, Fin.rev_lt_rev.mpr (Finset.mem_filter.mp hq).2⟩,
      Prod.ext (Fin.rev_rev q.1) (Fin.rev_rev q.2)⟩)
    (fun _ _ ↦ by simp)
/-- Nonvanishing of the descending Vandermonde determinant over an integral domain. -/
theorem vandermondeDescMatrix_det_ne_zero_iff {K : Type*} [CommRing K] [IsDomain K]
    {n : ℕ} {α : Fin n → K} : (vandermondeDescMatrix α).det ≠ 0 ↔ Function.Injective α := by
  rw [vandermondeDescMatrix_eq_reindex α, Matrix.det_reindex_self, Matrix.det_transpose,
    Matrix.det_vandermonde_ne_zero_iff]
  exact ⟨fun h x y hxy ↦ Fin.revPerm.injective (h (by simpa using hxy)),
    fun h x y hxy ↦ Fin.revPerm.injective (h hxy)⟩
private def cofactorVandermonde {K : Type*} [CommRing K] :
    {n : ℕ} → (Fin n → K) → Matrix (Fin n) (Fin n) K
  | 0, _ => 0
  | m + 1, α =>
    Matrix.of fun k j ↦ (-1 : K) ^ (m - (k : ℕ)) * elemSymPoly (α ∘ j.succAbove) (m - (k : ℕ))
private theorem jacobiTrudi_mul_cofactorVandermonde {K : Type*} [CommRing K] :
    ∀ {n : ℕ} (lam : Fin n → ℕ) (α : Fin n → K),
      jacobiTrudiMatrix (fun i ↦ (lam i : ℤ)) α * cofactorVandermonde α =
        weylAlternantNatMatrix lam α
  | 0, _, _ => Subsingleton.elim _ _
  | m + 1, lam, α => Matrix.ext fun i j ↦ by
    simp only [Matrix.mul_apply, jacobiTrudiMatrix, cofactorVandermonde, Matrix.of_apply,
      weylAlternantNatMatrix]
    rw [← Equiv.sum_comp Fin.revPerm]
    have hsum_range : (∑ k : Fin (m + 1),
          completeSymInt α ((lam i : ℤ) - (i : ℤ) + ((Fin.revPerm k : Fin (m + 1)) : ℤ)) *
            ((-1 : K) ^ (m - ((Fin.revPerm k : Fin (m + 1)) : ℕ)) *
              elemSymPoly (α ∘ j.succAbove) (m - ((Fin.revPerm k : Fin (m + 1)) : ℕ)))) =
        ∑ s ∈ Finset.range (m + 1), (-1 : K) ^ s *
          completeSymInt α (((lam i + (m - (i : ℕ)) : ℕ) : ℤ) - (s : ℤ)) *
          elemSymPoly (α ∘ j.succAbove) s := by
      rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      have hs : (s : ℕ) ≤ m := Nat.le_of_lt_succ s.isLt
      have hi : (i : ℕ) ≤ m := Nat.le_of_lt_succ i.isLt
      have hrev : ((Fin.revPerm s : Fin (m + 1)) : ℕ) = m - (s : ℕ) := by simp [Fin.val_rev]
      have hcast : (lam i : ℤ) - (i : ℤ) + ((Fin.revPerm s : Fin (m + 1)) : ℤ) =
          ((lam i + (m - (i : ℕ)) : ℕ) : ℤ) - (s : ℤ) := hrev ▸ by omega
      rw [show m - ((Fin.revPerm s : Fin (m + 1)) : ℕ) = (s : ℕ) by omega, hcast]
      ring
    rw [hsum_range]
    simpa [Nat.add_sub_cancel] using
      sum_completeSymInt_elemSymPoly_succAbove α j (lam i + (m - (i : ℕ)))
/-- Division-free polynomial equivalence $\det A(\lambda) = s_\lambda(\alpha) \det A(0)$. -/
theorem weylAlternantNatMatrix_det {K : Type*} [CommRing K] {n : ℕ}
    (lam : Fin n → ℕ) (α : Fin n → K) : (weylAlternantNatMatrix lam α).det =
      schurPoly (fun i ↦ (lam i : ℤ)) α * (vandermondeDescMatrix α).det := by
  have h0 := congrArg Matrix.det (jacobiTrudi_mul_cofactorVandermonde (0 : Fin n → ℕ) α)
  rw [Matrix.det_mul, show (fun i : Fin n ↦ ((0 : Fin n → ℕ) i : ℤ)) = 0 from rfl,
    jacobiTrudiMatrix_zero_det, one_mul, weylAlternantNatMatrix_zero] at h0
  have hlam := congrArg Matrix.det (jacobiTrudi_mul_cofactorVandermonde lam α)
  rw [Matrix.det_mul, h0] at hlam
  exact hlam.symm
/-- Regular Weyl alternant quotient formula over any field. -/
theorem schurPoly_eq_weylAlternantNat_div {K : Type*} [Field K] {n : ℕ}
    (lam : Fin n → ℕ) {α : Fin n → K} (hα : Function.Injective α) :
    schurPoly (fun i ↦ (lam i : ℤ)) α =
      (weylAlternantNatMatrix lam α).det / (vandermondeDescMatrix α).det := by
  rw [weylAlternantNatMatrix_det lam α,
    mul_div_cancel_right₀ _ (vandermondeDescMatrix_det_ne_zero_iff.mpr hα)]
/-- Shift equivariance of `schurPoly` over any commutative ring. -/
theorem schurPoly_shift_nat {K : Type*} [CommRing K] {n : ℕ}
    (lam : Fin n → ℕ) (r : ℕ) (α : Fin n → K) :
    schurPoly (shiftCochar (r : ℤ) fun i ↦ (lam i : ℤ)) α =
      (∏ j : Fin n, α j) ^ r * schurPoly (fun i ↦ (lam i : ℤ)) α := by
  let X : Fin n → MvPolynomial (Fin n) ℤ := MvPolynomial.X
  have hdet_ne : (vandermondeDescMatrix X).det ≠ 0 :=
    vandermondeDescMatrix_det_ne_zero_iff.mpr MvPolynomial.X_injective
  have hcol : weylAlternantNatMatrix (fun i ↦ lam i + r) X =
      weylAlternantNatMatrix lam X * Matrix.diagonal (fun j ↦ X j ^ r) :=
    Matrix.ext fun _ _ ↦ by
      simp only [weylAlternantNatMatrix, Matrix.of_apply, Matrix.mul_diagonal]
      rw [pow_add, pow_add]
      ring
  have hds := congrArg Matrix.det hcol
  rw [Matrix.det_mul, Matrix.det_diagonal, weylAlternantNatMatrix_det (fun i ↦ lam i + r) X,
    weylAlternantNatMatrix_det lam X, Finset.prod_pow] at hds
  have huniv : schurPoly (fun i ↦ ((lam i + r : ℕ) : ℤ)) X =
      (∏ j : Fin n, X j) ^ r * schurPoly (fun i ↦ (lam i : ℤ)) X :=
    mul_right_cancel₀ hdet_ne (hds.trans (by ring))
  let ev : MvPolynomial (Fin n) ℤ →+* K := MvPolynomial.eval₂Hom (Int.castRingHom K) α
  have hev := congrArg ev huniv
  have hcomp : ev ∘ X = α := funext fun j ↦ by simp [ev, X]
  rw [map_schurPoly ev _ X, map_mul, map_pow, map_prod, map_schurPoly ev _ X, hcomp,
    show (∏ x : Fin n, ev (X x)) = ∏ j : Fin n, α j from
      Finset.prod_congr rfl fun _ _ ↦ by simp [ev, X]] at hev
  rwa [show (shiftCochar (r : ℤ) fun i ↦ (lam i : ℤ)) = fun i ↦ ((lam i + r : ℕ) : ℤ) from
    funext fun _ ↦ by simp [shiftCochar]]
private theorem weylAlternantNatMatrix_mul_elemSymPoly {K : Type*} [CommRing K] {n : ℕ}
    (lam : Fin n → ℕ) (α : Fin n → K) (k : ℕ) :
    elemSymPoly α k * (weylAlternantNatMatrix lam α).det =
      ∑ I ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
        (weylAlternantNatMatrix (fun i ↦ lam i + if i ∈ I then 1 else 0) α).det := by
  rw [← Matrix.det_transpose]
  simp_rw [← Matrix.det_transpose (weylAlternantNatMatrix _ α)]
  simp only [Matrix.det_apply, Matrix.transpose_apply, weylAlternantNatMatrix, Matrix.of_apply]
  rw [Finset.mul_sum]
  have hterm : ∀ σ : Equiv.Perm (Fin n), elemSymPoly α k *
        (Equiv.Perm.sign σ • ∏ i : Fin n, α (σ i) ^ (lam i + (n - 1 - (i : ℕ)))) =
      ∑ I ∈ (Finset.univ : Finset (Fin n)).powersetCard k, Equiv.Perm.sign σ •
          ∏ i : Fin n, α (σ i) ^ ((lam i + if i ∈ I then 1 else 0) + (n - 1 - (i : ℕ))) := by
    intro σ
    rw [← elemSymPoly_perm σ α k, elemSymPoly, Finset.sum_mul]
    refine Finset.sum_congr rfl fun I _ ↦ ?_
    have h1 : (∏ x ∈ I, α (σ x) ^ (if x ∈ I then 1 else 0)) = ∏ x ∈ I, α (σ x) :=
      Finset.prod_congr rfl fun x hx ↦ by simp [hx]
    have h2 : (∏ x ∈ Finset.univ.filter (fun i ↦ i ∉ I),
        α (σ x) ^ (if x ∈ I then 1 else 0)) = 1 :=
      Finset.prod_eq_one fun x hx ↦ by simp [(Finset.mem_filter.mp hx).2]
    have hind : (∏ i ∈ I, (α ∘ σ) i) = ∏ i : Fin n, α (σ i) ^ (if i ∈ I then 1 else 0) := by
      symm
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i ↦ i ∈ I),
        show (Finset.univ : Finset (Fin n)).filter (fun i ↦ i ∈ I) = I from
          Finset.ext fun _ ↦ by simp, h1, h2, mul_one]
      rfl
    rw [hind, mul_comm, smul_mul_assoc, ← Finset.prod_mul_distrib]
    exact congrArg _ (Finset.prod_congr rfl fun _ _ ↦
      (pow_add _ _ _).symm.trans (congrArg _ (Nat.add_right_comm _ _ _)))
  rw [Finset.sum_congr rfl fun σ _ ↦ hterm σ, Finset.sum_comm]
/-- Minuscule Pieri recurrence for `schurPoly` on dominant nonnegative partitions. -/
theorem schurPoly_pieri_nat {K : Type*} [CommRing K] {n : ℕ} {lam : Fin n → ℕ}
    (hlam : Antitone lam) (k : ℕ) (α : Fin n → K) :
    elemSymPoly α k * schurPoly (fun i ↦ (lam i : ℤ)) α =
      ∑ I ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
        if IsDominantCochar (minusculeShift I fun i ↦ (lam i : ℤ)) then
          schurPoly (minusculeShift I fun i ↦ (lam i : ℤ)) α else 0 := by
  let X : Fin n → MvPolynomial (Fin n) ℤ := MvPolynomial.X
  have hdet_ne : (vandermondeDescMatrix X).det ≠ 0 :=
    vandermondeDescMatrix_det_ne_zero_iff.mpr MvPolynomial.X_injective
  have hw := weylAlternantNatMatrix_mul_elemSymPoly lam X k
  rw [weylAlternantNatMatrix_det lam X] at hw
  have hrhs : ∀ I ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
      (weylAlternantNatMatrix (fun i ↦ lam i + if i ∈ I then 1 else 0) X).det =
        (if IsDominantCochar (minusculeShift I fun i ↦ (lam i : ℤ)) then
          schurPoly (minusculeShift I fun i ↦ (lam i : ℤ)) X else 0) *
          (vandermondeDescMatrix X).det := fun I _ ↦
    if hdom : IsDominantCochar (minusculeShift I fun i ↦ (lam i : ℤ)) then by
      simp only [hdom, ↓reduceIte, weylAlternantNatMatrix_det]
      exact congrArg (· * _) (congrArg (schurPoly · X) (funext fun _ ↦ by simp [minusculeShift]))
    else by
      simp only [hdom, ↓reduceIte, zero_mul]
      obtain ⟨r, hr, hlt⟩ := exists_adjacent_lt_of_not_dominant hdom
      have hr0 : r < n := Nat.lt_of_succ_lt hr
      have hle : lam ⟨r + 1, hr⟩ ≤ lam ⟨r, hr0⟩ := hlam (Nat.le_succ r)
      let c₀ : ℕ := if (⟨r, hr0⟩ : Fin n) ∈ I then 1 else 0
      let c₁ : ℕ := if (⟨r + 1, hr⟩ : Fin n) ∈ I then 1 else 0
      have hc0 : c₀ ≤ 1 := if h : (⟨r, hr0⟩ : Fin n) ∈ I then by simp [c₀, h] else by simp [c₀, h]
      have hc1 : c₁ ≤ 1 :=
        if h : (⟨r + 1, hr⟩ : Fin n) ∈ I then by simp [c₁, h] else by simp [c₁, h]
      have hlt_c : (lam ⟨r, hr0⟩ : ℤ) + (c₀ : ℤ) < (lam ⟨r + 1, hr⟩ : ℤ) + (c₁ : ℤ) := by
        simpa [minusculeShift, c₀, c₁] using hlt
      refine Matrix.det_zero_of_row_eq
        (Fin.ne_of_lt (show (⟨r, hr0⟩ : Fin n) < ⟨r + 1, hr⟩ from Nat.lt_succ_self r))
        (funext fun j ↦ ?_)
      simp only [weylAlternantNatMatrix, Matrix.of_apply]
      exact congrArg (X j ^ ·) (show (lam ⟨r, hr0⟩ + c₀) + (n - 1 - r) =
        (lam ⟨r + 1, hr⟩ + c₁) + (n - 1 - (r + 1)) by omega)
  rw [Finset.sum_congr rfl hrhs, ← Finset.sum_mul, ← mul_assoc] at hw
  let ev : MvPolynomial (Fin n) ℤ →+* K := MvPolynomial.eval₂Hom (Int.castRingHom K) α
  have hev := congrArg ev (mul_right_cancel₀ hdet_ne hw)
  have hcomp : ev ∘ X = α := funext fun j ↦ by simp [ev, X]
  rw [map_mul, map_elemSymPoly, map_schurPoly, hcomp, map_sum] at hev
  exact hev.trans (Finset.sum_congr rfl fun I _ ↦
    if h : IsDominantCochar (minusculeShift I fun i ↦ (lam i : ℤ)) then by
      simp [h, map_schurPoly, hcomp]
    else by simp [h])
/-! ### Laurent Schur Extensions and the Casselman-Shalika Whittaker Formula -/
/-- Product $\prod_{i=0}^{n-1} \alpha_i \in K^\times$ of invertible Satake parameters. -/
def satakeProd {K : Type*} [CommRing K] {n : ℕ} (α : Fin n → Kˣ) : Kˣ := ∏ i : Fin n, α i
/-- Laurent Schur evaluation $s_a^{\mathrm{L}}(\alpha)$ for invertible Satake parameters. -/
def schurLaurent {K : Type*} [CommRing K] : {n : ℕ} → (Fin n → ℤ) → (Fin n → Kˣ) → K
  | 0, _, _ => 1
  | _ + 1, a, α =>
    let c := Finset.univ.inf' Finset.univ_nonempty a
    (((satakeProd α) ^ c : Kˣ) : K) * schurPoly (shiftCochar (-c) a) (fun j ↦ (α j : K))
/-- Laurent Weyl alternant matrix $(\alpha_j^{a_i + n - 1 - i})_{0 \le i, j < n}$. -/
def weylLaurentMatrix {K : Type*} [CommRing K] {n : ℕ} (a : Fin n → ℤ)
    (α : Fin n → Kˣ) : Matrix (Fin n) (Fin n) K :=
  Matrix.of fun i j ↦ (((α j) ^ (a i + (n : ℤ) - 1 - (i : ℤ)) : Kˣ) : K)
/-- Permutation invariance of `satakeProd`. -/
theorem satakeProd_perm {K : Type*} [CommRing K] {n : ℕ} (σ : Equiv.Perm (Fin n))
    (α : Fin n → Kˣ) : satakeProd (α ∘ σ) = satakeProd α := Equiv.prod_comp σ α
/-- Coercion of `satakeProd` to the ambient commutative ring. -/
@[scoped simp]
theorem satakeProd_coe {K : Type*} [CommRing K] {n : ℕ} (α : Fin n → Kˣ) :
    ((satakeProd α : Kˣ) : K) = ∏ i : Fin n, (α i : K) := by simp [satakeProd]
/-- Normalization $s_0^{\mathrm{L}}(\alpha) = 1$ at the zero cocharacter. -/
@[scoped simp]
theorem schurLaurent_zero {K : Type*} [CommRing K] :
    ∀ {n : ℕ} (α : Fin n → Kˣ), schurLaurent 0 α = 1
  | 0, _ => rfl
  | m + 1, _ => by
    dsimp only [schurLaurent]
    rw [show Finset.univ.inf' Finset.univ_nonempty (0 : Fin (m + 1) → ℤ) = 0 from
      le_antisymm (Finset.inf'_le _ (Finset.mem_univ 0)) (Finset.le_inf' _ _ fun _ _ ↦ le_refl 0),
      show shiftCochar (-0) (0 : Fin (m + 1) → ℤ) = 0 from funext fun _ ↦ rfl]
    simp
/-- Weyl permutation symmetry $s_a^{\mathrm{L}}(\alpha \circ \sigma) = s_a^{\mathrm{L}}(\alpha)$. -/
theorem schurLaurent_perm {K : Type*} [CommRing K] : ∀ {n : ℕ} (σ : Equiv.Perm (Fin n))
    (a : Fin n → ℤ) (α : Fin n → Kˣ), schurLaurent a (α ∘ σ) = schurLaurent a α
  | 0, _, _, _ => rfl
  | _ + 1, σ, _, α => by
    simp only [schurLaurent, satakeProd_perm]
    exact congrArg (_ * ·) (schurPoly_perm σ _ (fun j ↦ (α j : K)))
/-- Central shift equivariance of `schurLaurent` for $n \ge 1$. -/
theorem schurLaurent_shiftCochar {K : Type*} [CommRing K] {n : ℕ} (hn : 0 < n)
    (d : ℤ) (a : Fin n → ℤ) (α : Fin n → Kˣ) :
    schurLaurent (shiftCochar d a) α = (((satakeProd α) ^ d : Kˣ) : K) * schurLaurent a α := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have hinf : Finset.univ.inf' Finset.univ_nonempty (shiftCochar d a) =
      Finset.univ.inf' Finset.univ_nonempty a + d := le_antisymm
    (by obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty a
        have hle := Finset.inf'_le (shiftCochar d a) (Finset.mem_univ i₀)
        simp only [shiftCochar_apply] at hle
        omega)
    (Finset.le_inf' _ _ fun i _ ↦ Int.add_le_add_right (Finset.inf'_le a (Finset.mem_univ i)) d)
  dsimp only [schurLaurent]
  rw [hinf, show shiftCochar (-(Finset.univ.inf' Finset.univ_nonempty a + d)) (shiftCochar d a) =
      shiftCochar (-Finset.univ.inf' Finset.univ_nonempty a) a from funext fun _ ↦ by
    simp only [shiftCochar_apply]
    ring, zpow_add, Units.val_mul]
  ring
private theorem exists_shift_nat_of_dominant {m : ℕ} {a : Fin (m + 1) → ℤ}
    (ha : IsDominantCochar a) : ∃ lam : Fin (m + 1) → ℕ, Antitone lam ∧
      shiftCochar (-Finset.univ.inf' Finset.univ_nonempty a) a = (fun i ↦ (lam i : ℤ)) ∧
      a = shiftCochar (Finset.univ.inf' Finset.univ_nonempty a) (fun i ↦ (lam i : ℤ)) := by
  have hpart := isPartitionCochar_shiftCochar_inf ha
  choose lam hlam using fun i ↦ Int.eq_ofNat_of_zero_le (hpart.2 i)
  refine ⟨lam, fun i j hij ↦ ?_, funext hlam, funext fun i ↦ ?_⟩
  · have h1 := hpart.1 hij
    rw [hlam i, hlam j] at h1
    exact Int.ofNat_le.mp h1
  · have hi := hlam i
    simp only [shiftCochar_apply] at hi ⊢
    omega
/-- Agreement $s_a^{\mathrm{L}}(\alpha) = s_a(\alpha)$ on all nonnegative cocharacters. -/
theorem schurLaurent_eq_schurPoly_of_nonneg {K : Type*} [CommRing K] : ∀ {n : ℕ} {a : Fin n → ℤ},
    (∀ i : Fin n, 0 ≤ a i) → ∀ α : Fin n → Kˣ, schurLaurent a α = schurPoly a (fun j ↦ (α j : K))
  | 0, a, _, α => by rw [Subsingleton.elim a 0, schurLaurent_zero, schurPoly_zero]
  | m + 1, a, ha, α => by
    let c := Finset.univ.inf' Finset.univ_nonempty a
    have hc0 : 0 ≤ c := Finset.le_inf' _ _ fun i _ ↦ ha i
    obtain ⟨r, hr⟩ := Int.eq_ofNat_of_zero_le hc0
    have hdiff_nn : ∀ i : Fin (m + 1), 0 ≤ a i - c := fun i ↦
      Int.sub_nonneg.mpr (Finset.inf'_le a (Finset.mem_univ i))
    choose lam hlam using fun i ↦ Int.eq_ofNat_of_zero_le (hdiff_nn i)
    dsimp only [schurLaurent]
    rw [show Finset.univ.inf' Finset.univ_nonempty a = c from rfl,
      show shiftCochar (-c) a = fun i ↦ (lam i : ℤ) from funext fun i ↦ by
        simpa [shiftCochar, sub_eq_add_neg] using hlam i,
      hr, zpow_natCast, Units.val_pow_eq_pow_val, satakeProd_coe,
      show a = shiftCochar (r : ℤ) (fun i ↦ (lam i : ℤ)) from funext fun i ↦ by
        have hi := hlam i
        simp only [shiftCochar_apply]
        omega, schurPoly_shift_nat lam r (fun j ↦ (α j : K))]
/-- At $a = 0$, the Laurent Weyl alternant matrix is the descending Vandermonde. -/
@[scoped simp]
theorem weylLaurentMatrix_zero {K : Type*} [CommRing K] {n : ℕ} (α : Fin n → Kˣ) :
    weylLaurentMatrix 0 α = vandermondeDescMatrix (fun j ↦ (α j : K)) :=
  Matrix.ext fun i _ ↦ by
    have hi : (i : ℕ) < n := i.isLt
    simp only [weylLaurentMatrix, vandermondeDescMatrix, Matrix.of_apply, Pi.zero_apply]
    rw [show (0 : ℤ) + (n : ℤ) - 1 - (i : ℤ) = ((n - 1 - (i : ℕ) : ℕ) : ℤ) by omega,
      zpow_natCast, Units.val_pow_eq_pow_val]
/-- Division-free Laurent Weyl alternant identity on all dominant cocharacters. -/
theorem weylLaurentMatrix_det_dominant {K : Type*} [CommRing K] : ∀ {n : ℕ} {a : Fin n → ℤ},
    IsDominantCochar a → ∀ α : Fin n → Kˣ,
    (weylLaurentMatrix a α).det =
      schurLaurent a α * (vandermondeDescMatrix (fun j ↦ (α j : K))).det
  | 0, a, _, α => by rw [Subsingleton.elim a 0, weylLaurentMatrix_zero, schurLaurent_zero, one_mul]
  | m + 1, a, ha, α => by
    let c := Finset.univ.inf' Finset.univ_nonempty a
    obtain ⟨lam, _, hsh, ha_eq⟩ := exists_shift_nat_of_dominant ha
    have hcol : weylLaurentMatrix a α = weylAlternantNatMatrix lam (fun j ↦ (α j : K)) *
          Matrix.diagonal (fun j ↦ (((α j) ^ c : Kˣ) : K)) := Matrix.ext fun i _ ↦ by
      simp only [weylLaurentMatrix, weylAlternantNatMatrix, Matrix.of_apply, Matrix.mul_diagonal]
      have hi_lt : (i : ℕ) < m + 1 := i.isLt
      have hli := congrFun ha_eq i
      simp only [shiftCochar_apply] at hli
      rw [show a i + ((m + 1 : ℕ) : ℤ) - 1 - (i : ℤ) =
          ((lam i + (m + 1 - 1 - (i : ℕ)) : ℕ) : ℤ) + c by omega,
        zpow_add, Units.val_mul, zpow_natCast, Units.val_pow_eq_pow_val]
    have hdet := congrArg Matrix.det hcol
    rw [Matrix.det_mul, Matrix.det_diagonal,
      weylAlternantNatMatrix_det lam (fun j ↦ (α j : K))] at hdet
    have hprod_c : (∏ j : Fin (m + 1), (((α j) ^ c : Kˣ) : K)) =
        (((satakeProd α) ^ c : Kˣ) : K) := by
      rw [satakeProd, ← Finset.prod_zpow]
      exact (map_prod (Units.coeHom K) (fun j ↦ α j ^ c) Finset.univ).symm
    rw [hdet, hprod_c]
    dsimp only [schurLaurent]
    rw [show Finset.univ.inf' Finset.univ_nonempty a = c from rfl, hsh]
    ring
/-- Weyl alternant quotient formula for regular Satake parameters. -/
theorem schurLaurent_eq_weylLaurent_div {K : Type*} [Field K] {n : ℕ}
    {a : Fin n → ℤ} (ha : IsDominantCochar a) {α : Fin n → Kˣ}
    (hα : Function.Injective (fun j ↦ (α j : K))) : schurLaurent a α =
      (weylLaurentMatrix a α).det / (vandermondeDescMatrix (fun j ↦ (α j : K))).det := by
  rw [weylLaurentMatrix_det_dominant ha α,
    mul_div_cancel_right₀ _ (vandermondeDescMatrix_det_ne_zero_iff.mpr hα)]
/-- Minuscule Pieri recurrence for Laurent Schur evaluations on dominant cocharacters. -/
theorem schurLaurent_pieri {K : Type*} [CommRing K] : ∀ {n : ℕ} {a : Fin n → ℤ},
    IsDominantCochar a → ∀ (k : ℕ) (α : Fin n → Kˣ),
    elemSymPoly (fun j ↦ (α j : K)) k * schurLaurent a α =
      ∑ I ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
        if IsDominantCochar (minusculeShift I a) then schurLaurent (minusculeShift I a) α else 0
  | 0, a, _, 0, _ => by
    rw [Subsingleton.elim a 0, elemSymPoly_zero, one_mul, Finset.powersetCard_zero,
      Finset.sum_singleton, minusculeShift_empty]
    have h0 := isDominantCochar_zero 0
    simp only [h0, ↓reduceIte]
  | 0, _, _, k + 1, _ => by
    rw [elemSymPoly_eq_zero_of_gt _ (Nat.succ_pos k), zero_mul,
      Finset.powersetCard_eq_empty.mpr (by simp), Finset.sum_empty]
  | m + 1, a, ha, k, α => by
    let c := Finset.univ.inf' Finset.univ_nonempty a
    obtain ⟨lam, hlam_anti, _, ha_eq⟩ := exists_shift_nat_of_dominant ha
    rw [ha_eq, schurLaurent_shiftCochar (Nat.succ_pos m) c _ α,
      schurLaurent_eq_schurPoly_of_nonneg (fun i ↦ Int.natCast_nonneg (lam i)) α,
      show elemSymPoly (fun j ↦ (α j : K)) k *
          ((((satakeProd α) ^ c : Kˣ) : K) * schurPoly (fun i ↦ (lam i : ℤ)) (fun j ↦ (α j : K))) =
        (((satakeProd α) ^ c : Kˣ) : K) *
          (elemSymPoly (fun j ↦ (α j : K)) k * schurPoly (fun i ↦ (lam i : ℤ)) (fun j ↦ (α j : K)))
        by ring, schurPoly_pieri_nat hlam_anti k (fun j ↦ (α j : K)), Finset.mul_sum]
    refine Finset.sum_congr rfl fun I _ ↦ ?_
    have hmin_c : minusculeShift I a = shiftCochar c (minusculeShift I fun i ↦ (lam i : ℤ)) :=
      funext fun _ ↦ by
        rw [ha_eq]
        simp only [minusculeShift, shiftCochar_apply]
        ring
    rw [← ha_eq, hmin_c]
    have hiff := isDominantCochar_shiftCochar_iff c (minusculeShift I fun i ↦ (lam i : ℤ))
    by_cases hdom : IsDominantCochar (minusculeShift I fun i ↦ (lam i : ℤ))
    · have hdom' := hiff.mpr hdom
      simp only [hdom, hdom', ↓reduceIte]
      rw [schurLaurent_shiftCochar (Nat.succ_pos m) c _ α, schurLaurent_eq_schurPoly_of_nonneg _ α]
      exact fun i ↦ Int.add_nonneg (Int.natCast_nonneg _)
        (if hI : i ∈ I then by simp [hI] else by simp [hI])
    · have hndom' := mt hiff.mp hdom
      simp only [hdom, hndom', ↓reduceIte, mul_zero]
/-- Unramified spherical Whittaker parameter on $\mathrm{GL}_n$. -/
structure UnramifiedWhittakerParam (n : ℕ) where
  /-- Cardinality $q_v$ of the local residue field. -/
  residueCard : ℕ
  /-- Invertible complex choice of the half-modulus $q_v^{1/2}$. -/
  qHalf : ℂˣ
  /-- Tuple of invertible Satake parameters $\alpha_0, \dots, \alpha_{n-1}$. -/
  satake : Fin n → ℂˣ
/-- Extensionality for `UnramifiedWhittakerParam`. -/
@[scoped ext]
theorem unramifiedWhittakerParam_ext {n : ℕ} {P Q : UnramifiedWhittakerParam n} :
    P.residueCard = Q.residueCard → P.qHalf = Q.qHalf → P.satake = Q.satake → P = Q := by
  cases P
  cases Q
  exact fun hq hh hs ↦ by congr
/-- Calibration condition $q_v \ge 2$ and $(q_v^{1/2})^2 = q_v$ for an unramified parameter. -/
def IsCalibratedModulus {n : ℕ} (P : UnramifiedWhittakerParam n) : Prop :=
  2 ≤ P.residueCard ∧ (P.qHalf : ℂ) ^ 2 = (P.residueCard : ℂ)
/-- Weyl-group action permuting the Satake parameters of `UnramifiedWhittakerParam`. -/
def permWhittakerParam {n : ℕ} (σ : Equiv.Perm (Fin n))
    (P : UnramifiedWhittakerParam n) : UnramifiedWhittakerParam n :=
  ⟨P.residueCard, P.qHalf, P.satake ∘ σ⟩
/-- Half-Borel modulus character $\delta_B^{1/2}(a) = (q_v^{1/2})^{\sum_{i < j}(a_i - a_j)}$. -/
def halfBorelModulus {n : ℕ} (qHalf : ℂˣ) (a : Fin n → ℤ) : ℂ :=
  ((qHalf ^ weylHalfSumPairing a : ℂˣ) : ℂ)
/-- Casselman-Shalika spherical Whittaker function $W_v^0(a, \alpha)$ on $\mathbb{Z}^n$. -/
noncomputable def sphericalWhittaker {n : ℕ} (P : UnramifiedWhittakerParam n)
    (a : Fin n → ℤ) : ℂ :=
  if IsDominantCochar a then halfBorelModulus P.qHalf a * schurLaurent a P.satake else 0
/-- Multiplicativity and nonvanishing of `halfBorelModulus`. -/
theorem halfBorelModulus_add {n : ℕ} (qHalf : ℂˣ) (a b : Fin n → ℤ) :
    halfBorelModulus qHalf (a + b) = halfBorelModulus qHalf a * halfBorelModulus qHalf b ∧
      halfBorelModulus qHalf a ≠ 0 :=
  ⟨by simp [halfBorelModulus, weylHalfSumPairing_add, zpow_add], Units.ne_zero _⟩
/-- Central shift invariance $\delta_B^{1/2}(a + c \cdot \mathbf{1}) = \delta_B^{1/2}(a)$. -/
@[scoped simp]
theorem halfBorelModulus_shiftCochar {n : ℕ} (qHalf : ℂˣ) (c : ℤ) (a : Fin n → ℤ) :
    halfBorelModulus qHalf (shiftCochar c a) = halfBorelModulus qHalf a := by
  simp [halfBorelModulus]
/-- Squaring `halfBorelModulus` under `IsCalibratedModulus` recovers the full Borel modulus. -/
theorem halfBorelModulus_sq_calibrated {n : ℕ} {P : UnramifiedWhittakerParam n}
    (hcal : IsCalibratedModulus P) (a : Fin n → ℤ) :
    halfBorelModulus P.qHalf a ^ 2 = (P.residueCard : ℂ) ^ weylHalfSumPairing a := by
  unfold halfBorelModulus
  rw [Units.val_zpow_eq_zpow_val, ← zpow_natCast _ 2, ← zpow_mul, mul_comm, zpow_mul,
    zpow_natCast, hcal.2]
/-- Identity normalization $W_v^0(0, \alpha) = 1$. -/
@[scoped simp]
theorem sphericalWhittaker_zero {n : ℕ} (P : UnramifiedWhittakerParam n) :
    sphericalWhittaker P 0 = 1 := by
  simp [sphericalWhittaker, isDominantCochar_zero, halfBorelModulus, weylHalfSumPairing]
/-- Explicit Casselman-Shalika Schur formula on the dominant cone. -/
theorem sphericalWhittaker_of_dominant {n : ℕ} (P : UnramifiedWhittakerParam n)
    {a : Fin n → ℤ} (ha : IsDominantCochar a) :
    sphericalWhittaker P a = halfBorelModulus P.qHalf a * schurLaurent a P.satake := by
  simp [sphericalWhittaker, ha]
/-- Support vanishing $W_v^0(a, \alpha) = 0$ outside the dominant cocharacter cone. -/
theorem sphericalWhittaker_of_not_dominant {n : ℕ} (P : UnramifiedWhittakerParam n)
    {a : Fin n → ℤ} (ha : ¬ IsDominantCochar a) : sphericalWhittaker P a = 0 := by
  simp [sphericalWhittaker, ha]
/-- Shintani and Casselman-Shalika Weyl alternant quotient formula at regular parameters. -/
theorem casselmanShalika_weylAlternant_eval {n : ℕ} (P : UnramifiedWhittakerParam n)
    {a : Fin n → ℤ} (ha : IsDominantCochar a)
    (hreg : Function.Injective (fun j ↦ (P.satake j : ℂ))) : sphericalWhittaker P a =
      halfBorelModulus P.qHalf a * ((weylLaurentMatrix a P.satake).det /
        (vandermondeDescMatrix (fun j ↦ (P.satake j : ℂ))).det) := by
  rw [sphericalWhittaker_of_dominant P ha, schurLaurent_eq_weylLaurent_div ha hreg]
/-- Weyl-group invariance $W_v^0(a, \alpha \circ \sigma) = W_v^0(a, \alpha)$ on $\mathbb{Z}^n$. -/
theorem sphericalWhittaker_perm {n : ℕ} (σ : Equiv.Perm (Fin n))
    (P : UnramifiedWhittakerParam n) (a : Fin n → ℤ) :
    sphericalWhittaker (permWhittakerParam σ P) a = sphericalWhittaker P a :=
  if ha : IsDominantCochar a then by
    simp [sphericalWhittaker, permWhittakerParam, ha, schurLaurent_perm]
  else by simp [sphericalWhittaker, ha]
/-- Central character equivariance across all $a \in \mathbb{Z}^n$. -/
theorem sphericalWhittaker_shiftCochar {n : ℕ} (hn : 0 < n)
    (P : UnramifiedWhittakerParam n) (c : ℤ) (a : Fin n → ℤ) :
    sphericalWhittaker P (shiftCochar c a) =
      (((satakeProd P.satake) ^ c : ℂˣ) : ℂ) * sphericalWhittaker P a :=
  if ha : IsDominantCochar a then by
    rw [sphericalWhittaker_of_dominant P ((isDominantCochar_shiftCochar_iff c a).mpr ha),
      sphericalWhittaker_of_dominant P ha, halfBorelModulus_shiftCochar,
      schurLaurent_shiftCochar hn c a P.satake]
    ring
  else by
    rw [sphericalWhittaker_of_not_dominant P (mt (isDominantCochar_shiftCochar_iff c a).mp ha),
      sphericalWhittaker_of_not_dominant P ha, mul_zero]
/-- Minuscule spherical Hecke eigenfunction recurrence for $W_v^0(a, \alpha)$. -/
theorem sphericalWhittaker_hecke_pieri {n : ℕ} (P : UnramifiedWhittakerParam n)
    {a : Fin n → ℤ} (ha : IsDominantCochar a) (k : ℕ) :
    elemSymPoly (fun j ↦ (P.satake j : ℂ)) k * sphericalWhittaker P a =
      ∑ I ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
        (halfBorelModulus P.qHalf (minusculeShift I 0))⁻¹ *
          sphericalWhittaker P (minusculeShift I a) := by
  rw [sphericalWhittaker_of_dominant P ha,
    show elemSymPoly (fun j ↦ (P.satake j : ℂ)) k *
        (halfBorelModulus P.qHalf a * schurLaurent a P.satake) =
      halfBorelModulus P.qHalf a *
        (elemSymPoly (fun j ↦ (P.satake j : ℂ)) k * schurLaurent a P.satake) by ring,
    schurLaurent_pieri ha k P.satake, Finset.mul_sum]
  refine Finset.sum_congr rfl fun I _ ↦ ?_
  have hmod : halfBorelModulus P.qHalf (minusculeShift I a) =
      halfBorelModulus P.qHalf a * halfBorelModulus P.qHalf (minusculeShift I 0) := by
    rw [show minusculeShift I a = a + minusculeShift I 0 from funext fun _ ↦ by
      simp [minusculeShift], (halfBorelModulus_add P.qHalf a (minusculeShift I 0)).1]
  have hne := (halfBorelModulus_add P.qHalf (minusculeShift I 0) 0).2
  unfold sphericalWhittaker
  split_ifs
  · rw [hmod]
    field_simp [hne]
  · simp
/-! ### Local Rankin-Selberg Euler Factor and Cauchy Convergence Region -/
/-- Strict absolute convergence disk $\forall i, j,\, \|\alpha_i \beta_j x\| < 1$. -/
def InRankinSelbergDisk {n : ℕ} (α β : Fin n → ℂˣ) (x : ℂ) : Prop :=
  ∀ i j : Fin n, ‖(α i : ℂ) * (β j : ℂ) * x‖ < 1
/-- Tensor-product Satake operator $\mathrm{diag}(\alpha) \otimes \mathrm{diag}(\beta)$. -/
def satakeTensorMatrix {n : ℕ} (α β : Fin n → ℂˣ) : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ :=
  Matrix.kroneckerMap (· * ·)
    (Matrix.diagonal fun i ↦ (α i : ℂ)) (Matrix.diagonal fun j ↦ (β j : ℂ))
/-- Local Euler matrix $I_{n^2} - x(\mathrm{diag}(\alpha)\otimes\mathrm{diag}(\beta))$. -/
def rankinSelbergEulerMatrix {n : ℕ} (α β : Fin n → ℂˣ) (x : ℂ) :
    Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ := 1 - x • satakeTensorMatrix α β
/-- Local unramified Rankin-Selberg Euler factor $\det(I_{n^2} - x(\alpha \otimes \beta))^{-1}$. -/
noncomputable def rankinSelbergEulerFactor {n : ℕ} (α β : Fin n → ℂˣ) (x : ℂ) : ℂ :=
  ((rankinSelbergEulerMatrix α β x).det)⁻¹
/-- Flattened $n^2$-tuple of pairwise Satake products $\alpha_i \beta_j$. -/
def satakeTensorVec {n : ℕ} (α β : Fin n → ℂˣ) : Fin (n * n) → ℂ :=
  fun r ↦ (α (finProdFinEquiv.symm r).1 : ℂ) * (β (finProdFinEquiv.symm r).2 : ℂ)
/-- Unramified $\mathrm{GL}_2 \times \mathrm{GL}_2$ Rankin-Selberg radial Whittaker term. -/
noncomputable def gl2ZetaIntegrand (P Q : UnramifiedWhittakerParam 2) (x : ℂ) (k : ℕ) : ℂ :=
  sphericalWhittaker P ![(k : ℤ), 0] * sphericalWhittaker Q ![(k : ℤ), 0] *
    ((P.qHalf : ℂ) * (Q.qHalf : ℂ))⁻¹ ^ k * x ^ k
/-- Origin $x = 0$ always lies in the Rankin-Selberg convergence disk. -/
theorem inRankinSelbergDisk_zero {n : ℕ} (α β : Fin n → ℂˣ) :
    InRankinSelbergDisk α β 0 := fun _ _ ↦ by simp
/-- Nonvanishing $1 - \alpha_i \beta_j x \ne 0$ on the Rankin-Selberg convergence disk. -/
theorem one_sub_satake_mul_ne_zero {n : ℕ} {α β : Fin n → ℂˣ} (x : ℂ)
    (hx : InRankinSelbergDisk α β x) (i j : Fin n) :
    1 - (α i : ℂ) * (β j : ℂ) * x ≠ 0 := fun hzero ↦ by
  have heq : (α i : ℂ) * (β j : ℂ) * x = 1 := by linear_combination -hzero
  exact lt_irrefl 1 (by simpa [heq] using hx i j)
/-- Diagonal form of `satakeTensorMatrix`. -/
theorem satakeTensorMatrix_eq_diagonal {n : ℕ} (α β : Fin n → ℂˣ) : satakeTensorMatrix α β =
      Matrix.diagonal (fun p : Fin n × Fin n ↦ (α p.1 : ℂ) * (β p.2 : ℂ)) :=
  Matrix.ext fun p q ↦ if hpq : p = q then hpq ▸ by simp [satakeTensorMatrix] else
    if h1 : p.1 = q.1 then by
      have h2 : p.2 ≠ q.2 := fun h2 ↦ hpq (Prod.ext h1 h2)
      simp [satakeTensorMatrix, hpq, Matrix.diagonal_apply_ne _ h2]
    else by simp [satakeTensorMatrix, hpq, Matrix.diagonal_apply_ne _ h1]
/-- Determinant product expansion of `rankinSelbergEulerMatrix`. -/
theorem rankinSelbergEulerMatrix_det {n : ℕ} (α β : Fin n → ℂˣ) (x : ℂ) :
    (rankinSelbergEulerMatrix α β x).det =
      ∏ i : Fin n, ∏ j : Fin n, (1 - (α i : ℂ) * (β j : ℂ) * x) := by
  have hdiag : rankinSelbergEulerMatrix α β x =
      Matrix.diagonal (fun p : Fin n × Fin n ↦ 1 - (α p.1 : ℂ) * (β p.2 : ℂ) * x) :=
    Matrix.ext fun p q ↦ if hpq : p = q then by
      subst hpq
      simp [rankinSelbergEulerMatrix, satakeTensorMatrix_eq_diagonal]
      ring
    else by simp [rankinSelbergEulerMatrix, satakeTensorMatrix_eq_diagonal, hpq]
  rw [hdiag, Matrix.det_diagonal, Fintype.prod_prod_type]
/-- Invertibility of `(rankinSelbergEulerMatrix α β x).det` on the convergence disk. -/
theorem rankinSelbergEulerMatrix_isUnit_det {n : ℕ} {α β : Fin n → ℂˣ} (x : ℂ)
    (hx : InRankinSelbergDisk α β x) : IsUnit (rankinSelbergEulerMatrix α β x).det := by
  rw [isUnit_iff_ne_zero, rankinSelbergEulerMatrix_det]
  exact Finset.prod_ne_zero_iff.mpr fun i _ ↦
    Finset.prod_ne_zero_iff.mpr fun j _ ↦ one_sub_satake_mul_ne_zero x hx i j
/-- Double-product and `HasProd` evaluation of `rankinSelbergEulerFactor`. -/
theorem rankinSelbergEulerFactor_hasProd {n : ℕ} (α β : Fin n → ℂˣ) (x : ℂ) :
    rankinSelbergEulerFactor α β x =
        (∏ i : Fin n, ∏ j : Fin n, (1 - (α i : ℂ) * (β j : ℂ) * x)⁻¹) ∧
      HasProd (fun p : Fin n × Fin n ↦ (1 - (α p.1 : ℂ) * (β p.2 : ℂ) * x)⁻¹)
        (rankinSelbergEulerFactor α β x) := by
  have hprod : rankinSelbergEulerFactor α β x =
      ∏ i : Fin n, ∏ j : Fin n, (1 - (α i : ℂ) * (β j : ℂ) * x)⁻¹ := by
    simp [rankinSelbergEulerFactor, rankinSelbergEulerMatrix_det, Finset.prod_inv_distrib]
  refine ⟨hprod, ?_⟩
  rw [hprod,
    ← Fintype.prod_prod_type (f := fun p : Fin n × Fin n ↦ (1 - (α p.1 : ℂ) * (β p.2 : ℂ) * x)⁻¹)]
  exact hasProd_fintype _
private theorem hasSum_multiGeom : ∀ {k : ℕ} (z : Fin k → ℂ), (∀ i : Fin k, ‖z i‖ < 1) →
      HasSum (fun e : Fin k → ℕ ↦ ∏ i : Fin k, z i ^ e i) (∏ i : Fin k, (1 - z i)⁻¹) ∧
        Summable (fun e : Fin k → ℕ ↦ ‖∏ i : Fin k, z i ^ e i‖)
  | 0, z, _ => ⟨(show (∏ i, (1 - z i)⁻¹) = ∑ e : _ → ℕ, ∏ i, z i ^ e i by simp) ▸ hasSum_fintype _,
      Summable.of_finite⟩
  | k + 1, z, hz => by
    obtain ⟨ih_sum, ih_norm⟩ := hasSum_multiGeom (z ∘ Fin.succ) (fun j ↦ hz j.succ)
    have h0_norm : Summable (fun m : ℕ ↦ ‖z 0 ^ m‖) := by
      simp_rw [norm_pow]
      exact summable_geometric_of_lt_one (norm_nonneg _) (hz 0)
    have hprod_norm := h0_norm.mul_norm ih_norm
    have hprod_sum := (hasSum_geometric_of_norm_lt_one (hz 0)).mul ih_sum
      (summable_mul_of_summable_norm h0_norm ih_norm)
    let eqv : ℕ × (Fin k → ℕ) ≃ (Fin (k + 1) → ℕ) :=
      { toFun := fun p ↦ Fin.cons p.1 p.2, invFun := fun e ↦ (e 0, Fin.tail e),
        left_inv := fun _ ↦ by simp, right_inv := fun _ ↦ by simp }
    rw [← show ((fun e : Fin (k + 1) → ℕ ↦ ∏ i : Fin (k + 1), z i ^ e i) ∘ eqv) =
        fun p : ℕ × (Fin k → ℕ) ↦ z 0 ^ p.1 * ∏ j : Fin k, (z ∘ Fin.succ) j ^ p.2 j from
      funext fun p ↦ by simp [eqv, Fin.prod_univ_succ]] at hprod_sum
    rw [← show ((fun e : Fin (k + 1) → ℕ ↦ ‖∏ i : Fin (k + 1), z i ^ e i‖) ∘ eqv) =
        fun p : ℕ × (Fin k → ℕ) ↦ ‖z 0 ^ p.1 * ∏ j : Fin k, (z ∘ Fin.succ) j ^ p.2 j‖ from
      funext fun p ↦ by simp [eqv, Fin.prod_univ_succ]] at hprod_norm
    rw [Fin.prod_univ_succ]
    exact ⟨eqv.hasSum_iff.mp hprod_sum, eqv.summable_iff.mp hprod_norm⟩
/-- MacMahon-Molien generating series $\sum_{d \ge 0} h_d(w) x^d = \prod_i (1 - w_i x)^{-1}$. -/
theorem completeSymPoly_generating_hasSum {k : ℕ} (w : Fin k → ℂ) (x : ℂ)
    (hw : ∀ i : Fin k, ‖w i * x‖ < 1) :
    HasSum (fun d : ℕ ↦ completeSymPoly w d * x ^ d) (∏ i : Fin k, (1 - w i * x)⁻¹) := by
  refine ((Finset.Nat.sigmaAntidiagonalTupleEquivTuple k).hasSum_iff.mpr
    (hasSum_multiGeom (fun i ↦ w i * x) hw).1).sigma fun d ↦ ?_
  rw [← show (∑ e : Finset.Nat.antidiagonalTuple k d, ∏ i : Fin k, (w i * x) ^ (e : Fin k → ℕ) i) =
      completeSymPoly w d * x ^ d by
    rw [Finset.univ_eq_attach,
      Finset.sum_attach (Finset.Nat.antidiagonalTuple k d) (fun e ↦ ∏ i : Fin k, (w i * x) ^ e i),
      completeSymPoly, Finset.sum_mul]
    refine Finset.sum_congr rfl fun e he ↦ ?_
    rw [Finset.Nat.mem_antidiagonalTuple] at he
    simp_rw [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, he]]
  exact hasSum_fintype _
/-- Homogeneous tensor Cauchy evaluation on the strict Rankin-Selberg disk. -/
theorem cauchyCompleteSym_hasSum {n : ℕ} {α β : Fin n → ℂˣ} (x : ℂ)
    (hx : InRankinSelbergDisk α β x) :
    HasSum (fun d : ℕ ↦ completeSymPoly (satakeTensorVec α β) d * x ^ d)
      (rankinSelbergEulerFactor α β x) := by
  have hgen := completeSymPoly_generating_hasSum (satakeTensorVec α β) x fun r ↦
    hx (finProdFinEquiv.symm r).1 (finProdFinEquiv.symm r).2
  rwa [show (∏ r : Fin (n * n), (1 - satakeTensorVec α β r * x)⁻¹) =
      rankinSelbergEulerFactor α β x by
    rw [← finProdFinEquiv.prod_comp]
    simp only [satakeTensorVec, Equiv.symm_apply_apply]
    rw [(rankinSelbergEulerFactor_hasProd α β x).1, Fintype.prod_prod_type]] at hgen
/-- Rank-$1$ unramified Rankin-Selberg Whittaker series evaluation (`n = 1`, Tate local factor). -/
theorem gl1_rankinSelberg_whittaker_hasSum {n : ℕ} (hn : n = 1)
    (P Q : UnramifiedWhittakerParam n) (x : ℂ) (hx : InRankinSelbergDisk P.satake Q.satake x) :
    HasSum (fun k : ℕ ↦
      sphericalWhittaker P (fun _ ↦ (k : ℤ)) * sphericalWhittaker Q (fun _ ↦ (k : ℤ)) * x ^ k)
      (rankinSelbergEulerFactor P.satake Q.satake x) := by
  let i₀ : Fin n := ⟨0, by omega⟩
  have huniv : (Finset.univ : Finset (Fin n)) = {i₀} := Finset.ext fun j ↦
    iff_of_true (Finset.mem_univ j) (Finset.mem_singleton.mpr (Fin.ext (by omega)))
  have hterm : ∀ k : ℕ,
      sphericalWhittaker P (fun _ ↦ (k : ℤ)) * sphericalWhittaker Q (fun _ ↦ (k : ℤ)) * x ^ k =
      ((P.satake i₀ : ℂ) * (Q.satake i₀ : ℂ) * x) ^ k := fun k ↦ by
    have hdom : IsDominantCochar (fun _ : Fin n ↦ (k : ℤ)) := fun _ _ _ ↦ le_refl _
    have hweyl : weylHalfSumPairing (fun _ : Fin n ↦ (k : ℤ)) = 0 := by
      rw [weylHalfSumPairing_eq_linear_sum, huniv, Finset.sum_singleton,
        show (i₀ : ℕ) = 0 from rfl, hn]
      ring
    have hn_pos : 0 < n := by omega
    simp only [sphericalWhittaker_of_dominant P hdom, sphericalWhittaker_of_dominant Q hdom,
      halfBorelModulus, hweyl, zpow_zero, Units.val_one, one_mul]
    rw [show (fun _ : Fin n ↦ (k : ℤ)) = shiftCochar (k : ℤ) 0 from funext fun _ ↦ by simp,
      schurLaurent_shiftCochar hn_pos, schurLaurent_shiftCochar hn_pos]
    simp only [schurLaurent_zero, mul_one, zpow_natCast, Units.val_pow_eq_pow_val, satakeProd_coe,
      huniv, Finset.prod_singleton]
    ring
  rw [(rankinSelbergEulerFactor_hasProd P.satake Q.satake x).1, huniv, Finset.prod_singleton,
    Finset.prod_singleton]
  simp_rw [hterm]
  exact hasSum_geometric_of_norm_lt_one (hx i₀ i₀)
private theorem fin2_vec_eq {T : Type*} (f : Fin 2 → T) : f = ![f 0, f 1] :=
  funext (Fin.forall_fin_two.mpr ⟨rfl, rfl⟩)
private theorem fin3_vec_eq {T : Type*} (f : Fin 3 → T) : f = ![f 0, f 1, f 2] :=
  funext (Fin.cases rfl (Fin.forall_fin_two.mpr ⟨rfl, rfl⟩))
private theorem fin4_vec_eq {T : Type*} (f : Fin 4 → T) : f = ![f 0, f 1, f 2, f 3] :=
  funext (Fin.cases rfl (Fin.cases rfl (Fin.forall_fin_two.mpr ⟨rfl, rfl⟩)))
private theorem isDominantCochar_pair {a b : ℤ} (h : b ≤ a) : IsDominantCochar ![a, b] :=
  Fin.forall_fin_two.mpr ⟨Fin.forall_fin_two.mpr ⟨fun _ ↦ le_rfl, fun _ ↦ h⟩,
    Fin.forall_fin_two.mpr ⟨fun hij ↦ absurd hij (by decide), fun _ ↦ le_rfl⟩⟩
private theorem div_diff_completeSymPoly {K : Type*} [CommRing K] {n : ℕ}
    (α : Fin (n + 2) → K) (m : ℕ) : (α 0 - α 1) * completeSymPoly α m =
      completeSymPoly (α ∘ (1 : Fin (n + 2)).succAbove) (m + 1) -
        completeSymPoly (α ∘ (0 : Fin (n + 2)).succAbove) (m + 1) := by
  linear_combination completeSymPoly_succ_sub α 1 m - completeSymPoly_succ_sub α 0 m
private theorem sub_mul_completeSymPoly_two {K : Type*} [CommRing K] (u v : K) :
    ∀ m : ℕ, (u - v) * completeSymPoly ![u, v] m = u ^ (m + 1) - v ^ (m + 1)
  | 0 => by simp
  | m + 1 => by
    have hrec := completeSymPoly_succ_sub ![u, v] 0 m
    rw [show (![u, v] ∘ (0 : Fin 2).succAbove) = ![v] from
      funext fun i ↦ (congrArg _ (Fin.ext (by omega))).trans rfl,
      show completeSymPoly ![v] (m + 1) = v ^ (m + 1) by simp [completeSymPoly]] at hrec
    simp only [Matrix.cons_val_zero] at hrec
    linear_combination (u - v) * hrec + u * sub_mul_completeSymPoly_two u v m
private theorem gl2_tensor_completeSym_recurrence (a₀ a₁ b₀ b₁ : ℂ) (d : ℕ) :
    completeSymPoly ![a₀ * b₀, a₀ * b₁, a₁ * b₀, a₁ * b₁] (d + 2) -
      a₀ * a₁ * b₀ * b₁ * completeSymPoly ![a₀ * b₀, a₀ * b₁, a₁ * b₀, a₁ * b₁] d =
      completeSymPoly ![a₀, a₁] (d + 2) * completeSymPoly ![b₀, b₁] (d + 2) := by
  have h3 : ∀ {R : Type} [CommRing R] (u₀ u₁ u₂ : R) (m : ℕ),
      (u₀ - u₁) * (u₀ - u₂) * (u₁ - u₂) * completeSymPoly ![u₀, u₁, u₂] m =
        (u₁ - u₂) * (u₀ ^ (m + 2) - u₂ ^ (m + 2)) -
          (u₀ - u₂) * (u₁ ^ (m + 2) - u₂ ^ (m + 2)) := fun u₀ u₁ u₂ m ↦ by
    have hd := div_diff_completeSymPoly ![u₀, u₁, u₂] m
    rw [show (![u₀, u₁, u₂] ∘ (1 : Fin 3).succAbove) = ![u₀, u₂] from (fin2_vec_eq _).trans rfl,
      show (![u₀, u₁, u₂] ∘ (0 : Fin 3).succAbove) = ![u₁, u₂] from (fin2_vec_eq _).trans rfl] at hd
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hd
    linear_combination (u₀ - u₂) * (u₁ - u₂) * hd +
      (u₁ - u₂) * sub_mul_completeSymPoly_two u₀ u₂ (m + 1) -
      (u₀ - u₂) * sub_mul_completeSymPoly_two u₁ u₂ (m + 1)
  have h4 : ∀ {R : Type} [CommRing R] (w₀ w₁ w₂ w₃ : R) (m : ℕ),
      (w₀ - w₁) * (w₀ - w₂) * (w₀ - w₃) * (w₁ - w₂) * (w₁ - w₃) * (w₂ - w₃) *
        completeSymPoly ![w₀, w₁, w₂, w₃] m =
      (w₁ - w₂) * (w₁ - w₃) *
          ((w₂ - w₃) * (w₀ ^ (m + 3) - w₃ ^ (m + 3)) - (w₀ - w₃) * (w₂ ^ (m + 3) - w₃ ^ (m + 3))) -
        (w₀ - w₂) * (w₀ - w₃) * ((w₂ - w₃) * (w₁ ^ (m + 3) - w₃ ^ (m + 3)) -
          (w₁ - w₃) * (w₂ ^ (m + 3) - w₃ ^ (m + 3))) := fun w₀ w₁ w₂ w₃ m ↦ by
    have hd := div_diff_completeSymPoly ![w₀, w₁, w₂, w₃] m
    rw [show (![w₀, w₁, w₂, w₃] ∘ (1 : Fin 4).succAbove) = ![w₀, w₂, w₃] from
        (fin3_vec_eq _).trans rfl,
      show (![w₀, w₁, w₂, w₃] ∘ (0 : Fin 4).succAbove) = ![w₁, w₂, w₃] from
        (fin3_vec_eq _).trans rfl] at hd
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hd
    linear_combination (w₀ - w₂) * (w₀ - w₃) * (w₁ - w₂) * (w₁ - w₃) * (w₂ - w₃) * hd +
      (w₁ - w₂) * (w₁ - w₃) * h3 w₀ w₂ w₃ (m + 1) -
      (w₀ - w₂) * (w₀ - w₃) * h3 w₁ w₂ w₃ (m + 1)
  let A₀ : MvPolynomial (Fin 4) ℤ := MvPolynomial.X 0
  let A₁ : MvPolynomial (Fin 4) ℤ := MvPolynomial.X 1
  let B₀ : MvPolynomial (Fin 4) ℤ := MvPolynomial.X 2
  let B₁ : MvPolynomial (Fin 4) ℤ := MvPolynomial.X 3
  let D := (A₀ * B₀ - A₀ * B₁) * (A₀ * B₀ - A₁ * B₀) * (A₀ * B₀ - A₁ * B₁) *
    (A₀ * B₁ - A₁ * B₀) * (A₀ * B₁ - A₁ * B₁) * (A₁ * B₀ - A₁ * B₁) * (A₀ - A₁) * (B₀ - B₁)
  have hD_ne : D ≠ 0 := fun hD0 ↦ by
    have hev := congrArg (MvPolynomial.eval ![2, 1, 5, 1]) hD0
    simp only [D, A₀, A₁, B₀, B₁, map_mul, map_sub, MvPolynomial.eval_X, map_zero,
      Matrix.cons_val_zero, Matrix.cons_val_one] at hev
    norm_num at hev
  have huniv : completeSymPoly ![A₀ * B₀, A₀ * B₁, A₁ * B₀, A₁ * B₁] (d + 2) -
      A₀ * A₁ * B₀ * B₁ * completeSymPoly ![A₀ * B₀, A₀ * B₁, A₁ * B₀, A₁ * B₁] d =
      completeSymPoly ![A₀, A₁] (d + 2) * completeSymPoly ![B₀, B₁] (d + 2) := by
    apply mul_left_cancel₀ hD_ne
    dsimp only [D]
    linear_combination (A₀ - A₁) * (B₀ - B₁) *
        h4 (A₀ * B₀) (A₀ * B₁) (A₁ * B₀) (A₁ * B₁) (d + 2) -
      (A₀ - A₁) * (B₀ - B₁) * A₀ * A₁ * B₀ * B₁ *
        h4 (A₀ * B₀) (A₀ * B₁) (A₁ * B₀) (A₁ * B₁) d -
      (A₀ * B₀ - A₀ * B₁) * (A₀ * B₀ - A₁ * B₀) * (A₀ * B₀ - A₁ * B₁) *
        (A₀ * B₁ - A₁ * B₀) * (A₀ * B₁ - A₁ * B₁) * (A₁ * B₀ - A₁ * B₁) *
        ((B₀ ^ (d + 3) - B₁ ^ (d + 3)) * sub_mul_completeSymPoly_two A₀ A₁ (d + 2) +
          (A₀ - A₁) * completeSymPoly ![A₀, A₁] (d + 2) *
            sub_mul_completeSymPoly_two B₀ B₁ (d + 2))
  let ev : MvPolynomial (Fin 4) ℤ →+* ℂ :=
    MvPolynomial.eval₂Hom (Int.castRingHom ℂ) ![a₀, a₁, b₀, b₁]
  have hev := congrArg ev huniv
  have hw_ev : ev ∘ ![A₀ * B₀, A₀ * B₁, A₁ * B₀, A₁ * B₁] =
      ![a₀ * b₀, a₀ * b₁, a₁ * b₀, a₁ * b₁] :=
    (fin4_vec_eq _).trans (by simp [ev, A₀, A₁, B₀, B₁])
  have ha_ev : ev ∘ ![A₀, A₁] = ![a₀, a₁] := (fin2_vec_eq _).trans (by simp [ev, A₀, A₁])
  have hb_ev : ev ∘ ![B₀, B₁] = ![b₀, b₁] := (fin2_vec_eq _).trans (by simp [ev, B₀, B₁])
  simp only [map_sub, map_mul, map_completeSymPoly, hw_ev, ha_ev, hb_ev] at hev
  simpa [ev, A₀, A₁, B₀, B₁] using hev
private theorem schurLaurent_gl2_single (α : Fin 2 → ℂˣ) (k : ℕ) :
    schurLaurent ![(k : ℤ), 0] α = completeSymPoly ![(α 0 : ℂ), (α 1 : ℂ)] k := by
  rw [schurLaurent_eq_schurPoly_of_nonneg
      (Fin.forall_fin_two.mpr ⟨Int.natCast_nonneg k, le_refl 0⟩) α,
    show (![(k : ℤ), 0] : Fin 2 → ℤ) = Pi.single ⟨0, Nat.zero_lt_two⟩ ((k : ℕ) : ℤ) from
      (fin2_vec_eq (Pi.single ⟨0, Nat.zero_lt_two⟩ ((k : ℕ) : ℤ))).symm,
    schurPoly_singleRow Nat.zero_lt_two k, ← fin2_vec_eq (fun j : Fin 2 ↦ (α j : ℂ))]
private theorem gl2ZetaIntegrand_eq_completeSym (P Q : UnramifiedWhittakerParam 2)
    (x : ℂ) (k : ℕ) : gl2ZetaIntegrand P Q x k =
      completeSymPoly ![(P.satake 0 : ℂ), (P.satake 1 : ℂ)] k *
        completeSymPoly ![(Q.satake 0 : ℂ), (Q.satake 1 : ℂ)] k * x ^ k := by
  unfold gl2ZetaIntegrand
  have hdom := isDominantCochar_pair (Int.natCast_nonneg k)
  have hweyl : weylHalfSumPairing ![(k : ℤ), 0] = (k : ℤ) := by
    rw [weylHalfSumPairing_eq_linear_sum, Fin.sum_univ_two]
    simp
  rw [sphericalWhittaker_of_dominant P hdom, sphericalWhittaker_of_dominant Q hdom,
    halfBorelModulus, halfBorelModulus, hweyl, schurLaurent_gl2_single, schurLaurent_gl2_single]
  simp only [zpow_natCast, Units.val_pow_eq_pow_val]
  have hinv : ((P.qHalf : ℂ) ^ k * (Q.qHalf : ℂ) ^ k) * ((P.qHalf : ℂ) * (Q.qHalf : ℂ))⁻¹ ^ k =
      1 := by
    rw [← mul_pow, ← mul_pow, mul_inv_cancel₀ (mul_ne_zero (Units.ne_zero _) (Units.ne_zero _)),
      one_pow]
  linear_combination completeSymPoly ![(P.satake 0 : ℂ), (P.satake 1 : ℂ)] k *
    completeSymPoly ![(Q.satake 0 : ℂ), (Q.satake 1 : ℂ)] k * x ^ k * hinv
/-- Unramified $\mathrm{GL}_2 \times \mathrm{GL}_2$ Whittaker Rankin-Selberg evaluation with
numerator cancellation $(1 - \det(\alpha)\det(\beta) x^2)$. -/
theorem gl2_rankinSelberg_whittaker_hasSum (P Q : UnramifiedWhittakerParam 2) (x : ℂ)
    (hx : InRankinSelbergDisk P.satake Q.satake x) :
    Summable (gl2ZetaIntegrand P Q x) ∧ HasSum (gl2ZetaIntegrand P Q x)
      ((1 - (satakeProd P.satake : ℂ) * (satakeProd Q.satake : ℂ) * x ^ 2) *
        rankinSelbergEulerFactor P.satake Q.satake x) := by
  suffices h : HasSum (gl2ZetaIntegrand P Q x)
      ((1 - (satakeProd P.satake : ℂ) * (satakeProd Q.satake : ℂ) * x ^ 2) *
        rankinSelbergEulerFactor P.satake Q.satake x) from ⟨h.summable, h⟩
  let a₀ : ℂ := P.satake 0
  let a₁ : ℂ := P.satake 1
  let b₀ : ℂ := Q.satake 0
  let b₁ : ℂ := Q.satake 1
  have hcauchy := cauchyCompleteSym_hasSum x hx
  rw [show satakeTensorVec P.satake Q.satake = ![a₀ * b₀, a₀ * b₁, a₁ * b₀, a₁ * b₁] from
    (fin4_vec_eq _).trans rfl] at hcauchy
  have hdiff := ((hasSum_nat_add_iff' 2).mpr hcauchy).sub
    (hcauchy.mul_left (a₀ * a₁ * b₀ * b₁ * x ^ 2))
  rw [show (fun d : ℕ ↦
        completeSymPoly ![a₀ * b₀, a₀ * b₁, a₁ * b₀, a₁ * b₁] (d + 2) * x ^ (d + 2) -
          a₀ * a₁ * b₀ * b₁ * x ^ 2 *
            (completeSymPoly ![a₀ * b₀, a₀ * b₁, a₁ * b₀, a₁ * b₁] d * x ^ d)) =
      fun d : ℕ ↦ completeSymPoly ![a₀, a₁] (d + 2) * completeSymPoly ![b₀, b₁] (d + 2) *
        x ^ (d + 2) from funext fun d ↦ by
    rw [← gl2_tensor_completeSym_recurrence a₀ a₁ b₀ b₁ d]
    ring] at hdiff
  have h1 : completeSymPoly ![a₀ * b₀, a₀ * b₁, a₁ * b₀, a₁ * b₁] 1 =
      completeSymPoly ![a₀, a₁] 1 * completeSymPoly ![b₀, b₁] 1 := by
    rw [completeSymPoly_one, completeSymPoly_one, completeSymPoly_one,
      Fin.sum_univ_four, Fin.sum_univ_two, Fin.sum_univ_two]
    dsimp
    ring
  rw [show rankinSelbergEulerFactor P.satake Q.satake x -
        (∑ i ∈ Finset.range 2,
          completeSymPoly ![a₀ * b₀, a₀ * b₁, a₁ * b₀, a₁ * b₁] i * x ^ i) -
        a₀ * a₁ * b₀ * b₁ * x ^ 2 * rankinSelbergEulerFactor P.satake Q.satake x =
      (1 - (satakeProd P.satake : ℂ) * (satakeProd Q.satake : ℂ) * x ^ 2) *
        rankinSelbergEulerFactor P.satake Q.satake x -
        ∑ i ∈ Finset.range 2,
          completeSymPoly ![a₀, a₁] i * completeSymPoly ![b₀, b₁] i * x ^ i by
    rw [Finset.sum_range_succ, Finset.sum_range_one, Finset.sum_range_succ, Finset.sum_range_one,
      completeSymPoly_zero, completeSymPoly_zero, completeSymPoly_zero, h1]
    simp only [satakeProd_coe, Fin.prod_univ_two]
    ring] at hdiff
  have hfull := (hasSum_nat_add_iff' 2).mp hdiff
  rwa [← funext (gl2ZetaIntegrand_eq_completeSym P Q x)] at hfull
/-! ### Concrete $\mathrm{GL}_2$ and $\mathrm{GL}_3$ Realizations and Sharpness Counterexamples -/
/-- Dominant $\mathrm{GL}_2$ fundamental cocharacter $(1, 0)$. -/
def gl2DomOneZero : Fin 2 → ℤ := ![1, 0]
/-- Dominant $\mathrm{GL}_2$ weight $(2, 0)$. -/
def gl2DomTwoZero : Fin 2 → ℤ := ![2, 0]
/-- Non-dominant $\mathrm{GL}_2$ cocharacter $(0, 1)$ outside the Weyl chamber. -/
def gl2NonDomZeroOne : Fin 2 → ℤ := ![0, 1]
/-- Dominant $\mathrm{GL}_3$ staircase cocharacter $(2, 1, 0)$. -/
def gl3DomStaircase : Fin 3 → ℤ := ![2, 1, 0]
/-- Unramified $\mathrm{GL}_2$ parameter at prime $q_v = 2$ with $\alpha = (1, 2)$. -/
noncomputable def gl2PrimeTwoParam : UnramifiedWhittakerParam 2 :=
  ⟨2, Units.mk0 ((Real.sqrt 2 : ℝ) : ℂ)
    (Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by norm_num))),
    ![1, Units.mk0 2 (by norm_num)]⟩
/-- Unramified $\mathrm{GL}_2$ parameter at prime $q_v = 3$ with $\alpha = (2, 3)$. -/
noncomputable def gl2PrimeThreeParam : UnramifiedWhittakerParam 2 :=
  ⟨3, Units.mk0 ((Real.sqrt 3 : ℝ) : ℂ)
    (Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by norm_num))),
    ![Units.mk0 2 (by norm_num), Units.mk0 3 (by norm_num)]⟩
/-- Unramified $\mathrm{GL}_3$ parameter at prime $q_v = 5$ with $\alpha = (1, 2, 3)$. -/
noncomputable def gl3PrimeFiveParam : UnramifiedWhittakerParam 3 :=
  ⟨5, Units.mk0 ((Real.sqrt 5 : ℝ) : ℂ)
    (Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by norm_num))),
    ![1, Units.mk0 2 (by norm_num), Units.mk0 3 (by norm_num)]⟩
/-- Dominance of `gl2DomOneZero`, `gl2DomTwoZero`, and `gl3DomStaircase`. -/
theorem isDominantCochar_concrete_weights :
    IsDominantCochar gl2DomOneZero ∧ IsDominantCochar gl2DomTwoZero ∧
      IsDominantCochar gl3DomStaircase :=
  ⟨show Antitone gl2DomOneZero by decide, show Antitone gl2DomTwoZero by decide,
    show Antitone gl3DomStaircase by decide⟩
/-- Modulus calibration of `gl2PrimeTwoParam`, `gl2PrimeThreeParam`, and `gl3PrimeFiveParam`. -/
theorem isCalibratedModulus_concrete_params :
    IsCalibratedModulus gl2PrimeTwoParam ∧ IsCalibratedModulus gl2PrimeThreeParam ∧
      IsCalibratedModulus gl3PrimeFiveParam := by
  refine ⟨⟨by decide, ?_⟩, ⟨by decide, ?_⟩, ⟨by decide, ?_⟩⟩
  · simp only [gl2PrimeTwoParam, Units.val_mk0, ← Complex.ofReal_pow]
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  · simp only [gl2PrimeThreeParam, Units.val_mk0, ← Complex.ofReal_pow]
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  · simp only [gl3PrimeFiveParam, Units.val_mk0, ← Complex.ofReal_pow]
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)
/-- Explicit $\mathrm{GL}_2$ Schur formulas at $(1,0)$ and $(2,0)$. -/
theorem schurPoly_gl2_weights {K : Type*} [CommRing K] (α : Fin 2 → K) :
    schurPoly gl2DomOneZero α = α 0 + α 1 ∧
      schurPoly gl2DomTwoZero α = α 0 ^ 2 + (α 0) * α 1 + α 1 ^ 2 := by
  refine ⟨?_, ?_⟩
  · rw [show gl2DomOneZero = Pi.single ⟨0, Nat.zero_lt_two⟩ ((1 : ℕ) : ℤ) from
        (fin2_vec_eq (Pi.single ⟨0, Nat.zero_lt_two⟩ ((1 : ℕ) : ℤ))).symm,
      schurPoly_singleRow Nat.zero_lt_two 1 α, completeSymPoly_one, Fin.sum_univ_two]
  · rw [show gl2DomTwoZero = Pi.single ⟨0, Nat.zero_lt_two⟩ ((2 : ℕ) : ℤ) from
        (fin2_vec_eq (Pi.single ⟨0, Nat.zero_lt_two⟩ ((2 : ℕ) : ℤ))).symm,
      schurPoly_singleRow Nat.zero_lt_two 2 α,
      show completeSymPoly α 2 = completeSymPoly ![α 0, α 1] 2 from
        congrArg (completeSymPoly · 2) (fin2_vec_eq α)]
    have h1 := completeSymPoly_succ_sub ![α 0, α 1] 0 1
    rw [show (![α 0, α 1] ∘ (0 : Fin 2).succAbove) = ![α 1] from
        funext fun i ↦ (congrArg _ (Fin.ext (by omega))).trans rfl,
      show completeSymPoly ![α 1] 2 = α 1 ^ 2 by simp [completeSymPoly],
      completeSymPoly_one, Fin.sum_univ_two] at h1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h1
    linear_combination h1
/-- Explicit $\mathrm{GL}_3$ staircase Schur formula $s_{(2,1,0)} =
(\alpha_0 + \alpha_1)(\alpha_0 + \alpha_2)(\alpha_1 + \alpha_2)$. -/
theorem schurPoly_gl3DomStaircase {K : Type*} [CommRing K] (α : Fin 3 → K) :
    schurPoly gl3DomStaircase α = (α 0 + α 1) * (α 0 + α 2) * (α 1 + α 2) := by
  let X : Fin 3 → MvPolynomial (Fin 3) ℤ := MvPolynomial.X
  have hdet_ne : (vandermondeDescMatrix X).det ≠ 0 :=
    vandermondeDescMatrix_det_ne_zero_iff.mpr MvPolynomial.X_injective
  have hw := weylAlternantNatMatrix_det ![2, 1, 0] X
  rw [show (fun i : Fin 3 ↦ ((![2, 1, 0] : Fin 3 → ℕ) i : ℤ)) = gl3DomStaircase from
    (fin3_vec_eq _).trans rfl] at hw
  have huniv : schurPoly gl3DomStaircase X = (X 0 + X 1) * (X 0 + X 2) * (X 1 + X 2) := by
    apply mul_right_cancel₀ hdet_ne
    rw [← hw, vandermondeDescMatrix_det X, Matrix.det_fin_three, Fin.prod_univ_three,
      show (Finset.Ioi (0 : Fin 3)) = {1, 2} by decide,
      show (Finset.Ioi (1 : Fin 3)) = {2} by decide,
      show (Finset.Ioi (2 : Fin 3)) = ∅ by decide,
      Finset.prod_pair (by decide), Finset.prod_singleton, Finset.prod_empty]
    simp [weylAlternantNatMatrix]
    ring
  let ev : MvPolynomial (Fin 3) ℤ →+* K := MvPolynomial.eval₂Hom (Int.castRingHom K) α
  have hev := congrArg ev huniv
  rw [map_schurPoly ev _ X, show ev ∘ X = α from funext fun j ↦ by simp [ev, X]] at hev
  simpa [ev, X] using hev
private theorem halfBorelModulus_even {n : ℕ} {P : UnramifiedWhittakerParam n}
    (hcal : IsCalibratedModulus P) {a : Fin n → ℤ} {k : ℕ}
    (hw : weylHalfSumPairing a = ((2 * k : ℕ) : ℤ)) :
    halfBorelModulus P.qHalf a = (P.residueCard : ℂ) ^ k := by
  unfold halfBorelModulus
  rw [hw, Units.val_zpow_eq_zpow_val, zpow_natCast, pow_mul, hcal.2]
/-- Numerical Whittaker values $14$, $57$, and $1500$ at primes $q_v = 2, 3, 5$. -/
theorem sphericalWhittaker_prime_evals :
    sphericalWhittaker gl2PrimeTwoParam gl2DomTwoZero = 14 ∧
      sphericalWhittaker gl2PrimeThreeParam gl2DomTwoZero = 57 ∧
      sphericalWhittaker gl3PrimeFiveParam gl3DomStaircase = 1500 := by
  obtain ⟨_, hd2, hd3⟩ := isDominantCochar_concrete_weights
  obtain ⟨hc2, hc3, hc5⟩ := isCalibratedModulus_concrete_params
  have hw2 : weylHalfSumPairing gl2DomTwoZero = ((2 * 1 : ℕ) : ℤ) := by decide
  have hw3 : weylHalfSumPairing gl3DomStaircase = ((2 * 2 : ℕ) : ℤ) := by decide
  refine ⟨?_, ?_, ?_⟩
  · rw [sphericalWhittaker_of_dominant _ hd2, halfBorelModulus_even hc2 hw2,
      schurLaurent_eq_schurPoly_of_nonneg (by decide), (schurPoly_gl2_weights _).2]
    norm_num [gl2PrimeTwoParam]
  · rw [sphericalWhittaker_of_dominant _ hd2, halfBorelModulus_even hc3 hw2,
      schurLaurent_eq_schurPoly_of_nonneg (by decide), (schurPoly_gl2_weights _).2]
    norm_num [gl2PrimeThreeParam]
  · rw [sphericalWhittaker_of_dominant _ hd3, halfBorelModulus_even hc5 hw3,
      schurLaurent_eq_schurPoly_of_nonneg (by decide), schurPoly_gl3DomStaircase]
    norm_num [gl3PrimeFiveParam]
/-- Concrete interior convergence realization `x = 1/10` for `gl2PrimeTwoParam` and
`gl2PrimeThreeParam`. -/
theorem inRankinSelbergDisk_concrete_tenth :
    InRankinSelbergDisk gl2PrimeTwoParam.satake gl2PrimeThreeParam.satake (1 / 10 : ℂ) :=
  Fin.forall_fin_two.mpr
    ⟨Fin.forall_fin_two.mpr ⟨by norm_num [gl2PrimeTwoParam, gl2PrimeThreeParam],
      by norm_num [gl2PrimeTwoParam, gl2PrimeThreeParam]⟩,
    Fin.forall_fin_two.mpr ⟨by norm_num [gl2PrimeTwoParam, gl2PrimeThreeParam],
      by norm_num [gl2PrimeTwoParam, gl2PrimeThreeParam]⟩⟩
/-- Vanishing of `sphericalWhittaker` at the non-dominant cocharacter $(0, 1)$. -/
@[scoped simp]
theorem sphericalWhittaker_gl2NonDomZeroOne (P : UnramifiedWhittakerParam 2) :
    sphericalWhittaker P gl2NonDomZeroOne = 0 :=
  sphericalWhittaker_of_not_dominant P (show ¬ Antitone gl2NonDomZeroOne by decide)
/-- Sharpness counterexample at the non-dominant cocharacter $a = (0, 1)$. -/
theorem sphericalWhittaker_nonDominant_sharp (P : UnramifiedWhittakerParam 2) :
    (∀ i : Fin 2, (P.satake i : ℂ) ≠ 0) ∧
      sphericalWhittaker P gl2NonDomZeroOne = 0 ∧ ¬ IsDominantCochar gl2NonDomZeroOne :=
  ⟨fun i ↦ Units.ne_zero (P.satake i), sphericalWhittaker_gl2NonDomZeroOne P,
    show ¬ Antitone gl2NonDomZeroOne by decide⟩
/-- Sharpness counterexample at $\alpha_i \beta_j x = 1$ where the Euler factor diverges. -/
theorem rankinSelberg_boundary_divergence {n : ℕ} (α β : Fin n → ℂˣ) (x : ℂ)
    (i j : Fin n) (hbdry : (α i : ℂ) * (β j : ℂ) * x = 1) :
    1 - (α i : ℂ) * (β j : ℂ) * x = 0 ∧ (rankinSelbergEulerMatrix α β x).det = 0 ∧
      ¬ InRankinSelbergDisk α β x ∧ ¬ Summable (fun k : ℕ ↦ ((α i : ℂ) * (β j : ℂ) * x) ^ k) := by
  have hsub : 1 - (α i : ℂ) * (β j : ℂ) * x = 0 := by linear_combination -hbdry
  refine ⟨hsub, (rankinSelbergEulerMatrix_det α β x).trans
    (Finset.prod_eq_zero (Finset.mem_univ i) (Finset.prod_eq_zero (Finset.mem_univ j) hsub)),
    fun hdisk ↦ lt_irrefl 1 (by simpa [hbdry] using hdisk i j), fun hs ↦ ?_⟩
  simp only [hbdry, one_pow] at hs
  exact zero_ne_one (tendsto_nhds_unique hs.tendsto_atTop_zero tendsto_const_nhds)
end RepresentationTheory.PAdicGroups.SchurWhittakerEval
