/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.FieldTheory.LinearDisjoint
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.NumberTheory.LSeries.PrimesInAP

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Matrix.Basis
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring

/-!
# Matrix-Spanning Adequacy of Residual Images, Solvable Avoidance, and Skew Dimension

Linear-algebraic and group-theoretic infrastructure for residual Galois images:
* Trace pairing nondegeneracy and the scalar/traceless splitting $M_n(k) = (k \cdot I_n) \oplus
  \mathfrak{sl}_n(k)$ when $(n : k) \ne 0$.
* The matrix-spanning and irreducibility core (`IsThorneAdequate`) of Thorne's adequacy condition
  (note: Thorne 2012, Definition 2.3 additionally requires $H^1(\Gamma, k) = 0$ and
  $H^1(\Gamma, \mathfrak{sl}_n(k)) = 0$), verified for $\mathrm{SL}_n(\mathbb{Z}/\ell\mathbb{Z})$
  and $\mathrm{GL}_n(\mathbb{Z}/\ell\mathbb{Z})$.
* Preservation of residual image and `IsThorneAdequate` under restriction along linearly disjoint
  Galois extensions and subgroup towers, together with prime-conductor avoidance sequences.
* Decomposition $M_n(K) = \mathrm{Sym}_n(K) \oplus \mathfrak{so}_n(K)$ in characteristic zero,
  exact dimension $n(n - 1)/2$ of skew-symmetric matrices, and real-place polarization parity.

## References
* J. Thorne, *On the adequacy of Galois representations and applications to potential modularity*,
  J. Inst. Math. Jussieu 11 (2012), no. 4, 855--920.
* L. Clozel, M. Harris, and R. Taylor, *Automorphy for some $\ell$-adic lifts of automorphic
  mod $\ell$ Galois representations*, Publ. Math. Inst. Hautes Etudes Sci. 108 (2008), 1--181.
-/

@[expose] public section

open Matrix Subgroup
open scoped BigOperators

namespace NumberTheory.GaloisRepresentations.ThorneAdequateAvoid

/-! ### 1. Degree-Coprimality Guards, Trace Pairing, and Scalar-Traceless Splitting -/

/-- Lower threshold $2(n + 1)$; for $n \ge 2$, any prime $\ell > 2(n + 1)$ is odd and coprime
to $n$. -/
def thorneBound (n : ℕ) : ℕ := 2 * (n + 1)
/-- Definitional evaluation `thorneBound n = 2 * (n + 1)`. -/
theorem thorneBound_apply (n : ℕ) : thorneBound n = 2 * (n + 1) := rfl
/-- For dimension $n \ge 2$, the threshold `thorneBound n` is at least $6$. -/
theorem thorneBound_ge_six {n : ℕ} (hn : 2 ≤ n) : 6 ≤ thorneBound n := by
  rw [thorneBound_apply]
  omega
/-- Any prime $\ell > 2(n + 1)$ with $n \ge 2$ is coprime to $n$ and odd. -/
theorem coprime_of_gt_bd {n ℓ : ℕ} (hn : 2 ≤ n) (hℓ : Nat.Prime ℓ) (hgt : thorneBound n < ℓ) :
    Nat.Coprime ℓ n ∧ ℓ % 2 = 1 := by
  rw [thorneBound_apply] at hgt
  refine ⟨hℓ.coprime_iff_not_dvd.mpr fun hdvd ↦ ?_, ?_⟩
  · have hle : ℓ ≤ n := Nat.le_of_dvd (by omega) hdvd
    omega
  · rcases hℓ.eq_two_or_odd with rfl | hodd
    · omega
    · exact hodd
/-- When $\ell$ is prime and coprime to $n$, $(n : \mathbb{Z}/\ell\mathbb{Z})$ is a nonzero unit. -/
theorem natCast_zmod_ne {n ℓ : ℕ} [Fact (Nat.Prime ℓ)] (hcop : Nat.Coprime ℓ n) :
    (n : ZMod ℓ) ≠ 0 ∧ IsUnit (n : ZMod ℓ) := by
  have hp : Nat.Prime ℓ := Fact.out
  have hne : (n : ZMod ℓ) ≠ 0 := fun hzero ↦
    (hp.coprime_iff_not_dvd.mp hcop) ((ZMod.natCast_eq_zero_iff n ℓ).mp hzero)
  exact ⟨hne, IsUnit.mk0 (n : ZMod ℓ) hne⟩
/-- Characterization of nonvanishing $(n : \mathbb{Z}/\ell\mathbb{Z}) \ne 0$ by coprimality. -/
theorem natCast_zmod_iff (n ℓ : ℕ) [Fact (Nat.Prime ℓ)] :
    (n : ZMod ℓ) ≠ 0 ↔ Nat.Coprime ℓ n :=
  ⟨fun hne ↦ (Fact.out : Nat.Prime ℓ).coprime_iff_not_dvd.mpr fun hd ↦
    hne ((ZMod.natCast_eq_zero_iff n ℓ).mpr hd), fun hcop ↦ (natCast_zmod_ne hcop).1⟩
/-- Every unit in $(\mathbb{Z}/\ell\mathbb{Z})^\times$ has order coprime to $\ell$. -/
theorem units_order_cop {ℓ : ℕ} [Fact (Nat.Prime ℓ)] (hℓ : 2 ≤ ℓ) (u : (ZMod ℓ)ˣ) :
    Fintype.card (ZMod ℓ)ˣ = ℓ - 1 ∧ Nat.Coprime (orderOf u) ℓ := by
  have hp : Nat.Prime ℓ := Fact.out
  have hcard : Fintype.card (ZMod ℓ)ˣ = ℓ - 1 :=
    ZMod.card_units_eq_totient ℓ ▸ Nat.totient_prime hp
  have hdvd : orderOf u ∣ ℓ - 1 := hcard ▸ orderOf_dvd_card (x := u)
  have hcop : Nat.Coprime (ℓ - 1) ℓ := Nat.coprime_comm.mp (hp.coprime_iff_not_dvd.mpr fun h ↦ by
    have hle : ℓ ≤ ℓ - 1 := Nat.le_of_dvd (by omega) h
    omega)
  exact ⟨hcard, hcop.coprime_dvd_left hdvd⟩
/-- Bilinear trace pairing $(M, N) \mapsto \mathrm{tr}(M N)$ on $n \times n$ matrices over $k$. -/
def tracePair {n : ℕ} {k : Type*} [CommRing k] (M N : Matrix (Fin n) (Fin n) k) : k := (M * N).trace
/-- Left-zero vanishing of `tracePair`. -/
@[scoped simp] theorem tracePair_zero_l {n : ℕ} {k : Type*} [CommRing k]
    (N : Matrix (Fin n) (Fin n) k) : tracePair 0 N = 0 := by simp [tracePair]
/-- Right-zero vanishing of `tracePair`. -/
@[scoped simp] theorem tracePair_zero_r {n : ℕ} {k : Type*} [CommRing k]
    (M : Matrix (Fin n) (Fin n) k) : tracePair M 0 = 0 := by simp [tracePair]
/-- Symmetry $\mathrm{tr}(M N) = \mathrm{tr}(N M)$ of `tracePair`. -/
theorem tracePair_comm {n : ℕ} {k : Type*} [CommRing k] (M N : Matrix (Fin n) (Fin n) k) :
    tracePair M N = tracePair N M := Matrix.trace_mul_comm M N
/-- Right additivity of `tracePair`. -/
theorem tracePair_add_r {n : ℕ} {k : Type*} [CommRing k] (M N₁ N₂ : Matrix (Fin n) (Fin n) k) :
    tracePair M (N₁ + N₂) = tracePair M N₁ + tracePair M N₂ := by simp [tracePair, mul_add]
/-- Right scalar linearity of `tracePair`. -/
theorem tracePair_smul_r {n : ℕ} {k : Type*} [CommRing k] (c : k)
    (M N : Matrix (Fin n) (Fin n) k) : tracePair M (c • N) = c * tracePair M N := by
  simp [tracePair]
/-- Pairing $M$ against the elementary matrix $E_{j i}$ extracts the $(i, j)$ entry of $M$. -/
theorem tracePair_single {n : ℕ} {k : Type*} [CommRing k] (M : Matrix (Fin n) (Fin n) k)
    (i j : Fin n) : tracePair M (single j i (1 : k)) = M i j := by
  unfold tracePair
  rw [Matrix.trace]
  simp only [diag, Matrix.mul_apply]
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · simp
    · intro b _ hbj
      rw [single_apply_of_row_ne hbj.symm i i 1, mul_zero]
    · exact fun hj ↦ absurd (Finset.mem_univ j) hj
  · intro a _ hai
    refine Finset.sum_eq_zero fun b _ ↦ ?_
    rw [single_apply_of_col_ne j b hai.symm 1, mul_zero]
  · exact fun hi ↦ absurd (Finset.mem_univ i) hi
/-- Nondegeneracy of the matrix trace pairing over any commutative ring $k$. -/
theorem tracePair_nondeg {n : ℕ} {k : Type*} [CommRing k] (M : Matrix (Fin n) (Fin n) k) :
    (∀ N : Matrix (Fin n) (Fin n) k, tracePair M N = 0) ↔ M = 0 :=
  ⟨fun h ↦ Matrix.ext fun i j ↦ (tracePair_single M i j).symm.trans (h _), fun h N ↦ by simp [h]⟩
/-- The trace of the $n \times n$ identity matrix over $k$ equals $(n : k)$. -/
@[scoped simp] theorem trace_one_eq_cast (n : ℕ) (k : Type*) [Semiring k] :
    (1 : Matrix (Fin n) (Fin n) k).trace = (n : k) := by simp [Matrix.trace]
/-- Submodule $\mathfrak{sl}_n(k) = \ker(\mathrm{tr})$ of traceless $n \times n$ matrices. -/
def tracelessSub (n : ℕ) (k : Type*) [CommRing k] : Submodule k (Matrix (Fin n) (Fin n) k) :=
  LinearMap.ker (traceLinearMap (Fin n) k k)
/-- Membership in `tracelessSub n k` holds if and only if the matrix trace vanishes. -/
@[scoped simp] theorem mem_tracelessSub {n : ℕ} {k : Type*} [CommRing k]
    (M : Matrix (Fin n) (Fin n) k) : M ∈ tracelessSub n k ↔ M.trace = 0 := Iff.rfl
/-- Submodule $k \cdot I_n$ of scalar $n \times n$ matrices over $k$. -/
def scalarSub (n : ℕ) (k : Type*) [CommRing k] : Submodule k (Matrix (Fin n) (Fin n) k) :=
  Submodule.span k {(1 : Matrix (Fin n) (Fin n) k)}
/-- Membership in `scalarSub n k` holds if and only if $M = c \cdot I_n$ for some $c \in k$. -/
theorem mem_scalarSub {n : ℕ} {k : Type*} [CommRing k] (M : Matrix (Fin n) (Fin n) k) :
    M ∈ scalarSub n k ↔ ∃ c : k, c • (1 : Matrix (Fin n) (Fin n) k) = M :=
  Submodule.mem_span_singleton
/-- Scalar trace projection $M \mapsto (\mathrm{tr}(M) / n) \cdot I_n$ on $M_n(k)$. -/
def scalarProj {n : ℕ} {k : Type*} [Field k] (M : Matrix (Fin n) (Fin n) k) :
    Matrix (Fin n) (Fin n) k := (M.trace / (n : k)) • (1 : Matrix (Fin n) (Fin n) k)
/-- Complementary traceless projection $M - (\mathrm{tr}(M) / n) \cdot I_n$ on $M_n(k)$. -/
def tracelessProj {n : ℕ} {k : Type*} [Field k] (M : Matrix (Fin n) (Fin n) k) :
    Matrix (Fin n) (Fin n) k := M - scalarProj M
/-- When $(n : k) \ne 0$, every $M \in M_n(k)$ splits into scalar and traceless projections. -/
theorem proj_decomp_mem {n : ℕ} {k : Type*} [Field k] (hn : (n : k) ≠ 0)
    (M : Matrix (Fin n) (Fin n) k) : scalarProj M + tracelessProj M = M ∧
      scalarProj M ∈ scalarSub n k ∧ tracelessProj M ∈ tracelessSub n k := by
  refine ⟨add_sub_cancel (scalarProj M) M, (mem_scalarSub _).mpr ⟨M.trace / (n : k), rfl⟩, ?_⟩
  rw [mem_tracelessSub, tracelessProj, scalarProj, trace_sub, trace_smul,
    trace_one_eq_cast, smul_eq_mul, div_mul_cancel₀ _ hn, sub_self]
/-- Direct-sum splitting $M_n(k) = (k \cdot I_n) \oplus \mathfrak{sl}_n(k)$ when $(n : k) \ne 0$. -/
theorem isCompl_traceSplit {n : ℕ} {k : Type*} [Field k] (hn : (n : k) ≠ 0) :
    IsCompl (scalarSub n k) (tracelessSub n k) := by
  refine IsCompl.of_eq (eq_bot_iff.mpr fun M hM ↦ ?_) (eq_top_iff.mpr fun M _ ↦ ?_)
  · obtain ⟨c, rfl⟩ := (mem_scalarSub M).mp hM.1
    have htr : (c • (1 : Matrix (Fin n) (Fin n) k)).trace = 0 := hM.2
    rw [trace_smul, trace_one_eq_cast, smul_eq_mul] at htr
    exact (mul_eq_zero.mp htr).elim (fun h0 ↦ by simp [h0]) fun hbad ↦ absurd hbad hn
  · have h := proj_decomp_mem hn M
    exact h.1 ▸ Submodule.add_mem_sup h.2.1 h.2.2

/-! ### 2. Matrix-Spanning Adequacy of Linear Subgroups and Trace-Dual Spanning -/

/-- Irreducibility of a subgroup $\Gamma \le \mathrm{GL}_n(k)$ acting on $k^n$. -/
def IsIrredSubgroup {n : ℕ} {k : Type*} [Field k]
    (Γ : Subgroup (GeneralLinearGroup (Fin n) k)) : Prop :=
  1 ≤ n ∧ ∀ W : Submodule k (Fin n → k), (∀ g ∈ Γ, ∀ v ∈ W, g.1 *ᵥ v ∈ W) → W = ⊥ ∨ W = ⊤
/-- Trivial centralizer condition $\mathrm{End}_{k[\Gamma]}(k^n) = k \cdot I_n$ in $M_n(k)$. -/
def HasScalarCent {n : ℕ} {k : Type*} [CommRing k]
    (Γ : Subgroup (GeneralLinearGroup (Fin n) k)) : Prop :=
  ∀ Z : Matrix (Fin n) (Fin n) k, (∀ g ∈ Γ, Z * g.1 = g.1 * Z) → ∃ c : k, Z = scalar (Fin n) c
/-- Vanishing of $\Gamma$-invariants on $k^n$ and on the transpose dual representation. -/
def NoInvCoinv {n : ℕ} {k : Type*} [Field k]
    (Γ : Subgroup (GeneralLinearGroup (Fin n) k)) : Prop :=
  (∀ v : Fin n → k, (∀ g ∈ Γ, g.1 *ᵥ v = v) → v = 0) ∧
    (∀ w : Fin n → k, (∀ g ∈ Γ, g.1ᵀ *ᵥ w = w) → w = 0)
/-- For $n \ge 2$, irreducibility implies vanishing of invariants and dual invariants. -/
theorem irred_imp_noInv {n : ℕ} {k : Type*} [Field k] {Γ : Subgroup (GeneralLinearGroup (Fin n) k)}
    (hn : 2 ≤ n) (hirr : IsIrredSubgroup Γ) : NoInvCoinv Γ := by
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  have hij : i0 ≠ i1 := fun h ↦ by
    have hv := congrArg Fin.val h
    dsimp [i0, i1] at hv
    omega
  refine ⟨fun v hv ↦ ?_, fun w hw ↦ ?_⟩
  · let W : Submodule k (Fin n → k) :=
      { carrier := {x | ∀ g ∈ Γ, g.1 *ᵥ x = x}
        add_mem' := fun {a b} ha hb g hg ↦ by
          simpa [mulVec_add] using congrArg₂ (· + ·) (ha g hg) (hb g hg)
        zero_mem' := fun _ _ ↦ by simp
        smul_mem' := fun c {a} ha g hg ↦ by
          simpa [mulVec_smul] using congrArg (c • ·) (ha g hg) }
    rcases hirr.2 W (fun g hg x hx h hh ↦ by rw [hx g hg, hx h hh]) with hbot | htop
    · have hmem : v ∈ W := hv
      rwa [hbot] at hmem
    · exfalso
      let L : Submodule k (Fin n → k) := Submodule.span k {Pi.single i0 (1 : k)}
      have hLinv : ∀ g ∈ Γ, ∀ x ∈ L, g.1 *ᵥ x ∈ L := fun g hg x hx ↦
        ((htop ▸ Submodule.mem_top : x ∈ W) g hg).symm ▸ hx
      rcases hirr.2 L hLinv with hLbot | hLtop
      · have he0 : (Pi.single i0 (1 : k) : Fin n → k) ∈ L := Submodule.subset_span rfl
        rw [hLbot] at he0
        have he00 : (1 : k) = 0 := by simpa using congrFun he0 i0
        exact one_ne_zero he00
      · obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp
          (hLtop ▸ Submodule.mem_top : (Pi.single i1 (1 : k) : Fin n → k) ∈ L)
        have h01 : (0 : k) = 1 := by simpa [Pi.single_eq_of_ne hij.symm] using congrFun hc i1
        exact zero_ne_one h01
  · by_contra hw0
    let K : Submodule k (Fin n → k) :=
      { carrier := {x | x ⬝ᵥ w = 0}
        add_mem' := fun {a b} ha hb ↦ by
          change (a + b) ⬝ᵥ w = 0
          rw [add_dotProduct, ha, hb, add_zero]
        zero_mem' := by simp
        smul_mem' := fun c {a} ha ↦ by
          change (c • a) ⬝ᵥ w = 0
          rw [smul_dotProduct, ha, smul_zero] }
    have hKinv : ∀ g ∈ Γ, ∀ x ∈ K, g.1 *ᵥ x ∈ K := fun g hg x hx ↦ by
      change (g.1 *ᵥ x) ⬝ᵥ w = 0
      rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, dotProduct_comm, hw g hg]
      exact hx
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hw0
    rcases hirr.2 K hKinv with hKbot | hKtop
    · obtain ⟨r, hrj⟩ : ∃ r : Fin n, r ≠ j :=
        if h0 : i0 = j then ⟨i1, fun h1 ↦ hij (h0.trans h1.symm)⟩ else ⟨i0, h0⟩
      let u : Fin n → k := w r • Pi.single j 1 - w j • Pi.single r 1
      have huK : u ∈ K := by
        change u ⬝ᵥ w = 0
        simp [u, sub_dotProduct, smul_dotProduct]
        ring
      rw [hKbot] at huK
      exact hj (by simpa [u, Pi.single_eq_of_ne hrj] using congrFun huK r)
    · have hej : (Pi.single j (1 : k) : Fin n → k) ∈ K := hKtop ▸ Submodule.mem_top
      change (Pi.single j (1 : k)) ⬝ᵥ w = 0 at hej
      exact hj (by simpa using hej)
/-- Matrices in $M_n(k)$ realized by elements $g \in \Gamma$ of order coprime to $\ell$. -/
def coprimeElems {n : ℕ} {k : Type*} [Field k] (ℓ : ℕ)
    (Γ : Subgroup (GeneralLinearGroup (Fin n) k)) : Set (Matrix (Fin n) (Fin n) k) :=
  {A : Matrix (Fin n) (Fin n) k | ∃ g ∈ Γ, Nat.Coprime (orderOf g) ℓ ∧ g.1 = A}
/-- Linear span over $k$ of the prime-to-$\ell$ order elements of $\Gamma$ inside $M_n(k)$. -/
def coprimeSpan {n : ℕ} {k : Type*} [Field k] (ℓ : ℕ)
    (Γ : Subgroup (GeneralLinearGroup (Fin n) k)) : Submodule k (Matrix (Fin n) (Fin n) k) :=
  Submodule.span k (coprimeElems ℓ Γ)
/-- The identity matrix always belongs to `coprimeElems ℓ Γ`. -/
theorem one_mem_coprime {n : ℕ} {k : Type*} [Field k] (ℓ : ℕ)
    (Γ : Subgroup (GeneralLinearGroup (Fin n) k)) :
    (1 : Matrix (Fin n) (Fin n) k) ∈ coprimeElems ℓ Γ := ⟨1, Subgroup.one_mem Γ, by simp, rfl⟩
private theorem matrix_eq_sum_ebasis {n : ℕ} {R : Type*} [CommRing R] (N : Matrix (Fin n)
    (Fin n) R) :
    N = ∑ i : Fin n, ∑ j : Fin n, N i j • single i j (1 : R) := Matrix.ext fun r s ↦ by
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single r]
  · rw [Finset.sum_eq_single s]
    · simp
    · intro b _ hbs
      rw [single_apply_of_col_ne r r hbs 1, mul_zero]
    · exact fun hs ↦ absurd (Finset.mem_univ s) hs
  · intro a _ har
    refine Finset.sum_eq_zero fun b _ ↦ ?_
    rw [single_apply_of_row_ne har b s 1, mul_zero]
  · exact fun hr ↦ absurd (Finset.mem_univ r) hr
private theorem linearFunc_eq_tracePair {n : ℕ} {k : Type*} [Field k]
    (φ : Matrix (Fin n) (Fin n) k →ₗ[k] k) : ∃ M : Matrix (Fin n) (Fin n) k,
      (φ ≠ 0 → M ≠ 0) ∧ ∀ N : Matrix (Fin n) (Fin n) k, φ N = tracePair M N := by
  let M : Matrix (Fin n) (Fin n) k := of fun i j ↦ φ (single j i 1)
  have hrep : ∀ N : Matrix (Fin n) (Fin n) k, φ N = tracePair M N := fun N ↦ by
    conv_lhs => rw [matrix_eq_sum_ebasis N]
    rw [map_sum]
    simp_rw [map_sum, map_smul, smul_eq_mul]
    unfold tracePair
    rw [Matrix.trace]
    simp only [diag, Matrix.mul_apply, M, of_apply]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
  refine ⟨M, fun hφ hM0 ↦ hφ (LinearMap.ext fun N ↦ ?_), hrep⟩
  rw [hrep N, hM0, tracePair_zero_l, LinearMap.zero_apply]
/-- Trace-duality criterion characterizing full prime-to-$\ell$ spanning `coprimeSpan ℓ Γ = ⊤`. -/
theorem span_top_iff_trace {n : ℕ} {k : Type*} [Field k] (ℓ : ℕ)
    (Γ : Subgroup (GeneralLinearGroup (Fin n) k)) :
    coprimeSpan ℓ Γ = ⊤ ↔ ∀ M : Matrix (Fin n) (Fin n) k, M ≠ 0 →
      ∃ g ∈ Γ, Nat.Coprime (orderOf g) ℓ ∧ tracePair M g.1 ≠ 0 := by
  refine ⟨fun htop M hM ↦ ?_, fun hsep ↦ ?_⟩
  · by_contra! hall
    have hker : ∀ N ∈ coprimeSpan ℓ Γ, tracePair M N = 0 := fun N hN ↦
      Submodule.span_induction (fun _ ⟨g, hg, hcop, hA⟩ ↦ hA ▸ hall g hg hcop)
        (tracePair_zero_r M) (fun _ _ _ _ hX hY ↦ by rw [tracePair_add_r, hX, hY, add_zero])
        (fun _ _ _ hX ↦ by rw [tracePair_smul_r, hX, mul_zero]) hN
    exact hM ((tracePair_nondeg M).mp fun N ↦ hker N (htop ▸ Submodule.mem_top))
  · by_contra hne
    obtain ⟨φ, hφne, hφker⟩ := Submodule.exists_dual_map_eq_bot_of_lt_top
      (lt_top_iff_ne_top.mpr hne) inferInstance
    obtain ⟨M, hMne, hMrep⟩ := linearFunc_eq_tracePair φ
    obtain ⟨g, hg, hcop, htr⟩ := hsep M (hMne hφne)
    have hm : φ g.1 ∈ Submodule.map φ (coprimeSpan ℓ Γ) :=
      Submodule.mem_map_of_mem (Submodule.subset_span ⟨g, hg, hcop, rfl⟩)
    rw [hφker, Submodule.mem_bot, hMrep g.1] at hm
    exact htr hm
/-- Full matrix spanning `coprimeSpan ℓ Γ = ⊤` implies irreducibility of $\Gamma$ on $k^n$. -/
theorem span_top_imp_irred {n : ℕ} {k : Type*} [Field k] {ℓ : ℕ}
    {Γ : Subgroup (GeneralLinearGroup (Fin n) k)} (hn : 1 ≤ n) (hspan : coprimeSpan ℓ Γ = ⊤) :
    IsIrredSubgroup Γ := by
  refine ⟨hn, fun W hW ↦ ?_⟩
  by_cases hbot : W = ⊥
  · exact Or.inl hbot
  · refine Or.inr (eq_top_iff.mpr fun w _ ↦ ?_)
    obtain ⟨v, hvW, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hv0
    have hall : ∀ A ∈ coprimeSpan ℓ Γ, A *ᵥ v ∈ W := fun A hA ↦
      Submodule.span_induction (fun _ ⟨g, hg, _, hB⟩ ↦ hB ▸ hW g hg v hvW) (by simp)
        (fun X Y _ _ hX hY ↦ (add_mulVec X Y v).symm ▸ W.add_mem hX hY)
        (fun c X _ hX ↦ (smul_mulVec c X v).symm ▸ W.smul_mem c hX) hA
    let E : Matrix (Fin n) (Fin n) k := of fun i r ↦ if r = j then w i * (v j)⁻¹ else 0
    have hEv : E *ᵥ v = w := funext fun i ↦ by
      simp [E, mulVec, dotProduct, mul_assoc, inv_mul_cancel₀ hj]
    exact hEv ▸ hall E (hspan ▸ Submodule.mem_top)
/-- Full matrix spanning `coprimeSpan ℓ Γ = ⊤` forces the centralizer of $\Gamma$ to be scalar. -/
theorem span_top_imp_cent {n : ℕ} {k : Type*} [Field k] {ℓ : ℕ}
    {Γ : Subgroup (GeneralLinearGroup (Fin n) k)} (hn : 1 ≤ n)
    (hspan : coprimeSpan ℓ Γ = ⊤) : HasScalarCent Γ := by
  intro Z hZ
  let i0 : Fin n := ⟨0, hn⟩
  have hcomm : ∀ A ∈ coprimeSpan ℓ Γ, Z * A = A * Z := fun A hA ↦
    Submodule.span_induction (fun _ ⟨g, hg, _, hB⟩ ↦ hB ▸ hZ g hg) (by simp)
      (fun _ _ _ _ hX hY ↦ by rw [mul_add, add_mul, hX, hY])
      (fun _ _ _ hX ↦ by rw [mul_smul_comm, smul_mul_assoc, hX]) hA
  have hcommA : ∀ A : Matrix (Fin n) (Fin n) k, Z * A = A * Z := fun A ↦
    hcomm A (hspan ▸ Submodule.mem_top)
  have hmulL : ∀ a b c : Fin n, (Z * single b c (1 : k)) a c = Z a b := fun a b c ↦ by
    rw [Matrix.mul_apply, Finset.sum_eq_single b]
    · simp
    · intro x _ hxb
      rw [single_apply_of_row_ne hxb.symm c c 1, mul_zero]
    · exact fun hb ↦ absurd (Finset.mem_univ b) hb
  refine ⟨Z i0 i0, Matrix.ext fun i j ↦ ?_⟩
  by_cases hij : i = j
  · subst hij
    have h1 := congrArg (fun M ↦ M i i0) (hcommA (single i i0 1))
    have hR : (single i i0 (1 : k) * Z) i i0 = Z i0 i0 := by
      rw [Matrix.mul_apply, Finset.sum_eq_single i0]
      · simp
      · intro b _ hb0
        rw [single_apply_of_col_ne i i hb0.symm 1, zero_mul]
      · exact fun h0 ↦ absurd (Finset.mem_univ i0) h0
    rw [hmulL i i i0, hR] at h1
    simpa [scalar_apply] using h1
  · have h2 := congrArg (fun M ↦ M i j) (hcommA (single j j 1))
    have hR : (single j j (1 : k) * Z) i j = 0 := by
      rw [Matrix.mul_apply]
      refine Finset.sum_eq_zero fun b _ ↦ ?_
      rw [single_apply_of_row_ne (Ne.symm hij) j b 1, zero_mul]
    rw [hmulL i j j, hR] at h2
    simpa [scalar_apply, hij] using h2
/-- Matrix-spanning and irreducibility core of Thorne's adequacy condition for
$\Gamma \le \mathrm{GL}_n(k)$ at $\ell$: $n \ge 2$, $(n : k) \ne 0$, irreducibility on $k^n$, and
full prime-to-$\ell$ matrix spanning `coprimeSpan ℓ Γ = ⊤`. Thorne (2012, Definition 2.3)
additionally requires $H^1(\Gamma, k) = 0$ and $H^1(\Gamma, \mathfrak{sl}_n(k)) = 0$ with
$\mathrm{char}\,k = \ell$ prime. -/
def IsThorneAdequate {n : ℕ} {k : Type*} [Field k] (ℓ : ℕ)
    (Γ : Subgroup (GeneralLinearGroup (Fin n) k)) : Prop :=
  2 ≤ n ∧ (n : k) ≠ 0 ∧ IsIrredSubgroup Γ ∧ coprimeSpan ℓ Γ = ⊤
/-- Constructing `IsThorneAdequate` from $n \ge 2$, $(n : k) \ne 0$, and `coprimeSpan ℓ Γ = ⊤`. -/
theorem adeq_of_span_top {n : ℕ} {k : Type*} [Field k] {ℓ : ℕ}
    {Γ : Subgroup (GeneralLinearGroup (Fin n) k)}
    (hn : 2 ≤ n) (hcast : (n : k) ≠ 0) (hspan : coprimeSpan ℓ Γ = ⊤) : IsThorneAdequate ℓ Γ :=
  ⟨hn, hcast, span_top_imp_irred (by omega) hspan, hspan⟩
/-- Any subgroup satisfying `IsThorneAdequate` separates nonzero matrices via trace pairing. -/
theorem adeq_trace_sep {n : ℕ} {k : Type*} [Field k] {ℓ : ℕ}
    {Γ : Subgroup (GeneralLinearGroup (Fin n) k)} (hadeq : IsThorneAdequate ℓ Γ)
    {M : Matrix (Fin n) (Fin n) k} (hM : M ≠ 0) :
    ∃ g ∈ Γ, Nat.Coprime (orderOf g) ℓ ∧ tracePair M g.1 ≠ 0 :=
  (span_top_iff_trace ℓ Γ).mp hadeq.2.2.2 M hM
/-- Any subgroup satisfying `IsThorneAdequate` has vanishing invariants and scalar centralizer. -/
theorem adeq_noInv_cent {n : ℕ} {k : Type*} [Field k] {ℓ : ℕ}
    {Γ : Subgroup (GeneralLinearGroup (Fin n) k)} (hadeq : IsThorneAdequate ℓ Γ) :
    NoInvCoinv Γ ∧ HasScalarCent Γ :=
  ⟨irred_imp_noInv hadeq.1 hadeq.2.2.1,
    span_top_imp_cent (le_trans (by omega : 1 ≤ 2) hadeq.1) hadeq.2.2.2⟩
/-- Monotonicity of `IsThorneAdequate` under enlarging the subgroup $\Gamma \le \Gamma'$. -/
theorem adeq_mono {n : ℕ} {k : Type*} [Field k] {ℓ : ℕ}
    {Γ Γ' : Subgroup (GeneralLinearGroup (Fin n) k)} (hle : Γ ≤ Γ') (hadeq : IsThorneAdequate ℓ Γ) :
    IsThorneAdequate ℓ Γ' := adeq_of_span_top hadeq.1 hadeq.2.1
  (eq_top_iff.mpr (hadeq.2.2.2 ▸ Submodule.span_mono fun _ ⟨g, hg, hc, hA⟩ ↦ ⟨g, hle hg, hc, hA⟩))
/-- Conjugation invariance of `IsThorneAdequate` under $\mathrm{GL}_n(k)$. -/
theorem adeq_conj_invar {n : ℕ} {k : Type*} [Field k] (ℓ : ℕ)
    (h : GeneralLinearGroup (Fin n) k) (Γ : Subgroup (GeneralLinearGroup (Fin n) k)) :
    IsThorneAdequate ℓ (Subgroup.map (MulAut.conj h).toMonoidHom Γ) ↔ IsThorneAdequate ℓ Γ := by
  have fwd : ∀ (u : GeneralLinearGroup (Fin n) k) (H : Subgroup (GeneralLinearGroup (Fin n) k)),
      IsThorneAdequate ℓ H → IsThorneAdequate ℓ (Subgroup.map (MulAut.conj u).toMonoidHom H) :=
    fun u H hH ↦ by
      refine adeq_of_span_top hH.1 hH.2.1 ((span_top_iff_trace ℓ _).mpr fun M hM ↦ ?_)
      have hM' : u⁻¹.1 * M * u.1 ≠ 0 := fun h0 ↦ hM (by
        have huu : u.1 * u⁻¹.1 = 1 := congrArg Units.val (mul_inv_cancel u)
        calc
          M = (u.1 * u⁻¹.1) * M * (u.1 * u⁻¹.1) := by rw [huu, one_mul, mul_one]
          _ = u.1 * (u⁻¹.1 * M * u.1) * u⁻¹.1 := by simp only [Matrix.mul_assoc]
          _ = 0 := by rw [h0, mul_zero, zero_mul])
      obtain ⟨g, hg, hcop, htr⟩ := adeq_trace_sep hH hM'
      refine ⟨MulAut.conj u g, Subgroup.mem_map_of_mem _ hg,
        (MulEquiv.orderOf_eq (MulAut.conj u) g).symm ▸ hcop, fun htr0 ↦ htr ?_⟩
      unfold tracePair at htr0 ⊢
      have hcyc : (M * (u * g * u⁻¹).1).trace = ((u⁻¹.1 * M * u.1) * g.1).trace := by
        calc
          (M * (u.1 * g.1 * u⁻¹.1)).trace = ((M * u.1 * g.1) * u⁻¹.1).trace := by
            simp [Matrix.mul_assoc]
          _ = (u⁻¹.1 * (M * u.1 * g.1)).trace := trace_mul_comm _ _
          _ = ((u⁻¹.1 * M * u.1) * g.1).trace := by simp [Matrix.mul_assoc]
      exact hcyc ▸ htr0
  refine ⟨fun hconj ↦ ?_, fwd h Γ⟩
  have hmap : Subgroup.map (MulAut.conj h⁻¹).toMonoidHom
      (Subgroup.map (MulAut.conj h).toMonoidHom Γ) = Γ := by
    rw [Subgroup.map_map]
    convert Subgroup.map_id Γ
    ext x
    simp [MulAut.conj_apply, mul_assoc]
  exact hmap ▸ fwd h⁻¹ _ hconj

/-! ### 3. Matrix-Spanning Adequacy of $\mathrm{SL}_n$ and $\mathrm{GL}_n$ Modulo $\ell$ -/

/-- Image of $\mathrm{SL}_n(R)$ as a subgroup of $\mathrm{GL}_n(R)$. -/
def slSubgroup (n : ℕ) (R : Type*) [CommRing R] : Subgroup (GeneralLinearGroup (Fin n) R) :=
  (SpecialLinearGroup.toGL (n := Fin n) (R := R)).range
/-- An element of $\mathrm{GL}_n(R)$ lies in `slSubgroup n R` iff its determinant is $1$. -/
@[scoped simp] theorem mem_slSubgroup {n : ℕ} {R : Type*} [CommRing R]
    (g : GeneralLinearGroup (Fin n) R) : g ∈ slSubgroup n R ↔ g.1.det = 1 :=
  ⟨fun ⟨s, hs⟩ ↦ hs ▸ s.2, fun hdet ↦ ⟨⟨g.1, hdet⟩, Units.ext rfl⟩⟩
/-- Semisimple diagonal matrix in $\mathrm{GL}_n(\mathbb{Z}/\ell\mathbb{Z})$ with $(2, 2^{-1})$. -/
def twoPairDiag {n ℓ : ℕ} [Fact (Nat.Prime ℓ)] (hℓ : 5 ≤ ℓ) {i j : Fin n} (hij : i ≠ j) :
    GeneralLinearGroup (Fin n) (ZMod ℓ) :=
  have h2 : (2 : ZMod ℓ) ≠ 0 := fun hz ↦ by
    have hle : ℓ ≤ 2 := Nat.le_of_dvd (by omega)
      ((ZMod.natCast_eq_zero_iff 2 ℓ).mp (by simpa using hz))
    omega
  { val := diagonal fun r ↦ if r = i then (2 : ZMod ℓ) else if r = j then (2 : ZMod ℓ)⁻¹ else 1
    inv := diagonal fun r ↦ if r = i then (2 : ZMod ℓ)⁻¹ else if r = j then (2 : ZMod ℓ) else 1
    val_inv := by
      rw [diagonal_mul_diagonal]
      refine (congrArg diagonal (funext fun r ↦ ?_)).trans diagonal_one
      by_cases hri : r = i
      · simp only [hri, ↓reduceIte, mul_inv_cancel₀ h2]
      · by_cases hrj : r = j
        · subst hrj
          simp only [hij.symm, ↓reduceIte, inv_mul_cancel₀ h2]
        · simp only [hri, hrj, ↓reduceIte, mul_one]
    inv_val := by
      rw [diagonal_mul_diagonal]
      refine (congrArg diagonal (funext fun r ↦ ?_)).trans diagonal_one
      by_cases hri : r = i
      · simp only [hri, ↓reduceIte, inv_mul_cancel₀ h2]
      · by_cases hrj : r = j
        · subst hrj
          simp only [hij.symm, ↓reduceIte, mul_inv_cancel₀ h2]
        · simp only [hri, hrj, ↓reduceIte, mul_one] }
private theorem zmod_two_three_ne_zero {ℓ : ℕ} [Fact (Nat.Prime ℓ)] (hℓ : 5 ≤ ℓ) :
    (2 : ZMod ℓ) ≠ 0 ∧ (3 : ZMod ℓ) ≠ 0 := by
  refine ⟨fun h2 ↦ ?_, fun h3 ↦ ?_⟩
  · have hle : ℓ ≤ 2 := Nat.le_of_dvd (by omega)
      ((ZMod.natCast_eq_zero_iff 2 ℓ).mp (by simpa using h2))
    omega
  · have hle : ℓ ≤ 3 := Nat.le_of_dvd (by omega)
      ((ZMod.natCast_eq_zero_iff 3 ℓ).mp (by simpa using h3))
    omega
/-- For $\ell \ge 5$, `twoPairDiag` lies in $\mathrm{SL}_n(\mathbb{Z}/\ell\mathbb{Z})$ of coprime
order. -/
theorem twoPairDiag_sl_cop {n ℓ : ℕ} [Fact (Nat.Prime ℓ)] (hℓ : 5 ≤ ℓ) {i j : Fin n} (hij : i ≠ j) :
    twoPairDiag hℓ hij ∈ slSubgroup n (ZMod ℓ) ∧ Nat.Coprime (orderOf (twoPairDiag hℓ hij)) ℓ := by
  have h2 : (2 : ZMod ℓ) ≠ 0 := (zmod_two_three_ne_zero hℓ).1
  have hp : Nat.Prime ℓ := Fact.out
  have hval : (twoPairDiag hℓ hij).1 = diagonal
      (fun r ↦ if r = i then (2 : ZMod ℓ) else if r = j then (2 : ZMod ℓ)⁻¹ else 1) := rfl
  refine ⟨?_, ?_⟩
  · rw [mem_slSubgroup, hval, det_diagonal]
    have hi : i ∈ (Finset.univ : Finset (Fin n)) := Finset.mem_univ i
    have hj : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
    rw [← Finset.mul_prod_erase Finset.univ _ hi, ← Finset.mul_prod_erase _ _ hj]
    simp only [↓reduceIte, hij.symm]
    have hrest : (∏ r ∈ (Finset.univ.erase i).erase j,
        if r = i then (2 : ZMod ℓ) else if r = j then (2 : ZMod ℓ)⁻¹ else 1) = 1 :=
      Finset.prod_eq_one fun r hr ↦ by
        simp [(Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1, (Finset.mem_erase.mp hr).1]
    rw [hrest, mul_one, mul_inv_cancel₀ h2]
  · have hpow : (twoPairDiag hℓ hij) ^ (ℓ - 1) = 1 := Units.ext <| by
      rw [Units.val_pow_eq_pow_val, Units.val_one, hval, diagonal_pow]
      ext r s
      by_cases hrs : r = s
      · subst hrs
        rw [diagonal_apply_eq, one_apply_eq, Pi.pow_apply]
        by_cases hri : r = i
        · simp only [hri, ↓reduceIte, ZMod.pow_card_sub_one_eq_one h2]
        · by_cases hrj : r = j
          · subst hrj
            simp only [hij.symm, ↓reduceIte, ZMod.pow_card_sub_one_eq_one (inv_ne_zero h2)]
          · simp only [hri, hrj, ↓reduceIte, one_pow]
      · rw [diagonal_apply_ne _ hrs, one_apply_ne hrs]
    have hcop_tot : Nat.Coprime (ℓ - 1) ℓ := Nat.coprime_comm.mp
      (hp.coprime_iff_not_dvd.mpr fun hd ↦ by
        have hle : ℓ ≤ ℓ - 1 := Nat.le_of_dvd (by omega) hd
        omega)
    exact hcop_tot.coprime_dvd_left (orderOf_dvd_of_pow_eq_one hpow)
/-- Elementary transvection $I_n + c E_{i j}$ ($i \ne j$) embedded in $\mathrm{GL}_n(R)$. -/
def transvecGL {n : ℕ} {R : Type*} [CommRing R] {i j : Fin n} (hij : i ≠ j) (c : R) :
    GeneralLinearGroup (Fin n) R := SpecialLinearGroup.toGL (SpecialLinearGroup.transvection hij c)
/-- Zero parameter sends `transvecGL` to the identity element of $\mathrm{GL}_n(R)$. -/
theorem transvecGL_zero {n : ℕ} {R : Type*} [CommRing R] {i j : Fin n} (hij : i ≠ j) :
    transvecGL hij (0 : R) = 1 := by simp [transvecGL]
private theorem diag_single_mem_coprimeSpan {n ℓ : ℕ} [Fact (Nat.Prime ℓ)] (hn : 2 ≤ n) (hℓ : 5 ≤ ℓ)
    (i : Fin n) : single i i (1 : ZMod ℓ) ∈ coprimeSpan ℓ (slSubgroup n (ZMod ℓ)) := by
  rcases zmod_two_three_ne_zero hℓ with ⟨h2, h3⟩
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  obtain ⟨j, hij⟩ : ∃ j : Fin n, i ≠ j :=
    if h0 : i = i0 then ⟨i1, fun h1 ↦ by
      have hv := congrArg Fin.val (h0.symm.trans h1)
      dsimp [i0, i1] at hv
      omega⟩ else ⟨i0, h0⟩
  let g1 := twoPairDiag hℓ hij
  let g2 := twoPairDiag hℓ hij.symm
  have hg1 : g1.1 ∈ coprimeSpan ℓ (slSubgroup n (ZMod ℓ)) :=
    Submodule.subset_span ⟨g1, (twoPairDiag_sl_cop hℓ hij).1, (twoPairDiag_sl_cop hℓ hij).2, rfl⟩
  have hg2 : g2.1 ∈ coprimeSpan ℓ (slSubgroup n (ZMod ℓ)) :=
    Submodule.subset_span ⟨g2, (twoPairDiag_sl_cop hℓ hij.symm).1,
      (twoPairDiag_sl_cop hℓ hij.symm).2, rfl⟩
  have hI : (1 : Matrix (Fin n) (Fin n) (ZMod ℓ)) ∈ coprimeSpan ℓ (slSubgroup n (ZMod ℓ)) :=
    Submodule.subset_span (one_mem_coprime ℓ _)
  have hcomb_mem : (g1.1 - 1) + (2 : ZMod ℓ)⁻¹ • (g2.1 - 1) ∈
      coprimeSpan ℓ (slSubgroup n (ZMod ℓ)) :=
    Submodule.add_mem _ (Submodule.sub_mem _ hg1 hI)
      (Submodule.smul_mem _ _ (Submodule.sub_mem _ hg2 hI))
  let c : ZMod ℓ := 1 - (2 : ZMod ℓ)⁻¹ * (2 : ZMod ℓ)⁻¹
  have hc_ne : c ≠ 0 := by
    have hc_eq : c = (3 : ZMod ℓ) * ((2 : ZMod ℓ) * 2)⁻¹ := by
      dsimp [c]
      field_simp [h2]
      ring
    exact hc_eq ▸ mul_ne_zero h3 (inv_ne_zero (mul_ne_zero h2 h2))
  have hv1 : g1.1 = diagonal
      (fun r ↦ if r = i then (2 : ZMod ℓ) else if r = j then (2 : ZMod ℓ)⁻¹ else 1) := rfl
  have hv2 : g2.1 = diagonal
      (fun r ↦ if r = j then (2 : ZMod ℓ) else if r = i then (2 : ZMod ℓ)⁻¹ else 1) := rfl
  have hcomb_eq : (g1.1 - 1) + (2 : ZMod ℓ)⁻¹ • (g2.1 - 1) = c • single i i (1 : ZMod ℓ) :=
    Matrix.ext fun r s ↦ by
      rw [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.sub_apply,
        Matrix.smul_apply, smul_eq_mul, smul_eq_mul, hv1, hv2, single_apply]
      by_cases hrs : r = s
      · subst hrs
        rw [diagonal_apply_eq, diagonal_apply_eq, one_apply_eq]
        by_cases hri : r = i
        · subst hri
          simp only [hij, ↓reduceIte, and_self, mul_one, c]
          field_simp [h2]
          ring
        · have hri' : ¬(i = r) := fun h ↦ hri h.symm
          by_cases hrj : r = j
          · subst hrj
            simp only [hij.symm, hij, ↓reduceIte, and_self, mul_zero]
            field_simp [h2]
            ring
          · simp only [hri, hri', hrj, ↓reduceIte, false_and, mul_zero]
            ring
      · have hne : ¬(i = r ∧ i = s) := fun h ↦ hrs (h.1.symm.trans h.2)
        rw [diagonal_apply_ne _ hrs, diagonal_apply_ne _ hrs, one_apply_ne hrs]
        simp only [hne, ↓reduceIte, sub_self, mul_zero, add_zero]
  rw [hcomb_eq] at hcomb_mem
  simpa [smul_smul, inv_mul_cancel₀ hc_ne] using
    Submodule.smul_mem (coprimeSpan ℓ (slSubgroup n (ZMod ℓ))) c⁻¹ hcomb_mem
private theorem offdiag_single_mem_coprimeSpan {n ℓ : ℕ} [Fact (Nat.Prime ℓ)]
    (hℓ : 5 ≤ ℓ) {i j : Fin n} (hij : i ≠ j) :
    single i j (1 : ZMod ℓ) ∈ coprimeSpan ℓ (slSubgroup n (ZMod ℓ)) := by
  rcases zmod_two_three_ne_zero hℓ with ⟨h2, h3⟩
  let g := twoPairDiag hℓ hij
  let t := transvecGL hij (1 : ZMod ℓ)
  let g' := t * g * t⁻¹
  have ht_sl : t ∈ slSubgroup n (ZMod ℓ) := ⟨_, rfl⟩
  have hg_sl := (twoPairDiag_sl_cop hℓ hij).1
  have hg_cop := (twoPairDiag_sl_cop hℓ hij).2
  have hg'_sl : g' ∈ slSubgroup n (ZMod ℓ) := mul_mem (mul_mem ht_sl hg_sl) (inv_mem ht_sl)
  have hg'_cop : Nat.Coprime (orderOf g') ℓ := (MulEquiv.orderOf_eq (MulAut.conj t) g).symm ▸ hg_cop
  have hdiff_mem : g'.1 - g.1 ∈ coprimeSpan ℓ (slSubgroup n (ZMod ℓ)) :=
    Submodule.sub_mem _ (Submodule.subset_span ⟨g', hg'_sl, hg'_cop, rfl⟩)
      (Submodule.subset_span ⟨g, hg_sl, hg_cop, rfl⟩)
  let c : ZMod ℓ := (2 : ZMod ℓ)⁻¹ - 2
  have hc_ne : c ≠ 0 := by
    have hc_eq : c = -(3 : ZMod ℓ) * (2 : ZMod ℓ)⁻¹ := by
      dsimp [c]
      field_simp [h2]
      ring
    exact hc_eq ▸ mul_ne_zero (neg_ne_zero.mpr h3) (inv_ne_zero h2)
  have htinv_val : (t⁻¹).1 = 1 - single i j (1 : ZMod ℓ) := by
    have hinv : t⁻¹ = transvecGL hij (-1 : ZMod ℓ) := by
      unfold t transvecGL
      rw [← map_inv, SpecialLinearGroup.transvection_inv]
    rw [hinv]
    change (1 : Matrix (Fin n) (Fin n) (ZMod ℓ)) + single i j (-1 : ZMod ℓ) = _
    ext r s
    simp only [Matrix.add_apply, Matrix.sub_apply, single_apply]
    split_ifs
    · ring
    · ring
  let d : Fin n → ZMod ℓ := fun r ↦ if r = i then (2 : ZMod ℓ) else if r = j then 2⁻¹ else 1
  have hDg : g.1 = diagonal d := rfl
  have hED : single i j (1 : ZMod ℓ) * g.1 = (2 : ZMod ℓ)⁻¹ • single i j (1 : ZMod ℓ) :=
    Matrix.ext fun r s ↦ by
      rw [hDg, mul_diagonal, Matrix.smul_apply, smul_eq_mul, single_apply]
      by_cases hrs : i = r ∧ j = s
      · rcases hrs with ⟨rfl, rfl⟩
        simp [d, hij.symm]
      · simp only [hrs, ↓reduceIte, zero_mul, mul_zero]
  have hDE : g.1 * single i j (1 : ZMod ℓ) = (2 : ZMod ℓ) • single i j (1 : ZMod ℓ) :=
    Matrix.ext fun r s ↦ by
      rw [hDg, diagonal_mul, Matrix.smul_apply, smul_eq_mul, single_apply]
      by_cases hrs : i = r ∧ j = s
      · rcases hrs with ⟨rfl, rfl⟩
        simp [d]
      · simp only [hrs, ↓reduceIte, mul_zero]
  have hEE : single i j (1 : ZMod ℓ) * single i j (1 : ZMod ℓ) = 0 := Matrix.ext fun r s ↦ by
    rw [Matrix.mul_apply, Matrix.zero_apply]
    refine Finset.sum_eq_zero fun x _ ↦ ?_
    by_cases hxj : j = x
    · subst hxj
      rw [single_apply_of_row_ne hij j s 1, mul_zero]
    · rw [single_apply_of_col_ne i r hxj 1, zero_mul]
  have hdiff_eq : g'.1 - g.1 = c • single i j (1 : ZMod ℓ) := by
    change t.1 * g.1 * (t⁻¹).1 - g.1 = _
    have ht_val : t.1 = 1 + single i j (1 : ZMod ℓ) := rfl
    rw [ht_val, htinv_val]
    calc
      (1 + single i j 1) * g.1 * (1 - single i j 1) - g.1
          = (g.1 + (2 : ZMod ℓ)⁻¹ • single i j 1) * (1 - single i j 1) - g.1 := by
            rw [add_mul, one_mul, hED]
      _ = (g.1 + (2 : ZMod ℓ)⁻¹ • single i j 1) - (g.1 * single i j 1 +
            ((2 : ZMod ℓ)⁻¹ • single i j 1) * single i j 1) - g.1 := by
            rw [mul_sub, mul_one, add_mul]
      _ = ((2 : ZMod ℓ)⁻¹ - 2) • single i j 1 := by
            rw [smul_mul_assoc, hDE, hEE, smul_zero, add_zero, sub_smul]
            abel
  rw [hdiff_eq] at hdiff_mem
  simpa [smul_smul, inv_mul_cancel₀ hc_ne] using
    Submodule.smul_mem (coprimeSpan ℓ (slSubgroup n (ZMod ℓ))) c⁻¹ hdiff_mem
/-- Full spanning of prime-to-$\ell$ elements in $\mathrm{SL}_n(\mathbb{Z}/\ell\mathbb{Z})$. -/
theorem sl_coprimeSpan_top {n ℓ : ℕ} [Fact (Nat.Prime ℓ)] (hn : 2 ≤ n) (hℓ : 5 ≤ ℓ) :
    coprimeSpan ℓ (slSubgroup n (ZMod ℓ)) = ⊤ := by
  rw [eq_top_iff]
  intro M _
  rw [matrix_eq_sum_ebasis M]
  refine Submodule.sum_mem _ fun i _ ↦ Submodule.sum_mem _ fun j _ ↦
    Submodule.smul_mem _ (M i j) ?_
  by_cases hij : i = j
  · exact hij ▸ diag_single_mem_coprimeSpan hn hℓ i
  · exact offdiag_single_mem_coprimeSpan hℓ hij
/-- `IsThorneAdequate` for $\mathrm{SL}_n(\mathbb{Z}/\ell\mathbb{Z})$ when $n \ge 2$,
$\ell \ge 5$, and $\gcd(\ell, n) = 1$. -/
theorem sl_zmod_adequate {n ℓ : ℕ} [Fact (Nat.Prime ℓ)] (hn : 2 ≤ n) (hℓ : 5 ≤ ℓ)
    (hcop : Nat.Coprime ℓ n) : IsThorneAdequate ℓ (slSubgroup n (ZMod ℓ)) :=
  adeq_of_span_top hn (natCast_zmod_ne hcop).1 (sl_coprimeSpan_top hn hℓ)
/-- `IsThorneAdequate` for $\mathrm{SL}_n(\mathbb{Z}/\ell\mathbb{Z})$ when $n \ge 2$ and
$\ell > 2(n + 1)$. -/
theorem sl_adeq_of_gt_bd {n ℓ : ℕ} [Fact (Nat.Prime ℓ)] (hn : 2 ≤ n) (hgt : thorneBound n < ℓ) :
    IsThorneAdequate ℓ (slSubgroup n (ZMod ℓ)) := by
  have hp : Nat.Prime ℓ := Fact.out
  have h6 : 6 ≤ thorneBound n := thorneBound_ge_six hn
  exact sl_zmod_adequate hn (by omega) (coprime_of_gt_bd hn hp hgt).1
/-- `IsThorneAdequate` for $\mathrm{GL}_n(\mathbb{Z}/\ell\mathbb{Z})$ when $n \ge 2$ and
$\ell > 2(n + 1)$. -/
theorem gl_adeq_of_gt_bd {n ℓ : ℕ} [Fact (Nat.Prime ℓ)] (hn : 2 ≤ n) (hgt : thorneBound n < ℓ) :
    IsThorneAdequate ℓ (⊤ : Subgroup (GeneralLinearGroup (Fin n) (ZMod ℓ))) :=
  adeq_mono le_top (sl_adeq_of_gt_bd hn hgt)

/-! ### 4. Linearly Disjoint Solvable Avoidance and Residual Image Preservation -/

/-- If $H_1 \sqcup H_2 = \top$ with $H_2$ normal in $G$, then $H_1$ surjects onto $G / H_2$. -/
theorem surj_quot_of_sup {G : Type*} [Group G] {H₁ H₂ : Subgroup G} [H₂.Normal]
    (hsup : H₁ ⊔ H₂ = ⊤) : Function.Surjective ((QuotientGroup.mk' H₂).comp H₁.subtype) := by
  let π := QuotientGroup.mk' H₂
  let R : Subgroup (G ⧸ H₂) := ((QuotientGroup.mk' H₂).comp H₁.subtype).range
  have hH2 : H₂ ≤ R.comap π := fun x hx ↦ by
    have hx0 : π x = 1 := (QuotientGroup.eq_one_iff x).mpr hx
    exact Subgroup.mem_comap.mpr (hx0.symm ▸ R.one_mem)
  have htop : (⊤ : Subgroup G) ≤ R.comap π := hsup ▸ sup_le (fun x hx ↦ ⟨⟨x, hx⟩, rfl⟩) hH2
  intro q
  obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective H₂ q
  exact htop (Subgroup.mem_top g)
/-- Restricting $\rho : G \to Q$ to $H_1$ preserves its image when $H_1 \sqcup H_2 = \top$. -/
theorem range_restrict_eq {G Q : Type*} [Group G] [Group Q] {H₁ H₂ : Subgroup G} (ρ : G →* Q)
    (hsup : H₁ ⊔ H₂ = ⊤) (hker : H₂ ≤ ρ.ker) : (ρ.comp H₁.subtype).range = ρ.range := by
  refine le_antisymm (fun _ ⟨⟨x, _⟩, hy⟩ ↦ ⟨x, hy⟩) ?_
  let S : Subgroup G := ((ρ.comp H₁.subtype).range).comap ρ
  have h2 : H₂ ≤ S := fun x hx ↦
    Subgroup.mem_comap.mpr ((hker hx).symm ▸ Subgroup.one_mem (ρ.comp H₁.subtype).range)
  have htop : (⊤ : Subgroup G) ≤ S := hsup ▸ sup_le (fun x hx ↦ ⟨⟨x, hx⟩, rfl⟩) h2
  rintro y ⟨g, rfl⟩
  exact htop (Subgroup.mem_top g)
/-- Subgroup restriction along $H_1$ with $H_1 \sqcup H_2 = \top$ preserves `IsThorneAdequate`. -/
theorem adeq_restrict_sup {G : Type*} [Group G] {n : ℕ} {k : Type*} [Field k] (ℓ : ℕ)
    {H₁ H₂ : Subgroup G} (rBar : G →* GeneralLinearGroup (Fin n) k) (hsup : H₁ ⊔ H₂ = ⊤)
    (hker : H₂ ≤ rBar.ker) :
    IsThorneAdequate ℓ (rBar.comp H₁.subtype).range ↔ IsThorneAdequate ℓ rBar.range := by
  rw [range_restrict_eq rBar hsup hker]
/-- Linearly disjoint intermediate fields have Galois fixing subgroups generating $\mathrm{Gal}$. -/
theorem sup_fix_of_disj {F E : Type*} [Field F] [Field E] [Algebra F E] [FiniteDimensional F E]
    [IsGalois F E] {A B : IntermediateField F E} (hdisj : A.LinearDisjoint B) :
    A.fixingSubgroup ⊔ B.fixingSubgroup = ⊤ := by
  let H : Subgroup (E ≃ₐ[F] E) := A.fixingSubgroup ⊔ B.fixingSubgroup
  have hbot : IntermediateField.fixedField H = ⊥ := le_bot_iff.mp (hdisj.inf_eq_bot ▸
    le_inf (IsGalois.fixedField_le_iff_fixingSubgroup_le.mpr le_sup_left)
      (IsGalois.fixedField_le_iff_fixingSubgroup_le.mpr le_sup_right))
  calc
    H = (IntermediateField.fixedField H).fixingSubgroup :=
      (IntermediateField.fixingSubgroup_fixedField H).symm
    _ = (⊥ : IntermediateField F E).fixingSubgroup := by rw [hbot]
    _ = ⊤ := IntermediateField.fixingSubgroup_bot
/-- Restricting a Galois representation along a linearly disjoint field $A$ preserves its image. -/
theorem gal_range_of_disj {F E : Type*} [Field F] [Field E] [Algebra F E]
    [FiniteDimensional F E] [IsGalois F E] {A B : IntermediateField F E} {n : ℕ} {k : Type*}
    [Field k] (rBar : (E ≃ₐ[F] E) →* GeneralLinearGroup (Fin n) k)
    (hdisj : A.LinearDisjoint B) (hker : B.fixingSubgroup ≤ rBar.ker) :
    (rBar.comp A.fixingSubgroup.subtype).range = rBar.range :=
  range_restrict_eq rBar (sup_fix_of_disj hdisj) hker
/-- Restricting along a linearly disjoint Galois base change preserves `IsThorneAdequate`. -/
theorem gal_adeq_of_disj {F E : Type*} [Field F] [Field E] [Algebra F E] [FiniteDimensional F E]
    [IsGalois F E] {A B : IntermediateField F E} {n : ℕ} {k : Type*} [Field k] (ℓ : ℕ)
    (rBar : (E ≃ₐ[F] E) →* GeneralLinearGroup (Fin n) k) (hdisj : A.LinearDisjoint B)
    (hker : B.fixingSubgroup ≤ rBar.ker) :
    IsThorneAdequate ℓ (rBar.comp A.fixingSubgroup.subtype).range ↔ IsThorneAdequate ℓ rBar.range :=
  adeq_restrict_sup ℓ rBar (sup_fix_of_disj hdisj) hker
/-- Iterated $m$-step solvable tower preservation of full residual image and `IsThorneAdequate`. -/
theorem tower_adeq_pres {G : Type*} [Group G] {n : ℕ} {k : Type*} [Field k] (ℓ : ℕ)
    (H : ℕ → Subgroup G) (K : Subgroup G) (rBar : G →* GeneralLinearGroup (Fin n) k)
    (h0 : H 0 = ⊤) (hstep : ∀ i : ℕ, H i ≤ H (i + 1) ⊔ K) (hker : K ≤ rBar.ker) (m : ℕ) :
    (rBar.comp (H m).subtype).range = rBar.range ∧
      (IsThorneAdequate ℓ (rBar.comp (H m).subtype).range ↔ IsThorneAdequate ℓ rBar.range) := by
  have hsup : ∀ t : ℕ, H t ⊔ K = ⊤ := fun t ↦ by
    induction t with
    | zero => rw [h0, top_sup_eq]
    | succ r ih => exact eq_top_iff.mpr (ih ▸ sup_le (hstep r) le_sup_right)
  exact ⟨range_restrict_eq rBar (hsup m) hker, adeq_restrict_sup ℓ rBar (hsup m) hker⟩
/-- Composite modulus governing prime-conductor cyclic avoidance with splitting on $S$. -/
def avoidMod (S : Finset ℕ) (D d : ℕ) : ℕ := 2 * max 1 d * max 1 D * ∏ p ∈ S, max 1 p
/-- Lower bound `2 ≤ avoidMod S D d` for arbitrary $S$, $D$, and $d$. -/
theorem two_le_avoidMod (S : Finset ℕ) (D d : ℕ) : 2 ≤ avoidMod S D d := by
  unfold avoidMod
  have hprod : 1 ≤ ∏ p ∈ S, max 1 p := Finset.one_le_prod fun p _ ↦ le_max_left 1 p
  have h2 : 2 ≤ 2 * max 1 d * max 1 D := le_trans (by omega) (Nat.le_mul_of_pos_right _ (by omega))
  exact le_trans h2 (Nat.le_mul_of_pos_right _ (by omega))
/-- Existence of arbitrarily large prime conductors $q > B$ outside $S$ congruent to $1$. -/
theorem exists_avoid_prime (S : Finset ℕ) (D d B : ℕ) :
    ∃ q : ℕ, B < q ∧ Nat.Prime q ∧ (q ∉ S ∧ q ≡ 1 [MOD avoidMod S D d]) := by
  have h2 : 2 ≤ avoidMod S D d := two_le_avoidMod S D d
  obtain ⟨q, hgt, hprime, hmod⟩ := Nat.forall_exists_prime_gt_and_modEq
    (max B (S.sup id)) (q := avoidMod S D d) (a := 1) (by omega) (Nat.coprime_one_left _)
  refine ⟨q, lt_of_le_of_lt (le_max_left _ _) hgt, hprime, ⟨fun hmem ↦ ?_, hmod⟩⟩
  have hle : q ≤ S.sup id := Finset.le_sup (f := id) hmem
  have hlt : S.sup id < q := lt_of_le_of_lt (le_max_right _ _) hgt
  omega
/-- Arithmetic consequences of $q \equiv 1 \pmod{\mathrm{avoidMod}(S, D, d)}$. -/
theorem avoid_prime_props {S : Finset ℕ} {D d q : ℕ} (hd : 1 ≤ d) (hD : 1 ≤ D) (hq : 1 ≤ q)
    (hmod : q ≡ 1 [MOD avoidMod S D d]) :
    Nat.Coprime q D ∧ 2 * d ∣ q - 1 ∧ ∀ p ∈ S, 1 ≤ p → q ≡ 1 [MOD p] := by
  let M := avoidMod S D d
  have h2M : 2 ≤ M := two_le_avoidMod S D d
  have hdvdM : M ∣ q - 1 := by
    have hm : q % M = 1 % M := hmod
    have hdiv := (Nat.div_add_mod q M).symm
    rw [Nat.mod_eq_of_lt (by omega : 1 < M)] at hm
    rw [hm] at hdiv
    exact ⟨q / M, by omega⟩
  have h2d_dvd : 2 * d ∣ M := by
    dsimp [M, avoidMod]
    rw [max_eq_right hd]
    exact ⟨max 1 D * ∏ p ∈ S, max 1 p, by ring⟩
  have hD_dvd : D ∣ M := by
    dsimp [M, avoidMod]
    rw [max_eq_right hD]
    exact ⟨2 * max 1 d * ∏ p ∈ S, max 1 p, by ring⟩
  refine ⟨Nat.coprime_of_dvd' fun r _ hrq hrD ↦ ?_,
    dvd_trans h2d_dvd hdvdM, fun p hp hp1 ↦ ?_⟩
  · have hr1 : r ∣ q - (q - 1) := Nat.dvd_sub hrq (dvd_trans hrD (dvd_trans hD_dvd hdvdM))
    rwa [show q - (q - 1) = 1 by omega] at hr1
  · have hdvd_prod : max 1 p ∣ ∏ x ∈ S, max 1 x := Finset.dvd_prod_of_mem (fun x ↦ max 1 x) hp
    rw [max_eq_right hp1] at hdvd_prod
    exact hmod.of_dvd (dvd_mul_of_dvd_right hdvd_prod (2 * max 1 d * max 1 D))
/-- Recursive sequence of strictly increasing avoidance primes splitting on $S$. -/
noncomputable def avoidTowerSeq (S : Finset ℕ) (D d B : ℕ) : ℕ → ℕ
  | 0 => Classical.choose (exists_avoid_prime S D d B)
  | i + 1 => Classical.choose (exists_avoid_prime S D d (avoidTowerSeq S D d B i))
/-- Every prime in `avoidTowerSeq S D d B` exceeds $B$, avoids $S$, and satisfies congruence. -/
theorem avoidTowerSeq_spec (S : Finset ℕ) (D d B i : ℕ) :
    B < avoidTowerSeq S D d B i ∧ Nat.Prime (avoidTowerSeq S D d B i) ∧
      avoidTowerSeq S D d B i ∉ S ∧ avoidTowerSeq S D d B i ≡ 1 [MOD avoidMod S D d] := by
  induction i with
  | zero =>
    have h0 := Classical.choose_spec (exists_avoid_prime S D d B)
    exact ⟨h0.1, h0.2.1, h0.2.2.1, h0.2.2.2⟩
  | succ r ih =>
    have hr := Classical.choose_spec (exists_avoid_prime S D d (avoidTowerSeq S D d B r))
    exact ⟨lt_trans ih.1 hr.1, hr.2.1, hr.2.2.1, hr.2.2.2⟩
/-- Strict monotonicity and pairwise coprimality of the prime conductors in `avoidTowerSeq`. -/
theorem avoidTowerSeq_mono (S : Finset ℕ) (D d B : ℕ) :
    StrictMono (avoidTowerSeq S D d B) ∧
      ∀ i j : ℕ, i ≠ j → Nat.Coprime (avoidTowerSeq S D d B i) (avoidTowerSeq S D d B j) := by
  have hsm : StrictMono (avoidTowerSeq S D d B) := strictMono_nat_of_lt_succ fun i ↦
    (Classical.choose_spec (exists_avoid_prime S D d (avoidTowerSeq S D d B i))).1
  exact ⟨hsm, fun i j hij ↦ (Nat.coprime_primes (avoidTowerSeq_spec S D d B i).2.1
    (avoidTowerSeq_spec S D d B j).2.1).mpr (hsm.injective.ne hij)⟩

/-! ### 5. Real-Place Polarization Parity and Exact Skew Dimension $n(n - 1)/2$ -/

/-- Strict upper-triangular coordinate index pairs $\{(i, j) \mid i < j\}$. -/
def UpperPair (n : ℕ) : Type := {p : Fin n × Fin n // p.1 < p.2}
/-- Row coordinate projection on `UpperPair n`. -/
def upperRow {n : ℕ} (p : UpperPair n) : Fin n := p.1.1
/-- Column coordinate projection on `UpperPair n`. -/
def upperCol {n : ℕ} (p : UpperPair n) : Fin n := p.1.2
/-- Strict ordering `upperRow p < upperCol p` for every `p : UpperPair n`. -/
theorem upperRow_lt {n : ℕ} (p : UpperPair n) : upperRow p < upperCol p := p.2
/-- Finite type instance on `UpperPair n`. -/
scoped instance instFinUpper (n : ℕ) : Fintype (UpperPair n) :=
  Subtype.fintype (fun p : Fin n × Fin n ↦ p.1 < p.2)
/-- Decidable equality instance on `UpperPair n`. -/
scoped instance instDecUpper (n : ℕ) : DecidableEq (UpperPair n) :=
  inferInstanceAs (DecidableEq {p : Fin n × Fin n // p.1 < p.2})
/-- Cardinality of strict upper-triangular coordinate pairs in dimension $n$. -/
def skewCount (n : ℕ) : ℕ := Fintype.card (UpperPair n)
/-- Vanishing of `skewCount` at dimension zero. -/
@[scoped simp] theorem skewCount_zero : skewCount 0 = 0 := by
  unfold skewCount UpperPair
  exact Fintype.card_eq_zero_iff.mpr ⟨fun p ↦ Nat.not_lt_zero p.1.1.1 p.1.1.2⟩
/-- Exact parity and closed formula `skewCount n = n * (n - 1) / 2` for $n \ge 1$. -/
theorem skewCount_eq {n : ℕ} (hn : 1 ≤ n) :
    Even (n * (n - 1)) ∧ 2 * skewCount n = n * (n - 1) ∧ skewCount n = n * (n - 1) / 2 := by
  let diagS : Finset (Fin n × Fin n) := Finset.univ.filter fun p ↦ p.1 = p.2
  let upperS : Finset (Fin n × Fin n) := Finset.univ.filter fun p ↦ p.1 < p.2
  let lowerS : Finset (Fin n × Fin n) := Finset.univ.filter fun p ↦ p.2 < p.1
  have hup : upperS.card = skewCount n :=
    (Fintype.card_subtype (fun p : Fin n × Fin n ↦ p.1 < p.2)).symm
  have hlow : lowerS.card = upperS.card :=
    Finset.card_bij (fun p _ ↦ (p.2, p.1)) (fun p hp ↦ by simpa [lowerS, upperS] using hp)
      (fun _ _ _ _ heq ↦ Prod.ext (Prod.ext_iff.mp heq).2 (Prod.ext_iff.mp heq).1)
      (fun p hp ↦ ⟨(p.2, p.1), by simpa [lowerS, upperS] using hp, rfl⟩)
  have hdiag : diagS.card = n := by
    have hbij : (Finset.univ : Finset (Fin n)).card = diagS.card :=
      Finset.card_bij (fun i _ ↦ (i, i)) (fun _ _ ↦ by simp [diagS])
        (fun _ _ _ _ heq ↦ (Prod.ext_iff.mp heq).1)
        (fun p hp ↦ ⟨p.1, Finset.mem_univ _, Prod.ext rfl (by simpa [diagS] using hp)⟩)
    rw [Finset.card_univ, Fintype.card_fin] at hbij
    exact hbij.symm
  have hdisj1 : Disjoint diagS upperS := Finset.disjoint_left.mpr fun p h1 h2 ↦
    (ne_of_lt (Finset.mem_filter.mp h2).2) (Finset.mem_filter.mp h1).2
  have hdisj2 : Disjoint (diagS ∪ upperS) lowerS := Finset.disjoint_left.mpr fun p h12 h3 ↦ by
    have h3' := (Finset.mem_filter.mp h3).2
    rcases Finset.mem_union.mp h12 with h1 | h2
    · exact (ne_of_lt h3') (Finset.mem_filter.mp h1).2.symm
    · exact lt_asymm (Finset.mem_filter.mp h2).2 h3'
  have huniv : (diagS ∪ upperS) ∪ lowerS = Finset.univ := Finset.ext fun p ↦ by
    simp only [Finset.mem_union, diagS, upperS, lowerS, Finset.mem_filter, Finset.mem_univ,
      true_and, iff_true]
    rcases lt_trichotomy p.1 p.2 with hlt | heq | hgt
    · exact Or.inl (Or.inr hlt)
    · exact Or.inl (Or.inl heq)
    · exact Or.inr hgt
  have hc := congrArg Finset.card huniv
  rw [Finset.card_union_of_disjoint hdisj2, Finset.card_union_of_disjoint hdisj1,
    hdiag, hlow, hup, Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at hc
  have hsub : n * (n - 1) + n = n * n := by
    rcases Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0) with ⟨m, rfl⟩
    rw [Nat.succ_eq_add_one, show m + 1 - 1 = m by omega]
    ring
  exact ⟨⟨skewCount n, by omega⟩, by omega, by omega⟩
/-- Submodule $\{A \in M_n(K) \mid A^T = -A\}$ of skew-symmetric $n \times n$ matrices. -/
def skewSub (n : ℕ) (K : Type*) [CommRing K] : Submodule K (Matrix (Fin n) (Fin n) K) where
  carrier := {A | Aᵀ = -A}
  add_mem' {A B} hA hB := by
    change (A + B)ᵀ = -(A + B)
    rw [transpose_add, hA, hB, neg_add]
  zero_mem' := by simp
  smul_mem' c {A} hA := by
    change (c • A)ᵀ = -(c • A)
    rw [transpose_smul, hA, smul_neg]
/-- Membership in `skewSub n K` holds if and only if $A^T = -A$. -/
@[scoped simp] theorem mem_skewSub {n : ℕ} {K : Type*} [CommRing K]
    (A : Matrix (Fin n) (Fin n) K) : A ∈ skewSub n K ↔ Aᵀ = -A := Iff.rfl
/-- Submodule $\{A \in M_n(K) \mid A^T = A\}$ of symmetric $n \times n$ matrices. -/
def symmSub (n : ℕ) (K : Type*) [CommRing K] : Submodule K (Matrix (Fin n) (Fin n) K) where
  carrier := {A | Aᵀ = A}
  add_mem' {A B} hA hB := by
    change (A + B)ᵀ = A + B
    rw [transpose_add, hA, hB]
  zero_mem' := by simp
  smul_mem' c {A} hA := by
    change (c • A)ᵀ = c • A
    rw [transpose_smul, hA]
/-- Membership in `symmSub n K` holds if and only if $A^T = A$. -/
@[scoped simp] theorem mem_symmSub {n : ℕ} {K : Type*} [CommRing K]
    (A : Matrix (Fin n) (Fin n) K) : A ∈ symmSub n K ↔ Aᵀ = A := Iff.rfl
/-- Diagonal entries of any skew-symmetric matrix over a characteristic-zero field vanish. -/
theorem skewDiag_zero {n : ℕ} {K : Type*} [Field K] [CharZero K]
    {A : Matrix (Fin n) (Fin n) K} (hA : A ∈ skewSub n K) (i : Fin n) : A i i = 0 := by
  have hi : A i i = -A i i := by simpa using congrArg (fun M ↦ M i i) hA
  exact (mul_eq_zero.mp (by linear_combination hi : (2 : K) * A i i = 0)).resolve_left two_ne_zero
/-- Symmetric part $(1 / 2)(A + A^T)$ of an $n \times n$ matrix in characteristic zero. -/
def symmPart {n : ℕ} {K : Type*} [Field K] [CharZero K] (A : Matrix (Fin n) (Fin n) K) :
    Matrix (Fin n) (Fin n) K := ((Units.mk0 (2 : K) two_ne_zero)⁻¹ : K) • (A + Aᵀ)
/-- Skew-symmetric part $(1 / 2)(A - A^T)$ of an $n \times n$ matrix in characteristic zero. -/
def skewPart {n : ℕ} {K : Type*} [Field K] [CharZero K] (A : Matrix (Fin n) (Fin n) K) :
    Matrix (Fin n) (Fin n) K := ((Units.mk0 (2 : K) two_ne_zero)⁻¹ : K) • (A - Aᵀ)
/-- Additive decomposition of $A \in M_n(K)$ into symmetric and skew-symmetric parts. -/
theorem symm_skew_decomp {n : ℕ} {K : Type*} [Field K] [CharZero K] (A : Matrix (Fin n) (Fin n) K) :
    symmPart A ∈ symmSub n K ∧ skewPart A ∈ skewSub n K ∧ symmPart A + skewPart A = A := by
  refine ⟨by rw [mem_symmSub, symmPart, transpose_smul, transpose_add, transpose_transpose,
      add_comm], by rw [mem_skewSub, skewPart, transpose_smul, transpose_sub, transpose_transpose,
      ← smul_neg, neg_sub], Matrix.ext fun i j ↦ ?_⟩
  simp only [symmPart, skewPart, Units.val_mk0,
    Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  field_simp [two_ne_zero]
  ring
/-- Direct-sum complementarity $M_n(K) = \mathrm{Sym}_n(K) \oplus \mathfrak{so}_n(K)$. -/
theorem isCompl_symm_skew (n : ℕ) (K : Type*) [Field K] [CharZero K] :
    IsCompl (symmSub n K) (skewSub n K) := by
  refine IsCompl.of_eq (eq_bot_iff.mpr fun A hA ↦ Matrix.ext fun i j ↦ ?_)
    (eq_top_iff.mpr fun A _ ↦ (symm_skew_decomp A).2.2 ▸
      Submodule.add_mem_sup (symm_skew_decomp A).1 (symm_skew_decomp A).2.1)
  have hij : A i j = -A i j := by simpa using congrArg (fun M ↦ M i j) (hA.1.symm.trans hA.2)
  exact (mul_eq_zero.mp (by linear_combination hij : (2 : K) * A i j = 0)).resolve_left two_ne_zero
/-- Elementary skew-symmetric basis matrix $E_{i j} - E_{j i}$ attached to $p = (i < j)$. -/
def skewElem {n : ℕ} (K : Type*) [CommRing K] (p : UpperPair n) : Matrix (Fin n) (Fin n) K :=
  single (upperRow p) (upperCol p) 1 - single (upperCol p) (upperRow p) 1
/-- Every `skewElem K p` belongs to `skewSub n K`. -/
theorem skewElem_mem {n : ℕ} (K : Type*) [CommRing K] (p : UpperPair n) :
    skewElem K p ∈ skewSub n K := by
  rw [mem_skewSub, skewElem, transpose_sub, transpose_single, transpose_single, neg_sub]
private theorem upperPair_ext {n : ℕ} {p q : UpperPair n} (hr : upperRow p = upperRow q)
    (hc : upperCol p = upperCol q) : p = q := Subtype.ext (Prod.ext hr hc)
private theorem skewElem_apply_zero {n : ℕ} {K : Type*} [CommRing K] (p : UpperPair n) {i j : Fin n}
    (h1 : ¬(upperRow p = i ∧ upperCol p = j)) (h2 : ¬(upperCol p = i ∧ upperRow p = j)) :
    skewElem K p i j = 0 := by
  rw [skewElem, Matrix.sub_apply, single_apply, single_apply]
  simp only [h1, h2, ↓reduceIte, sub_zero]
/-- Linear equivalence between `skewSub n K` and strict upper-triangular coordinates. -/
def skewEquiv (n : ℕ) (K : Type*) [Field K] [CharZero K] :
    skewSub n K ≃ₗ[K] (UpperPair n → K) where
  toFun A p := A.1 (upperRow p) (upperCol p)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun c := ⟨∑ p : UpperPair n, c p • skewElem K p,
    Submodule.sum_mem _ fun p _ ↦ Submodule.smul_mem _ (c p) (skewElem_mem K p)⟩
  left_inv A := Subtype.ext <| Matrix.ext fun i j ↦ by
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    rcases lt_trichotomy i j with hij | rfl | hji
    · let u : UpperPair n := ⟨(i, j), hij⟩
      rw [Finset.sum_eq_single u]
      · change A.1 i j * skewElem K u i j = A.1 i j
        rw [skewElem, Matrix.sub_apply]
        change A.1 i j * (single i j 1 i j - single j i 1 i j) = A.1 i j
        rw [single_apply_same, single_apply_of_row_ne (ne_of_gt hij) i j 1, sub_zero, mul_one]
      · intro p _ hp
        exact mul_eq_zero_of_right _ (skewElem_apply_zero p (fun h ↦ hp (upperPair_ext h.1 h.2))
          (fun h ↦ lt_asymm hij (lt_of_lt_of_eq (lt_of_eq_of_lt h.2.symm (upperRow_lt p)) h.1)))
      · exact fun hp0 ↦ absurd (Finset.mem_univ u) hp0
    · rw [skewDiag_zero A.2 i]
      exact Finset.sum_eq_zero fun p _ ↦ mul_eq_zero_of_right _ (skewElem_apply_zero p
        (fun h ↦ (ne_of_lt (upperRow_lt p)) (h.1.trans h.2.symm))
        (fun h ↦ (ne_of_lt (upperRow_lt p)) (h.2.trans h.1.symm)))
    · let u : UpperPair n := ⟨(j, i), hji⟩
      rw [Finset.sum_eq_single u]
      · have hskew : A.1 j i = -A.1 i j := by simpa using congrArg (fun M ↦ M i j) A.2
        change A.1 j i * skewElem K u i j = A.1 i j
        rw [skewElem, Matrix.sub_apply]
        change A.1 j i * (single j i 1 i j - single i j 1 i j) = A.1 i j
        rw [single_apply_of_row_ne (ne_of_lt hji) i j 1, single_apply_same, zero_sub, hskew,
          neg_mul_neg, mul_one]
      · intro p _ hp
        exact mul_eq_zero_of_right _ (skewElem_apply_zero p
          (fun h ↦ lt_asymm hji (lt_of_lt_of_eq (lt_of_eq_of_lt h.1.symm (upperRow_lt p)) h.2))
          (fun h ↦ hp (upperPair_ext h.2 h.1)))
      · exact fun hp0 ↦ absurd (Finset.mem_univ u) hp0
  right_inv c := funext fun p ↦ by
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single p]
    · rw [skewElem, Matrix.sub_apply, single_apply_same,
        single_apply_of_row_ne (ne_of_gt (upperRow_lt p)) (upperRow p) (upperCol p) 1,
        sub_zero, mul_one]
    · intro q _ hq
      rw [skewElem_apply_zero q (fun h ↦ hq (upperPair_ext h.1 h.2))
        (fun h ↦ lt_asymm (upperRow_lt p)
          (lt_of_lt_of_eq (lt_of_eq_of_lt h.2.symm (upperRow_lt q)) h.1)), mul_zero]
    · exact fun hp ↦ absurd (Finset.mem_univ p) hp
/-- Canonical $K$-basis of `skewSub n K` indexed by strict upper-triangular pairs `UpperPair n`. -/
noncomputable def skewBasis (n : ℕ) (K : Type*) [Field K] [CharZero K] :
    Module.Basis (UpperPair n) K (skewSub n K) :=
  Module.Basis.ofRepr ((skewEquiv n K).trans (Finsupp.linearEquivFunOnFinite K K _).symm)
/-- Coordinate evaluation of `skewBasis` extracts strict upper-triangular matrix entries. -/
@[scoped simp] theorem skewBasis_repr {n : ℕ} {K : Type*} [Field K] [CharZero K] (A : skewSub n K)
    (p : UpperPair n) : (skewBasis n K).repr A p = A.1 (upperRow p) (upperCol p) := rfl
/-- Exact skew-symmetric coordinate cardinality $n(n - 1)/2$ and coordinate bijection. -/
theorem skew_dim_exact {n : ℕ} (hn : 1 ≤ n) (K : Type*) [Field K] [CharZero K] :
    Even (n * (n - 1)) ∧ Fintype.card (UpperPair n) = n * (n - 1) / 2 ∧
      Function.Bijective (skewEquiv n K) :=
  ⟨(skewCount_eq hn).1, (skewCount_eq hn).2.2, (skewEquiv n K).bijective⟩
/-- Real-place Galois-invariant adjoint tangent submodule $\{X \in M_n(K) \mid J X^T = -X J\}$. -/
def polarTanSub {n : ℕ} {K : Type*} [CommRing K] (J : Matrix (Fin n) (Fin n) K) :
    Submodule K (Matrix (Fin n) (Fin n) K) where
  carrier := {X | J * Xᵀ = -(X * J)}
  add_mem' {X Y} hX hY := by
    change J * (X + Y)ᵀ = -((X + Y) * J)
    rw [transpose_add, mul_add, hX, hY, add_mul, neg_add]
  zero_mem' := by simp
  smul_mem' c {X} hX := by
    change J * (c • X)ᵀ = -((c • X) * J)
    rw [transpose_smul, mul_smul_comm, hX, smul_mul_assoc, smul_neg]
/-- Right multiplication by invertible symmetric $J$ identifies `polarTanSub J` with `skewSub`. -/
noncomputable def polarTanEquiv {n : ℕ} {K : Type*} [CommRing K]
    {J : Matrix (Fin n) (Fin n) K} (hdet : IsUnit J.det) (hJ : Jᵀ = J) :
    polarTanSub J ≃ₗ[K] skewSub n K where
  toFun X := ⟨X.1 * J, by rw [mem_skewSub, transpose_mul, hJ]
                          exact X.2⟩
  map_add' X Y := Subtype.ext (add_mul X.1 Y.1 J)
  map_smul' c X := Subtype.ext (smul_mul_assoc c X.1 J)
  invFun A := ⟨A.1 * J⁻¹, by
    have hAt : A.1ᵀ = -A.1 := A.2
    change J * (A.1 * J⁻¹)ᵀ = -(A.1 * J⁻¹ * J)
    rw [transpose_mul, transpose_nonsing_inv, hJ, hAt, mul_neg, mul_neg, neg_inj,
      ← Matrix.mul_assoc, mul_nonsing_inv _ hdet, one_mul,
      Matrix.mul_assoc, nonsing_inv_mul _ hdet, mul_one]⟩
  left_inv X := Subtype.ext (by
    change X.1 * J * J⁻¹ = X.1
    rw [Matrix.mul_assoc, mul_nonsing_inv _ hdet, mul_one])
  right_inv A := Subtype.ext (by
    change A.1 * J⁻¹ * J = A.1
    rw [Matrix.mul_assoc, nonsing_inv_mul _ hdet, mul_one])
/-- Underlying matrix evaluation of `polarTanEquiv` as right multiplication by $J$. -/
@[scoped simp] theorem polarTanEquiv_coe {n : ℕ} {K : Type*} [CommRing K]
    {J : Matrix (Fin n) (Fin n) K} (hdet : IsUnit J.det) (hJ : Jᵀ = J) (X : polarTanSub J) :
    ((polarTanEquiv hdet hJ X : skewSub n K) : Matrix (Fin n) (Fin n) K) = X.1 * J := rfl
/-- Totally real base-change invariance of $\nu = -1$ and skew dimension $n(n - 1)/2$. -/
theorem totReal_invar {Pl Pl' : Type*} {n : ℕ} {K : Type*} [Field K] [CharZero K]
    (hn : 1 ≤ n) (res : Pl' → Pl) (J : Pl → Matrix (Fin n) (Fin n) K) (ν : Pl → K)
    (hdet : ∀ v : Pl, IsUnit (J v).det) (hJt : ∀ v : Pl, (J v)ᵀ = (-ν v) • J v)
    (hν : ∀ v : Pl, ν v = -1) (w' : Pl') :
    ν (res w') = -1 ∧ Even (n * (n - 1)) ∧ Fintype.card (UpperPair n) = n * (n - 1) / 2 ∧
      Nonempty (polarTanSub (J (res w')) ≃ₗ[K] (UpperPair n → K)) := by
  have hsym : (J (res w'))ᵀ = J (res w') := by rw [hJt (res w'), hν (res w'), neg_neg, one_smul]
  exact ⟨hν (res w'), (skewCount_eq hn).1, (skewCount_eq hn).2.2,
    ⟨(polarTanEquiv (hdet (res w')) hsym).trans (skewEquiv n K)⟩⟩

/-! ### 6. Sharpness and Obstruction Counterexamples -/

/-- Scoped primality fact instance for $\ell = 3$. -/
scoped instance instFactThree : Fact (Nat.Prime 3) := ⟨by norm_num⟩
/-- Scoped primality fact instance for $\ell = 7$. -/
scoped instance instFactSeven : Fact (Nat.Prime 7) := ⟨by norm_num⟩
/-- Scoped primality fact instance for $\ell = 11$. -/
scoped instance instFactEleven : Fact (Nat.Prime 11) := ⟨by norm_num⟩
/-- Sharpness 1: When $\ell \mid n$, $\mathrm{tr}(I_n) = 0$ and `IsThorneAdequate` fails. -/
theorem not_adeq_of_dvd {n ℓ : ℕ} [Fact (Nat.Prime ℓ)] (hn : 1 ≤ n) (hdvd : ℓ ∣ n)
    (Γ : Subgroup (GeneralLinearGroup (Fin n) (ZMod ℓ))) :
    (1 : Matrix (Fin n) (Fin n) (ZMod ℓ)).trace = 0 ∧
      ¬ IsCompl (scalarSub n (ZMod ℓ)) (tracelessSub n (ZMod ℓ)) ∧ ¬ IsThorneAdequate ℓ Γ := by
  have hcast : (n : ZMod ℓ) = 0 := (ZMod.natCast_eq_zero_iff n ℓ).mpr hdvd
  have htr : (1 : Matrix (Fin n) (Fin n) (ZMod ℓ)).trace = 0 :=
    (trace_one_eq_cast n (ZMod ℓ)).trans hcast
  refine ⟨htr, fun hcompl ↦ ?_, fun hadeq ↦ hadeq.2.1 hcast⟩
  have hmem : (1 : Matrix (Fin n) (Fin n) (ZMod ℓ)) ∈
      scalarSub n (ZMod ℓ) ⊓ tracelessSub n (ZMod ℓ) := ⟨Submodule.subset_span rfl, htr⟩
  rw [hcompl.inf_eq_bot, Submodule.mem_bot] at hmem
  exact one_ne_zero (congrArg (fun M ↦ M ⟨0, hn⟩ ⟨0, hn⟩) hmem)
/-- Closed counterexample at $(n, \ell) = (3, 3)$: $\mathrm{GL}_3(\mathbb{F}_3)$ is not adequate. -/
theorem not_adeq_dim3_p3 :
    (1 : Matrix (Fin 3) (Fin 3) (ZMod 3)).trace = 0 ∧
      ¬ IsThorneAdequate 3 (⊤ : Subgroup (GeneralLinearGroup (Fin 3) (ZMod 3))) :=
  ⟨(not_adeq_of_dvd (n := 3) (ℓ := 3) (by omega) (dvd_refl 3) ⊤).1,
    (not_adeq_of_dvd (n := 3) (ℓ := 3) (by omega) (dvd_refl 3) ⊤).2.2⟩
/-- Sharpness 2: Any subgroup $H_1 \le \ker(\bar{r})$ collapses the restricted image to $\bot$. -/
theorem collapse_of_le_ker {G : Type*} [Group G] {n : ℕ} {k : Type*} [Field k] (ℓ : ℕ)
    {H₁ : Subgroup G} (rBar : G →* GeneralLinearGroup (Fin n) k) (hle : H₁ ≤ rBar.ker) :
    (rBar.comp H₁.subtype).range = ⊥ ∧ ¬ IsThorneAdequate ℓ (rBar.comp H₁.subtype).range := by
  have hbot : (rBar.comp H₁.subtype).range = ⊥ :=
    eq_bot_iff.mpr fun g ⟨⟨_, hh⟩, hg⟩ ↦ hg ▸ Subgroup.mem_bot.mpr (hle hh)
  refine ⟨hbot, hbot ▸ fun hadeq ↦ ?_⟩
  have hn : 2 ≤ n := hadeq.1
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  have hij : i0 ≠ i1 := fun h ↦ by
    have hv := congrArg Fin.val h
    dsimp [i0, i1] at hv
    omega
  obtain ⟨g, hg, _, htr⟩ := adeq_trace_sep hadeq (M := single i0 i1 (1 : k)) (fun h0 ↦
    one_ne_zero (by simpa using congrArg (fun M ↦ M i0 i1) h0 : (1 : k) = 0))
  rw [Subgroup.mem_bot.mp hg, Units.val_one, tracePair_comm] at htr
  exact htr (by simpa [tracePair, one_mul, one_apply_ne hij.symm] using
    tracePair_single (1 : Matrix (Fin n) (Fin n) k) i1 i0)
/-- First-factor projection on $\mathrm{GL}_2(\mathbb{F}_7) \times \mathrm{GL}_2(\mathbb{F}_7)$. -/
def fstGL2Mod7 :
    GeneralLinearGroup (Fin 2) (ZMod 7) × GeneralLinearGroup (Fin 2) (ZMod 7) →*
      GeneralLinearGroup (Fin 2) (ZMod 7) :=
  MonoidHom.fst _ _
/-- Closed counterexample at $(n, \ell) = (2, 7)$: non-disjoint kernel subgroup collapses image. -/
theorem collapse_dim2_p7 :
    fstGL2Mod7 1 = 1 ∧ fstGL2Mod7.ker ≠ ⊥ ∧ IsThorneAdequate 7 fstGL2Mod7.range ∧
      ¬ IsThorneAdequate 7 (fstGL2Mod7.comp fstGL2Mod7.ker.subtype).range := by
  let G := GeneralLinearGroup (Fin 2) (ZMod 7)
  let rBar : G × G →* G := fstGL2Mod7
  have hrange : rBar.range = ⊤ := eq_top_iff.mpr fun g _ ↦ ⟨(g, 1), rfl⟩
  have hker_ne : rBar.ker ≠ ⊥ := fun hbot ↦ by
    let t : G := transvecGL (n := 2) (R := ZMod 7) (i := 0) (j := 1) (by omega) 1
    have hmem : ((1 : G), t) ∈ rBar.ker := rfl
    rw [hbot, Subgroup.mem_bot] at hmem
    have ht1 : t.1 = 1 := congrArg Units.val (Prod.ext_iff.mp hmem).2
    have h01 : t.1 0 1 = 0 := by rw [ht1, one_apply_ne (by omega)]
    have ht_def : t.1 = 1 + single (0 : Fin 2) 1 (1 : ZMod 7) := rfl
    rw [ht_def, Matrix.add_apply, one_apply_ne (by omega), single_apply_same, zero_add] at h01
    exact one_ne_zero h01
  have hadeq : IsThorneAdequate 7 rBar.range :=
    hrange ▸ gl_adeq_of_gt_bd (by omega) (by norm_num [thorneBound])
  exact ⟨rfl, hker_ne, hadeq, (collapse_of_le_ker 7 rBar le_rfl).2⟩
/-- Sharpness 3: In odd dimension $n$ in characteristic zero, every $J^T = -J$ has $\det J = 0$. -/
theorem det_zero_odd_skew {n : ℕ} {K : Type*} [Field K] [CharZero K] (hodd : Odd n)
    {J : Matrix (Fin n) (Fin n) K} (hJ : Jᵀ = -J) : J.det = 0 ∧ ¬ IsUnit J.det := by
  have hdet : J.det = -J.det := by
    calc
      J.det = (Jᵀ).det := (det_transpose J).symm
      _ = (-J).det := by rw [hJ]
      _ = (-1 : K) ^ n * J.det := by simp [det_neg]
      _ = -J.det := by rw [hodd.neg_one_pow, neg_one_mul]
  have hz : J.det = 0 :=
    (mul_eq_zero.mp (by linear_combination hdet : (2 : K) * J.det = 0)).resolve_left two_ne_zero
  exact ⟨hz, fun hu ↦ hu.ne_zero hz⟩
/-- Closed parity obstruction in dimension $n = 3$: no invertible skew-symmetric matrix over ℚ. -/
theorem no_even_pol_dim3 : ¬ ∃ J : Matrix (Fin 3) (Fin 3) ℚ, Jᵀ = -J ∧ IsUnit J.det :=
  fun ⟨_, hJ, hu⟩ ↦ (det_zero_odd_skew (n := 3) ⟨1, by ring⟩ hJ).2 hu
/-- Odd-dimension congruence obstruction: when $n$ is odd and $C^2 = I_n$, $C J C^T \ne -J$. -/
theorem odd_no_neg_congr {n : ℕ} {K : Type*} [Field K] [CharZero K] (hodd : Odd n)
    {C J : Matrix (Fin n) (Fin n) K} (hC : C * C = 1) (hdet : IsUnit J.det) :
    C * J * Cᵀ ≠ -J := fun heq ↦ by
  have hC2 : C.det * C.det = 1 := by rw [← det_mul, hC, det_one]
  have hL : (C * J * Cᵀ).det = J.det := by
    rw [det_mul, det_mul, det_transpose]
    linear_combination J.det * hC2
  have hd := congrArg Matrix.det heq
  rw [hL, show (-J).det = -J.det by simp [det_neg, hodd.neg_one_pow]] at hd
  exact hdet.ne_zero
    ((mul_eq_zero.mp (by linear_combination hd : (2 : K) * J.det = 0)).resolve_left two_ne_zero)

/-! ### 7. Pure-Data Structures and Closed Realizations in Dimensions $2$ and $3$ -/

/-- Pure-data residual linear image $(n, \ell)$ record carrying $\Gamma$ and probe matrix $M$. -/
structure ModPrimeImage (n ℓ : ℕ) where
  /-- Residual subgroup $\Gamma \le \mathrm{GL}_n(\mathbb{Z}/\ell\mathbb{Z})$. -/
  imgGrp : Subgroup (GeneralLinearGroup (Fin n) (ZMod ℓ))
  /-- Nonzero probe endomorphism $M \in M_n(\mathbb{Z}/\ell\mathbb{Z})$ tested by trace duality. -/
  probeMat : Matrix (Fin n) (Fin n) (ZMod ℓ)
/-- Nonzero trace-duality separation of `M` against a prime-to-$\ell$ element of $\Gamma$. -/
def HasTraceSep {n ℓ : ℕ} [Fact (Nat.Prime ℓ)] (Γ : Subgroup (GeneralLinearGroup (Fin n) (ZMod ℓ)))
    (M : Matrix (Fin n) (Fin n) (ZMod ℓ)) : Prop :=
  M ≠ 0 ∧ ∃ g ∈ Γ, Nat.Coprime (orderOf g) ℓ ∧ tracePair M g.1 ≠ 0
/-- Adequacy and trace-separation predicate reading every field of `ModPrimeImage n ℓ`. -/
def IsAdequateImage {n ℓ : ℕ} [Fact (Nat.Prime ℓ)] (I : ModPrimeImage n ℓ) : Prop :=
  thorneBound n < ℓ ∧ IsThorneAdequate ℓ I.imgGrp ∧ HasTraceSep I.imgGrp I.probeMat
/-- Closed ground `ModPrimeImage 2 7` with $\Gamma = \mathrm{SL}_2(\mathbb{F}_7)$ and skew probe. -/
def imgDim2Mod7 : ModPrimeImage 2 7 where
  imgGrp := slSubgroup 2 (ZMod 7)
  probeMat := of ![![(0 : ZMod 7), 1], ![-1, 0]]
/-- Closed ground `ModPrimeImage 3 11` with $\Gamma = \mathrm{GL}_3(\mathbb{F}_{11})$ and probe. -/
def imgDim3Mod11 : ModPrimeImage 3 11 where
  imgGrp := ⊤
  probeMat := of ![![(0 : ZMod 11), 1, 2], ![-1, 0, 3], ![-2, -3, 0]]
/-- Verification of `IsAdequateImage` and field evaluations on `imgDim2Mod7`. -/
theorem imgDim2Mod7_adeq :
    IsAdequateImage imgDim2Mod7 ∧ imgDim2Mod7.imgGrp = slSubgroup 2 (ZMod 7) ∧
      imgDim2Mod7.probeMat 0 1 = 1 ∧ imgDim2Mod7.probeMat 1 0 = -1 := by
  have hadeq : IsThorneAdequate 7 imgDim2Mod7.imgGrp :=
    sl_adeq_of_gt_bd (by omega) (by norm_num [thorneBound])
  have hprobe : imgDim2Mod7.probeMat ≠ 0 := fun h0 ↦
    one_ne_zero (congrArg (fun M : Matrix (Fin 2) (Fin 2) (ZMod 7) ↦ M 0 1) h0)
  exact ⟨⟨by norm_num [thorneBound], hadeq, ⟨hprobe, adeq_trace_sep hadeq hprobe⟩⟩, rfl, rfl, rfl⟩
/-- Verification of `IsAdequateImage` and field evaluations on `imgDim3Mod11`. -/
theorem imgDim3Mod11_adeq :
    IsAdequateImage imgDim3Mod11 ∧ imgDim3Mod11.imgGrp = ⊤ ∧
      imgDim3Mod11.probeMat 0 2 = 2 ∧ imgDim3Mod11.probeMat 1 2 = 3 := by
  have hadeq : IsThorneAdequate 11 imgDim3Mod11.imgGrp :=
    gl_adeq_of_gt_bd (by omega) (by norm_num [thorneBound])
  have hprobe : imgDim3Mod11.probeMat ≠ 0 := fun h0 ↦
    one_ne_zero (congrArg (fun M : Matrix (Fin 3) (Fin 3) (ZMod 11) ↦ M 0 1) h0)
  exact ⟨⟨by norm_num [thorneBound], hadeq, ⟨hprobe, adeq_trace_sep hadeq hprobe⟩⟩, rfl, rfl, rfl⟩
/-- Pure-data $m$-step cyclic totally real avoidance tower specification. -/
structure AvoidTower (m : ℕ) where
  /-- Galois representation dimension $n$. -/
  dim : ℕ
  /-- Residual prime $\ell$. -/
  primeMod : ℕ
  /-- Prime cyclic extension step degree $d$. -/
  cycDeg : ℕ
  /-- Ramification avoidance modulus $D$. -/
  avoidCond : ℕ
  /-- Finite set $S$ of prescribed completely split primes. -/
  badPrimes : Finset ℕ
  /-- Prime conductors $(q_0, \dots, q_{m-1})$ of the cyclic steps. -/
  conductors : Fin m → ℕ
/-- Dimension, residual prime, and cyclic prime-degree bounds on `AvoidTower m`. -/
def HasTowerParams {m : ℕ} (T : AvoidTower m) : Prop :=
  2 ≤ T.dim ∧ thorneBound T.dim < T.primeMod ∧ Nat.Prime T.primeMod ∧ Nat.Prime T.cycDeg
/-- Totally real cyclic degree divisibility and complete-splitting condition at conductor $q$. -/
def IsSplitCond {m : ℕ} (T : AvoidTower m) (q : ℕ) : Prop :=
  1 ≤ T.avoidCond ∧ 2 ≤ q ∧ 2 * T.cycDeg ∣ q - 1 ∧ ∀ p ∈ T.badPrimes, 1 ≤ p → q ≡ 1 [MOD p]
/-- Per-conductor prime-splitting and coprimality condition for `AvoidTower m`. -/
def IsTowerStep {m : ℕ} (T : AvoidTower m) (i : Fin m) : Prop :=
  Nat.Prime (T.conductors i) ∧ T.conductors i ∉ T.badPrimes ∧
    Nat.Coprime (T.conductors i) (T.avoidCond * T.primeMod) ∧ IsSplitCond T (T.conductors i)
/-- Disjointness and complete-splitting predicate reading every field of `AvoidTower m`. -/
def IsDisjointTower {m : ℕ} (T : AvoidTower m) : Prop :=
  1 ≤ m ∧ HasTowerParams T ∧ (∀ i : Fin m, IsTowerStep T i) ∧ StrictMono T.conductors
/-- Closed 2-step ground `AvoidTower 2` at $(n, \ell, d) = (2, 7, 3)$ with $(61, 181)$. -/
def towerDim2Mod7 : AvoidTower 2 where
  dim := 2
  primeMod := 7
  cycDeg := 3
  avoidCond := 14
  badPrimes := {2, 5}
  conductors := ![61, 181]
/-- Closed 3-step ground `AvoidTower 3` at $(n, \ell, d) = (3, 11, 5)$ with $(421, 631, 1051)$. -/
def towerDim3Mod11 : AvoidTower 3 where
  dim := 3
  primeMod := 11
  cycDeg := 5
  avoidCond := 33
  badPrimes := {2, 3, 7}
  conductors := ![421, 631, 1051]
private theorem step_dim2_aux (i : Fin 2) (hq : Nat.Prime (towerDim2Mod7.conductors i))
    (hnot : towerDim2Mod7.conductors i ∉ ({2, 5} : Finset ℕ))
    (hcop : Nat.Coprime (towerDim2Mod7.conductors i) (14 * 7))
    (hdvd : 2 * 3 ∣ towerDim2Mod7.conductors i - 1) (hm2 : towerDim2Mod7.conductors i ≡ 1 [MOD 2])
    (hm5 : towerDim2Mod7.conductors i ≡ 1 [MOD 5]) : IsTowerStep towerDim2Mod7 i :=
  ⟨hq, hnot, hcop, ⟨by norm_num [towerDim2Mod7], hq.two_le, hdvd, fun p hp _ ↦
    (Finset.mem_insert.mp hp).elim (fun h2 ↦ h2 ▸ hm2) (fun h5 ↦ Finset.mem_singleton.mp h5 ▸ hm5)⟩⟩
private theorem step_dim3_aux (i : Fin 3) (hq : Nat.Prime (towerDim3Mod11.conductors i))
    (hnot : towerDim3Mod11.conductors i ∉ ({2, 3, 7} : Finset ℕ))
    (hcop : Nat.Coprime (towerDim3Mod11.conductors i) (33 * 11))
    (hdvd : 2 * 5 ∣ towerDim3Mod11.conductors i - 1)
    (hm2 : towerDim3Mod11.conductors i ≡ 1 [MOD 2]) (hm3 : towerDim3Mod11.conductors i ≡ 1 [MOD 3])
    (hm7 : towerDim3Mod11.conductors i ≡ 1 [MOD 7]) : IsTowerStep towerDim3Mod11 i := by
  refine ⟨hq, hnot, hcop, ⟨by norm_num [towerDim3Mod11], hq.two_le, hdvd, fun p hp _ ↦ ?_⟩⟩
  rcases Finset.mem_insert.mp hp with rfl | hp37
  · exact hm2
  · exact (Finset.mem_insert.mp hp37).elim (fun h3 ↦ h3 ▸ hm3)
      (fun h7 ↦ Finset.mem_singleton.mp h7 ▸ hm7)
/-- Verification of `IsDisjointTower` and field evaluations on `towerDim2Mod7`. -/
theorem towerDim2_sound :
    IsDisjointTower towerDim2Mod7 ∧ towerDim2Mod7.dim = 2 ∧
      towerDim2Mod7.conductors 0 = 61 ∧ towerDim2Mod7.conductors 1 = 181 := by
  refine ⟨⟨by omega, ⟨by norm_num [towerDim2Mod7], by norm_num [towerDim2Mod7, thorneBound],
    by norm_num [towerDim2Mod7], by norm_num [towerDim2Mod7]⟩, fun i ↦ ?_,
    Fin.strictMono_iff_lt_succ.mpr fun i ↦ ?_⟩, rfl, rfl, rfl⟩
  · fin_cases i
    · exact step_dim2_aux 0 (by norm_num [towerDim2Mod7]) (by simp [towerDim2Mod7])
        (by norm_num [towerDim2Mod7]) (by norm_num [towerDim2Mod7])
        (by norm_num [towerDim2Mod7, Nat.ModEq]) (by norm_num [towerDim2Mod7, Nat.ModEq])
    · exact step_dim2_aux 1 (by norm_num [towerDim2Mod7]) (by simp [towerDim2Mod7])
        (by norm_num [towerDim2Mod7]) (by norm_num [towerDim2Mod7])
        (by norm_num [towerDim2Mod7, Nat.ModEq]) (by norm_num [towerDim2Mod7, Nat.ModEq])
  · fin_cases i
    norm_num [towerDim2Mod7]
/-- Verification of `IsDisjointTower` and field evaluations on `towerDim3Mod11`. -/
theorem towerDim3_sound :
    IsDisjointTower towerDim3Mod11 ∧ towerDim3Mod11.dim = 3 ∧
      towerDim3Mod11.conductors 0 = 421 ∧ towerDim3Mod11.conductors 2 = 1051 := by
  refine ⟨⟨by omega, ⟨by norm_num [towerDim3Mod11], by norm_num [towerDim3Mod11, thorneBound],
    by norm_num [towerDim3Mod11], by norm_num [towerDim3Mod11]⟩, fun i ↦ ?_,
    Fin.strictMono_iff_lt_succ.mpr fun i ↦ ?_⟩, rfl, rfl, rfl⟩
  · fin_cases i
    · exact step_dim3_aux 0 (by norm_num [towerDim3Mod11]) (by simp [towerDim3Mod11])
        (by norm_num [towerDim3Mod11]) (by norm_num [towerDim3Mod11])
        (by norm_num [towerDim3Mod11, Nat.ModEq]) (by norm_num [towerDim3Mod11, Nat.ModEq])
        (by norm_num [towerDim3Mod11, Nat.ModEq])
    · exact step_dim3_aux 1 (by norm_num [towerDim3Mod11]) (by simp [towerDim3Mod11])
        (by norm_num [towerDim3Mod11]) (by norm_num [towerDim3Mod11])
        (by norm_num [towerDim3Mod11, Nat.ModEq]) (by norm_num [towerDim3Mod11, Nat.ModEq])
        (by norm_num [towerDim3Mod11, Nat.ModEq])
    · exact step_dim3_aux 2 (by norm_num [towerDim3Mod11]) (by simp [towerDim3Mod11])
        (by norm_num [towerDim3Mod11]) (by norm_num [towerDim3Mod11])
        (by norm_num [towerDim3Mod11, Nat.ModEq]) (by norm_num [towerDim3Mod11, Nat.ModEq])
        (by norm_num [towerDim3Mod11, Nat.ModEq])
  · fin_cases i
    · norm_num [towerDim3Mod11]
    · norm_num [towerDim3Mod11]
/-- Pure-data conjugate-self-dual real-place polarization pair $(C, J, \nu, X)$. -/
structure PolarPair (n : ℕ) (K : Type*) where
  /-- Complex conjugation involution matrix $C$ at a real place. -/
  conjMat : Matrix (Fin n) (Fin n) K
  /-- Nondegenerate polarization pairing matrix $J$. -/
  formMat : Matrix (Fin n) (Fin n) K
  /-- Multiplier character sign $\nu(c_v)$. -/
  multSign : K
  /-- Nonzero Galois-invariant adjoint tangent matrix $X \in \mathfrak{gl}_n(K)$. -/
  skewTan : Matrix (Fin n) (Fin n) K
/-- Involution and congruence compatibility sub-predicate on `PolarPair n K`. -/
def IsPolarInv {n : ℕ} {K : Type*} [CommRing K] (P : PolarPair n K) : Prop :=
  2 ≤ n ∧ P.conjMat ≠ 1 ∧ P.conjMat * P.conjMat = 1 ∧ P.conjMat * P.formMat * P.conjMatᵀ = P.formMat
/-- Nondegenerate odd-multiplier pairing sub-predicate on `PolarPair n K`. -/
def HasOddForm {n : ℕ} {K : Type*} [CommRing K] (P : PolarPair n K) : Prop :=
  IsUnit P.formMat.det ∧ P.multSign = -1 ∧ P.formMatᵀ = (-P.multSign) • P.formMat
/-- Nonzero skew-adjoint tangent element sub-predicate on `PolarPair n K`. -/
def HasSkewTan {n : ℕ} {K : Type*} [CommRing K] (P : PolarPair n K) : Prop :=
  P.skewTan ≠ 0 ∧ P.skewTan ∈ polarTanSub P.formMat ∧ (P.skewTan * P.formMat) ∈ skewSub n K
/-- Odd-multiplier real-place polarization predicate reading all fields of `PolarPair n K`. -/
def IsOddPolar {n : ℕ} {K : Type*} [CommRing K] (P : PolarPair n K) : Prop :=
  IsPolarInv P ∧ HasOddForm P ∧ HasSkewTan P
/-- Consequences of `IsOddPolar`: exact skew dimension $n(n - 1)/2$ and $X J \ne 0$. -/
theorem oddPolar_props {n : ℕ} {K : Type*} [CommRing K] {P : PolarPair n K} (hP : IsOddPolar P) :
    1 ≤ n ∧ Even (n * (n - 1)) ∧ skewCount n = n * (n - 1) / 2 ∧ P.skewTan * P.formMat ≠ 0 := by
  have hn1 : 1 ≤ n := le_trans (by omega : 1 ≤ 2) hP.1.1
  have hsc := skewCount_eq hn1
  refine ⟨hn1, hsc.1, hsc.2.2, fun h0 ↦ hP.2.2.1 ?_⟩
  calc
    P.skewTan = P.skewTan * (P.formMat * P.formMat⁻¹) := by
      rw [mul_nonsing_inv _ hP.2.1.1, mul_one]
    _ = (P.skewTan * P.formMat) * P.formMat⁻¹ := (Matrix.mul_assoc _ _ _).symm
    _ = 0 := by rw [h0, zero_mul]
/-- Closed ground `PolarPair 2 ℚ` with swap conjugation and hyperbolic symmetric pairing. -/
def polarDim2 : PolarPair 2 ℚ where
  conjMat := of ![![(0 : ℚ), 1], ![1, 0]]
  formMat := of ![![(0 : ℚ), 1], ![1, 0]]
  multSign := -1
  skewTan := of ![![(1 : ℚ), 0], ![0, -1]]
/-- Closed ground `PolarPair 3 ℚ` with symmetric pairing of $\det = -2$ and 3D skew tangent. -/
def polarDim3 : PolarPair 3 ℚ where
  conjMat := of ![![(0 : ℚ), 0, 1], ![0, -1, 0], ![1, 0, 0]]
  formMat := of ![![(0 : ℚ), 0, 1], ![0, 2, 0], ![1, 0, 0]]
  multSign := -1
  skewTan := of ![![(1 : ℚ), 2, 0], ![6, 0, -4], ![0, -3, -1]]
private theorem mat2_eq {A B : Matrix (Fin 2) (Fin 2) ℚ}
    (h : A 0 0 = B 0 0 ∧ A 0 1 = B 0 1 ∧ A 1 0 = B 1 0 ∧ A 1 1 = B 1 1) : A = B := by
  ext i j
  fin_cases i
  · fin_cases j
    · exact h.1
    · exact h.2.1
  · fin_cases j
    · exact h.2.2.1
    · exact h.2.2.2
private theorem row3_eq {u v : Fin 3 → ℚ} (h : u 0 = v 0 ∧ u 1 = v 1 ∧ u 2 = v 2) : u = v := by
  ext j
  fin_cases j
  · exact h.1
  · exact h.2.1
  · exact h.2.2
private theorem mat3_rows {A B : Matrix (Fin 3) (Fin 3) ℚ}
    (h0 : A 0 = B 0) (h1 : A 1 = B 1) (h2 : A 2 = B 2) : A = B := by
  ext i j
  fin_cases i
  · exact congrFun h0 j
  · exact congrFun h1 j
  · exact congrFun h2 j
/-- Verification of `IsOddPolar` and exact skew dimension $1$ on `polarDim2`. -/
theorem polarDim2_odd :
    IsOddPolar polarDim2 ∧ skewCount 2 = 1 ∧
      polarDim2.multSign = -1 ∧ (polarDim2.skewTan * polarDim2.formMat) 0 1 = 1 := by
  have hCne : polarDim2.conjMat ≠ 1 := fun h ↦ by
    have h00 := congrArg (fun M ↦ M 0 0) h
    norm_num [polarDim2] at h00
  have hdet : IsUnit polarDim2.formMat.det :=
    (show polarDim2.formMat.det = -1 by norm_num [polarDim2, det_fin_two]) ▸ isUnit_one.neg
  have hJsym : polarDim2.formMatᵀ = polarDim2.formMat := mat2_eq (by norm_num [polarDim2])
  have hJt : polarDim2.formMatᵀ = (-polarDim2.multSign) • polarDim2.formMat := by
    simpa [polarDim2] using hJsym
  have hXne : polarDim2.skewTan ≠ 0 := fun h0 ↦ by
    have h00 := congrArg (fun M ↦ M 0 0) h0
    norm_num [polarDim2] at h00
  have hXtan : polarDim2.skewTan ∈ polarTanSub polarDim2.formMat := by
    change polarDim2.formMat * polarDim2.skewTanᵀ = -(polarDim2.skewTan * polarDim2.formMat)
    exact mat2_eq (by norm_num [polarDim2, Matrix.mul_apply, Fin.sum_univ_two])
  have hodd : IsOddPolar polarDim2 :=
    ⟨⟨by omega, hCne, mat2_eq (by norm_num [polarDim2, Matrix.mul_apply, Fin.sum_univ_two]),
        mat2_eq (by norm_num [polarDim2, Matrix.mul_apply, Fin.sum_univ_two])⟩,
      ⟨hdet, rfl, hJt⟩, ⟨hXne, hXtan, (polarTanEquiv hdet hJsym ⟨_, hXtan⟩).2⟩⟩
  refine ⟨hodd, by simpa using (oddPolar_props hodd).2.2.1, rfl, ?_⟩
  norm_num [polarDim2, Matrix.mul_apply, Fin.sum_univ_two]
/-- Verification of `IsOddPolar` and exact skew dimension $3$ on `polarDim3`. -/
theorem polarDim3_odd :
    IsOddPolar polarDim3 ∧ skewCount 3 = 3 ∧
      polarDim3.formMat.det = -2 ∧ (polarDim3.skewTan * polarDim3.formMat) 0 1 = 4 := by
  have hCne : polarDim3.conjMat ≠ 1 := fun h ↦ by
    have h00 := congrArg (fun M ↦ M 0 0) h
    norm_num [polarDim3] at h00
  have hC2 : polarDim3.conjMat * polarDim3.conjMat = 1 :=
    mat3_rows (row3_eq (by norm_num [polarDim3, Matrix.mul_apply, Fin.sum_univ_three]))
      (row3_eq (by norm_num [polarDim3, Matrix.mul_apply, Fin.sum_univ_three]))
      (row3_eq (by norm_num [polarDim3, Matrix.mul_apply, Fin.sum_univ_three]))
  have hCJC : polarDim3.conjMat * polarDim3.formMat * polarDim3.conjMatᵀ = polarDim3.formMat :=
    mat3_rows (row3_eq (by norm_num [polarDim3, Matrix.mul_apply, Fin.sum_univ_three]))
      (row3_eq (by norm_num [polarDim3, Matrix.mul_apply, Fin.sum_univ_three]))
      (row3_eq (by norm_num [polarDim3, Matrix.mul_apply, Fin.sum_univ_three]))
  have hdet_val : polarDim3.formMat.det = -2 := by norm_num [polarDim3, det_fin_three]
  have hdet : IsUnit polarDim3.formMat.det := hdet_val ▸ IsUnit.mk0 (-2 : ℚ) (by norm_num)
  have hJsym : polarDim3.formMatᵀ = polarDim3.formMat := mat3_rows
    (row3_eq (by norm_num [polarDim3])) (row3_eq (by norm_num [polarDim3]))
    (row3_eq (by norm_num [polarDim3]))
  have hJt : polarDim3.formMatᵀ = (-polarDim3.multSign) • polarDim3.formMat := by
    simpa [polarDim3] using hJsym
  have hXne : polarDim3.skewTan ≠ 0 := fun h0 ↦ by
    have h00 := congrArg (fun M ↦ M 0 0) h0
    norm_num [polarDim3] at h00
  have hXtan : polarDim3.skewTan ∈ polarTanSub polarDim3.formMat := by
    change polarDim3.formMat * polarDim3.skewTanᵀ = -(polarDim3.skewTan * polarDim3.formMat)
    exact mat3_rows (row3_eq (by norm_num [polarDim3, Matrix.mul_apply, Fin.sum_univ_three]))
      (row3_eq (by norm_num [polarDim3, Matrix.mul_apply, Fin.sum_univ_three]))
      (row3_eq (by norm_num [polarDim3, Matrix.mul_apply, Fin.sum_univ_three]))
  have hodd : IsOddPolar polarDim3 := ⟨⟨by omega, hCne, hC2, hCJC⟩, ⟨hdet, rfl, hJt⟩,
    ⟨hXne, hXtan, (polarTanEquiv hdet hJsym ⟨_, hXtan⟩).2⟩⟩
  refine ⟨hodd, by simpa using (oddPolar_props hodd).2.2.1, hdet_val, ?_⟩
  norm_num [polarDim3, Matrix.mul_apply, Fin.sum_univ_three]

/-- Closed `0`-binder witness for `IsAdequateImage` and `HasTraceSep` on `imgDim2Mod7`. -/
theorem imgDim2_witness :
    IsAdequateImage imgDim2Mod7 ∧ HasTraceSep imgDim2Mod7.imgGrp imgDim2Mod7.probeMat :=
  ⟨imgDim2Mod7_adeq.1, imgDim2Mod7_adeq.1.2.2⟩
/-- Closed `0`-binder witness for `IsDisjointTower` and sub-predicates on `towerDim2Mod7`. -/
theorem towerDim2_witness :
    IsDisjointTower towerDim2Mod7 ∧ HasTowerParams towerDim2Mod7 ∧
      IsTowerStep towerDim2Mod7 0 ∧ IsSplitCond towerDim2Mod7 (towerDim2Mod7.conductors 0) :=
  ⟨towerDim2_sound.1, towerDim2_sound.1.2.1, towerDim2_sound.1.2.2.1 0,
    (towerDim2_sound.1.2.2.1 0).2.2.2⟩
/-- Closed `0`-binder witness for `IsOddPolar` and sub-predicates on `polarDim2`. -/
theorem polarDim2_witness :
    IsOddPolar polarDim2 ∧ IsPolarInv polarDim2 ∧ HasOddForm polarDim2 ∧ HasSkewTan polarDim2 :=
  ⟨polarDim2_odd.1, polarDim2_odd.1.1, polarDim2_odd.1.2.1, polarDim2_odd.1.2.2⟩

end NumberTheory.GaloisRepresentations.ThorneAdequateAvoid
