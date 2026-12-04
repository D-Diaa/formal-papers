module

public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Isomorphisms
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Order.Monotone.Basic
public import Mathlib.RingTheory.Finiteness.Defs
public import Mathlib.RingTheory.Ideal.Maps
public import Mathlib.RingTheory.Ideal.Operations
public import Mathlib.RingTheory.Ideal.Quotient.Defs
public import Mathlib.RingTheory.MvPowerSeries.Basic
public import Mathlib.RingTheory.MvPowerSeries.Trunc

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finsupp.Weight
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Nilpotent.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Potentially Semistable and Potentially Crystalline Framed Deformation Rings

This file develops the algebraic and linear-algebraic foundations of Kisin's potentially
semistable and potentially crystalline framed local $\mathrm{GL}_n$-deformation quotients
$R_{\bar{\rho}_w}^{\square, v, \tau}$ across a finite extension $E_w / \mathbb{Q}_\ell$ of degree
$d = [E_w : \mathbb{Q}_\ell] \ge 1$ at an odd prime $\ell \ge 3$.

1. For labeled Hodge--Tate weights $v$ across $d$ embeddings in rank $n \ge 1$, strictly decreasing
   weights yield $d \cdot (n(n - 1) / 2)$ positive root inversions and $K$-dimension
   $d \cdot (n(n - 1) / 2)$ for $(\prod_{\sigma} \mathfrak{gl}_n(K)) / \mathrm{Fil}^0_v$, whereas
   any weight collision strictly lowers this dimension.
2. Over any field $K$, the adjoint commutator $\mathrm{ad}_A(X) = A X - X A$, filtered
   $(\varphi, N)$-modules, and any unobstructed exact framing sequence cancel $h^0 = \dim_K H^0$
   to yield the equidimensional framed tangent dimension $n^2 + d \cdot (n(n - 1) / 2)$ and
   relative flat dimension $1 + n^2 + d \cdot (n(n - 1) / 2)$.
3. For an odd prime $\ell \ge 3$, $\ell$-saturation and the specialization vanishing ideal
   $\bigcap_x \ker(\phi_x)$ construct Kisin's unique reduced $\ell$-torsion-free quotient, while
   truncated evaluation on $K[[X_0, \dots, X_{m-1}]]$ proves formal smoothness across surjective
   square-zero thickenings, complemented by closed ground realizations and sharpness witnesses.
-/

@[expose] public section

open scoped BigOperators Matrix

namespace NumberTheory.GaloisDeformation.PotentiallyCrystallineRing

section HodgeTateFiltration

/-- Ordered index pairs $(i, j)$ at a single embedding satisfying $w(i) > w(j)$. -/
def singlePosRoots {n : ℕ} (w : Fin n → ℤ) : Finset (Fin n × Fin n) :=
  Finset.univ.filter (fun p ↦ w p.2 < w p.1)
/-- The finite set of strictly upper-triangular index pairs $(i, j)$ with $i < j$ in rank $n$. -/
def strictUpperPairs (n : ℕ) : Finset (Fin n × Fin n) := Finset.univ.filter (fun p ↦ p.1 < p.2)
/-- Number of positive root inversions $(i, j)$ with $w(i) > w(j)$ for a weight tuple. -/
def posRootCount {n : ℕ} (w : Fin n → ℤ) : ℕ := (singlePosRoots w).card
/-- Strict Hodge--Tate regularity requiring strictly decreasing weights at every embedding. -/
def IsRegularHT {d n : ℕ} (v : Fin d → Fin n → ℤ) : Prop := ∀ σ : Fin d, StrictAnti (v σ)
/-- Weak Hodge--Tate monotonicity requiring non-increasing weights at every embedding. -/
def IsSemiregularHT {d n : ℕ} (v : Fin d → Fin n → ℤ) : Prop := ∀ σ : Fin d, Antitone (v σ)
/-- Total positive-root inversion count summed across all $d$ embeddings. -/
def filQuotDim {d n : ℕ} (v : Fin d → Fin n → ℤ) : ℕ := ∑ σ : Fin d, posRootCount (v σ)
/-- Membership in the single-embedding positive-root set holds if and only if $w(i) > w(j)$. -/
@[scoped simp] theorem mem_singlePosRoots_iff {n : ℕ} {w : Fin n → ℤ} {p : Fin n × Fin n} : p ∈
    singlePosRoots w ↔ w p.2 < w p.1 := by simp [singlePosRoots]
/-- Membership in the strictly upper-triangular index set holds if and only if $i < j$. -/
@[scoped simp] theorem mem_strictUpperPairs_iff {n : ℕ} {p : Fin n × Fin n} : p ∈
    strictUpperPairs n ↔ p.1 < p.2 := by simp [strictUpperPairs]
/-- Every regular labeled Hodge--Tate weight family is also weakly monotone at every embedding. -/
theorem IsRegularHT.isSemiregularHT {d n : ℕ} {v : Fin d → Fin n → ℤ} (hv : IsRegularHT v) :
    IsSemiregularHT v := fun σ ↦ (hv σ).antitone
/-- Strictly decreasing weights identify positive-root pairs with upper-triangular pairs. -/
theorem singlePosRoots_eq_of_strictAnti {n : ℕ} {w : Fin n → ℤ} (hw : StrictAnti w) :
    singlePosRoots w = strictUpperPairs n := by
  ext p
  simp only [mem_singlePosRoots_iff, mem_strictUpperPairs_iff, hw.lt_iff_gt]
private def swap_emb (n : ℕ) : (Fin n × Fin n) ↪ (Fin n × Fin n) :=
  ⟨Prod.swap, Prod.swap_injective⟩
private def off_diag_set (n : ℕ) : Finset (Fin n × Fin n) :=
  Finset.univ.filter (fun p ↦ p.1 ≠ p.2)
private theorem card_off_diag {n : ℕ} (hn : 1 ≤ n) : (off_diag_set n).card = n * (n - 1) := by
  let diag : Finset (Fin n × Fin n) :=
    Finset.univ.map ⟨fun i : Fin n ↦ (i, i), fun i j h ↦ (Prod.mk.inj h).1⟩
  have hdisj : Disjoint (off_diag_set n) diag := by
    rw [Finset.disjoint_left]
    intro p hp hdiag
    simp only [off_diag_set, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    simp only [diag, Finset.mem_map, Finset.mem_univ, true_and] at hdiag
    rcases hdiag with ⟨i, hi⟩
    exact hp (congrArg Prod.fst hi ▸ congrArg Prod.snd hi)
  have hunion : off_diag_set n ∪ diag = Finset.univ := by
    ext p
    simp only [Finset.mem_union, off_diag_set, Finset.mem_filter, Finset.mem_univ, true_and,
      diag, Finset.mem_map, iff_true]
    by_cases h : p.1 = p.2
    · exact Or.inr ⟨p.1, Prod.ext rfl h⟩
    · exact Or.inl h
  have hcard_univ : (Finset.univ : Finset (Fin n × Fin n)).card = n * n := by
    simp [Fintype.card_prod]
  have hcard_diag : diag.card = n := by simp [diag]
  have hsum : (off_diag_set n).card + diag.card = (Finset.univ : Finset (Fin n × Fin n)).card := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  have hmul : n * (n - 1) + n = n * n := by
    cases n with
    | zero => omega
    | succ k =>
      simp only [Nat.add_sub_cancel]
      ring
  omega
private theorem pos_swap_disj {n : ℕ} (w : Fin n → ℤ) : Disjoint (singlePosRoots w)
    ((singlePosRoots w).map (swap_emb n)) := by
  rw [Finset.disjoint_left]
  intro p hp1 hp2
  rw [mem_singlePosRoots_iff] at hp1
  simp only [Finset.mem_map, mem_singlePosRoots_iff, swap_emb] at hp2
  rcases hp2 with ⟨q, hq, heq⟩
  have h1 : q.2 = p.1 := congrArg Prod.fst heq
  have h2 : q.1 = p.2 := congrArg Prod.snd heq
  rw [h1, h2] at hq
  exact lt_asymm hp1 hq
private theorem pos_swap_sub {n : ℕ} (w : Fin n → ℤ) : singlePosRoots w ∪ (singlePosRoots w).map
    (swap_emb n) ⊆ off_diag_set n := by
  intro p hp
  simp only [Finset.mem_union, mem_singlePosRoots_iff, Finset.mem_map, swap_emb] at hp
  simp only [off_diag_set, Finset.mem_filter, Finset.mem_univ, true_and]
  rcases hp with h | ⟨q, hq, heq⟩
  · intro hEq
    rw [hEq] at h
    exact lt_irrefl _ h
  · intro hEq
    have h1 : q.2 = p.1 := congrArg Prod.fst heq
    have h2 : q.1 = p.2 := congrArg Prod.snd heq
    have hqeq : q.2 = q.1 := by rw [h1, h2, hEq]
    rw [hqeq] at hq
    exact lt_irrefl _ hq
/-- For $n \ge 1$, $n(n - 1)$ is even and upper-triangular pairs have size $n(n - 1) / 2$. -/
theorem card_strictUpperPairs {n : ℕ} (hn : 1 ≤ n) : Even (n * (n - 1)) ∧ (strictUpperPairs
    n).card = n * (n - 1) / 2 := by
  refine ⟨Nat.even_mul_pred_self n, ?_⟩
  let w₀ : Fin n → ℤ := fun i ↦ -(i.1 : ℤ)
  have hw₀ : StrictAnti w₀ := fun i j hij ↦ neg_lt_neg (Int.ofNat_lt.mpr hij)
  have heq := singlePosRoots_eq_of_strictAnti hw₀
  have hunion : strictUpperPairs n ∪ (strictUpperPairs n).map (swap_emb n) = off_diag_set n := by
    rw [← heq]
    apply Finset.Subset.antisymm (pos_swap_sub w₀)
    intro p hp
    simp only [off_diag_set, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    simp only [Finset.mem_union, heq, mem_strictUpperPairs_iff, Finset.mem_map, swap_emb]
    rcases lt_or_gt_of_ne hp with hlt | hgt
    · exact Or.inl hlt
    · exact Or.inr ⟨(p.2, p.1), hgt, rfl⟩
  have hdisj : Disjoint (strictUpperPairs n) ((strictUpperPairs n).map (swap_emb n)) := by
    rw [← heq]
    exact pos_swap_disj w₀
  have hc := Finset.card_union_of_disjoint hdisj
  rw [hunion, Finset.card_map, card_off_diag hn] at hc
  omega
/-- Every strictly decreasing integer tuple of length $n \ge 1$ has $n(n - 1) / 2$ inversions. -/
theorem posRootCount_of_strictAnti {n : ℕ} (hn : 1 ≤ n) {w : Fin n → ℤ} (hw : StrictAnti w) :
    posRootCount w = n * (n - 1) / 2 := by
  rw [posRootCount, singlePosRoots_eq_of_strictAnti hw, (card_strictUpperPairs hn).2]
/-- Every integer tuple of length $n \ge 1$ has at most $n(n - 1) / 2$ positive inversions. -/
theorem posRootCount_le_half {n : ℕ} (hn : 1 ≤ n) (w : Fin n → ℤ) : Even (n * (n - 1)) ∧
    posRootCount w ≤ n * (n - 1) / 2 := by
  refine ⟨Nat.even_mul_pred_self n, ?_⟩
  have hle := Finset.card_le_card (pos_swap_sub w)
  rw [Finset.card_union_of_disjoint (pos_swap_disj w), Finset.card_map, card_off_diag hn] at hle
  unfold posRootCount
  omega
/-- Any weight collision $w(i_1) = w(i_2)$ ($i_1 < i_2$) drops the count below $n(n - 1) / 2$. -/
theorem posRootCount_lt_of_collision {n : ℕ} (hn : 1 ≤ n) {w : Fin n → ℤ} {i₁ i₂ : Fin n} (hlt :
    i₁ < i₂) (heq : w i₁ = w i₂) : posRootCount w < n * (n - 1) / 2 := by
  have hssub : singlePosRoots w ∪ (singlePosRoots w).map (swap_emb n) ⊂ off_diag_set n := by
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨pos_swap_sub w, fun hEq ↦ ?_⟩
    have hmem : (i₁, i₂) ∈ off_diag_set n := by simp [off_diag_set, ne_of_lt hlt]
    rw [← hEq] at hmem
    simp only [Finset.mem_union, mem_singlePosRoots_iff, Finset.mem_map, swap_emb] at hmem
    rcases hmem with h1 | ⟨q, hq, hqeq⟩
    · rw [heq] at h1
      exact lt_irrefl _ h1
    · have hq1 : q.2 = i₁ := congrArg Prod.fst hqeq
      have hq2 : q.1 = i₂ := congrArg Prod.snd hqeq
      rw [hq1, hq2, heq] at hq
      exact lt_irrefl _ hq
  have hcard := Finset.card_lt_card hssub
  rw [Finset.card_union_of_disjoint (pos_swap_disj w), Finset.card_map, card_off_diag hn] at hcard
  rcases Nat.even_mul_pred_self n with ⟨m, hm⟩
  unfold posRootCount
  omega
/-- An antitone tuple of length $n \ge 1$ attains $n(n - 1) / 2$ iff strictly decreasing. -/
theorem posRootCount_eq_iff_strictAnti {n : ℕ} (hn : 1 ≤ n) {w : Fin n → ℤ} (hw : Antitone w) :
    posRootCount w = n * (n - 1) / 2 ↔ StrictAnti w := by
  refine ⟨fun heq i₁ i₂ hlt ↦ ?_, posRootCount_of_strictAnti hn⟩
  rcases lt_or_eq_of_le (hw (le_of_lt hlt)) with hstrict | hcol
  · exact hstrict
  · exact absurd heq (ne_of_lt (posRootCount_lt_of_collision hn hlt hcol.symm))
/-- Regular labeled Hodge--Tate weights in rank $n \ge 1$ give $d \cdot (n(n - 1) / 2)$. -/
theorem filQuotDim_of_isRegularHT {d n : ℕ} (hn : 1 ≤ n) {v : Fin d → Fin n → ℤ} (hv :
    IsRegularHT v) : filQuotDim v = d * (n * (n - 1) / 2) := by
  unfold filQuotDim
  simp [fun σ ↦ posRootCount_of_strictAnti hn (hv σ)]
/-- When $d = 1$ and $n \ge 1$, regular Hodge--Tate weights give dimension $n(n - 1) / 2$. -/
theorem filQuotDim_single_emb {d n : ℕ} (hd : d = 1) (hn : 1 ≤ n) {v : Fin d → Fin n → ℤ} (hv :
    IsRegularHT v) : filQuotDim v = n * (n - 1) / 2 := by
  rw [filQuotDim_of_isRegularHT hn hv, hd, one_mul]
/-- Any single-embedding weight collision drops total count below $d \cdot (n(n - 1) / 2)$. -/
theorem filQuotDim_lt_of_collision {d n : ℕ} (hn : 1 ≤ n) (v : Fin d → Fin n → ℤ) (σ₀ : Fin d)
    {i₁ i₂ : Fin n} (hlt : i₁ < i₂) (heq : v σ₀ i₁ = v σ₀ i₂) : filQuotDim v < d * (n * (n - 1)
    / 2) := by
  unfold filQuotDim
  have hlt₀ := posRootCount_lt_of_collision hn hlt heq
  have hsum : ∑ σ : Fin d, posRootCount (v σ) < ∑ _σ : Fin d, (n * (n - 1) / 2) :=
    Finset.sum_lt_sum (fun σ _ ↦ (posRootCount_le_half hn (v σ)).2) ⟨σ₀, Finset.mem_univ σ₀, hlt₀⟩
  simpa using hsum
/-- Stage-zero Hodge--Tate filtration submodule $\mathrm{Fil}^0_v \subseteq \prod_\sigma M_n(K)$. -/
def filZeroSubmodule (K : Type*) [Field K] {d n : ℕ} (v : Fin d → Fin n → ℤ) : Submodule K (Fin
    d → Matrix (Fin n) (Fin n) K) where
  carrier := {M | ∀ σ i j, v σ j < v σ i → M σ i j = 0}
  add_mem' {M₁ M₂} h₁ h₂ σ i j hij := by simp [h₁ σ i j hij, h₂ σ i j hij]
  zero_mem' _ _ _ _ := rfl
  smul_mem' c {M} hM σ i j hij := by simp [hM σ i j hij]
/-- Positive-root complement submodule supported where $v(\sigma, i) > v(\sigma, j)$. -/
def posRootSubmodule (K : Type*) [Field K] {d n : ℕ} (v : Fin d → Fin n → ℤ) : Submodule K (Fin
    d → Matrix (Fin n) (Fin n) K) where
  carrier := {M | ∀ σ i j, v σ i ≤ v σ j → M σ i j = 0}
  add_mem' {M₁ M₂} h₁ h₂ σ i j hij := by simp [h₁ σ i j hij, h₂ σ i j hij]
  zero_mem' _ _ _ _ := rfl
  smul_mem' c {M} hM σ i j hij := by simp [hM σ i j hij]
/-- Characterization of membership in the Hodge--Tate filtration submodule $\mathrm{Fil}^0_v$. -/
@[scoped simp] theorem mem_filZeroSubmodule_iff {K : Type*} [Field K] {d n : ℕ} {v : Fin d → Fin
    n → ℤ} {M : Fin d → Matrix (Fin n) (Fin n) K} : M ∈ filZeroSubmodule K v ↔ ∀ σ i j, v σ j <
    v σ i → M σ i j = 0 := Iff.rfl
/-- Characterization of membership in the positive-root complement submodule. -/
@[scoped simp] theorem mem_posRootSubmodule_iff {K : Type*} [Field K] {d n : ℕ} {v : Fin d → Fin
    n → ℤ} {M : Fin d → Matrix (Fin n) (Fin n) K} : M ∈ posRootSubmodule K v ↔ ∀ σ i j, v σ i ≤
    v σ j → M σ i j = 0 := Iff.rfl
/-- Entrywise $K$-linear projection from $\prod_\sigma M_n(K)$ onto the positive-root submodule. -/
def posRootProj (K : Type*) [Field K] {d n : ℕ} (v : Fin d → Fin n → ℤ) : (Fin d → Matrix (Fin
    n) (Fin n) K) →ₗ[K] posRootSubmodule K v where
  toFun M := ⟨fun σ i j ↦ if v σ j < v σ i then M σ i j else 0, by
    intro σ i j hle
    dsimp only
    split_ifs with h
    · exact absurd h (not_lt_of_ge hle)
    · rfl⟩
  map_add' M₁ M₂ := by
    ext σ i j
    change (if v σ j < v σ i then (M₁ + M₂) σ i j else 0) =
      (if v σ j < v σ i then M₁ σ i j else 0) + (if v σ j < v σ i then M₂ σ i j else 0)
    rw [Pi.add_apply, Matrix.add_apply]
    split_ifs with h
    · rfl
    · simp
  map_smul' c M := by
    ext σ i j
    change (if v σ j < v σ i then (c • M) σ i j else 0) =
      c * (if v σ j < v σ i then M σ i j else 0)
    rw [Pi.smul_apply, Matrix.smul_apply, smul_eq_mul]
    split_ifs with h
    · rfl
    · simp
/-- The positive-root projection is surjective with kernel equal to $\mathrm{Fil}^0_v$. -/
theorem ker_and_surj_posRootProj (K : Type*) [Field K] {d n : ℕ} (v : Fin d → Fin n → ℤ) :
    LinearMap.ker (posRootProj K v) = filZeroSubmodule K v ∧ Function.Surjective (posRootProj K
    v) := by
  refine ⟨?_, ?_⟩
  · ext M
    simp only [LinearMap.mem_ker, mem_filZeroSubmodule_iff]
    constructor
    · intro h σ i j hlt
      have hentry := congrFun (congrFun (congrFun (congrArg Subtype.val h) σ) i) j
      simpa [posRootProj, hlt] using hentry
    · intro h
      ext σ i j
      dsimp only [posRootProj, LinearMap.coe_mk, AddHom.coe_mk, Submodule.coe_zero,
        Pi.zero_apply, Matrix.zero_apply]
      split_ifs with hlt
      · exact h σ i j hlt
      · rfl
  · intro y
    refine ⟨y.1, ?_⟩
    ext σ i j
    dsimp only [posRootProj, LinearMap.coe_mk, AddHom.coe_mk]
    split_ifs with hlt
    · rfl
    · exact (y.2 σ i j (le_of_not_gt hlt)).symm
/-- Direct-sum complementarity of $\mathrm{Fil}^0_v$ and the positive-root submodule over $K$. -/
theorem filZero_posRoot_compl (K : Type*) [Field K] {d n : ℕ} (v : Fin d → Fin n → ℤ) :
    filZeroSubmodule K v ⊓ posRootSubmodule K v = ⊥ ∧ filZeroSubmodule K v ⊔ posRootSubmodule K
    v = ⊤ := by
  refine ⟨?_, ?_⟩
  · rw [eq_bot_iff]
    intro M ⟨h0, hpos⟩
    ext σ i j
    by_cases hlt : v σ j < v σ i
    · exact h0 σ i j hlt
    · exact hpos σ i j (le_of_not_gt hlt)
  · rw [eq_top_iff]
    intro M _
    let P : Fin d → Matrix (Fin n) (Fin n) K := (posRootProj K v M).1
    have hZ : M - P ∈ filZeroSubmodule K v := by
      intro σ i j hlt
      have hPe : P σ i j = if v σ j < v σ i then M σ i j else 0 := rfl
      rw [Pi.sub_apply, Matrix.sub_apply, hPe]
      split_ifs
      exact sub_self (M σ i j)
    rw [← sub_add_cancel M P]
    exact Submodule.add_mem_sup hZ (posRootProj K v M).2
/-- Canonical $K$-linear isomorphism $(\prod_\sigma M_n(K)) / \mathrm{Fil}^0_v \simeq
\mathfrak{n}^+_v$. -/
noncomputable def filQuotEquiv (K : Type*) [Field K] {d n : ℕ} (v : Fin d → Fin n → ℤ) : ((Fin d
    → Matrix (Fin n) (Fin n) K) ⧸ filZeroSubmodule K v) ≃ₗ[K] posRootSubmodule K v :=
  (Submodule.quotEquivOfEq (filZeroSubmodule K v) (LinearMap.ker (posRootProj K v))
    (ker_and_surj_posRootProj K v).1.symm).trans
    ((posRootProj K v).quotKerEquivOfSurjective (ker_and_surj_posRootProj K v).2)
/-- Evaluating the filtration quotient isomorphism on $[M]$ gives the positive-root projection. -/
@[scoped simp] theorem filQuotEquiv_mk (K : Type*) [Field K] {d n : ℕ} (v : Fin d → Fin n → ℤ)
    (M : Fin d → Matrix (Fin n) (Fin n) K) : filQuotEquiv K v (Submodule.Quotient.mk M) =
    posRootProj K v M := rfl
private def pos_coord_equiv (K : Type*) [Field K] {d n : ℕ} (v : Fin d → Fin n → ℤ) :
    posRootSubmodule K v ≃ₗ[K] ((Σ σ : Fin d, {p : Fin n × Fin n // p ∈ singlePosRoots (v σ)}) →
    K) where
  toFun M x := M.1 x.1 x.2.1.1 x.2.1.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun f := ⟨fun σ i j ↦ if h : (i, j) ∈ singlePosRoots (v σ) then f ⟨σ, ⟨(i, j), h⟩⟩ else 0, by
    intro σ i j hle
    dsimp only
    split_ifs with h
    · rw [mem_singlePosRoots_iff] at h
      exact absurd h (not_lt_of_ge hle)
    · rfl⟩
  left_inv M := by
    ext σ i j
    dsimp only
    split_ifs with h
    · rfl
    · rw [mem_singlePosRoots_iff] at h
      exact (M.2 σ i j (le_of_not_gt h)).symm
  right_inv f := by
    ext ⟨σ, ⟨⟨i, j⟩, hp⟩⟩
    dsimp only
    simp [hp]
/-- The $K$-dimension of the positive-root submodule equals the combinatorial inversion sum. -/
theorem finrank_posRootSubmodule (K : Type*) [Field K] {d n : ℕ} (v : Fin d → Fin n → ℤ) :
    Module.finrank K (posRootSubmodule K v) = filQuotDim v := by
  rw [LinearEquiv.finrank_eq (pos_coord_equiv K v), Module.finrank_pi]
  simp only [Fintype.card_sigma, Fintype.card_coe]
  rfl
/-- The $K$-dimension of $(\prod_\sigma M_n(K)) / \mathrm{Fil}^0_v$ equals the inversion sum. -/
theorem finrank_filQuot (K : Type*) [Field K] {d n : ℕ} (v : Fin d → Fin n → ℤ) : Module.finrank
    K ((Fin d → Matrix (Fin n) (Fin n) K) ⧸ filZeroSubmodule K v) = filQuotDim v := by
  rw [LinearEquiv.finrank_eq (filQuotEquiv K v), finrank_posRootSubmodule K v]
/-- Regular weights in rank $n \ge 1$ give quotient $K$-dimension $d \cdot (n(n - 1) / 2)$. -/
theorem finrank_filQuot_of_regular (K : Type*) [Field K] {d n : ℕ} (hn : 1 ≤ n) {v : Fin d → Fin
    n → ℤ} (hv : IsRegularHT v) : Module.finrank K ((Fin d → Matrix (Fin n) (Fin n) K) ⧸
    filZeroSubmodule K v) = d * (n * (n - 1) / 2) := by
  rw [finrank_filQuot K v, filQuotDim_of_isRegularHT hn hv]
/-- Any weight collision in rank $n \ge 1$ drops quotient dimension below $d \cdot (n(n - 1) /
2)$. -/
theorem finrank_filQuot_lt_collision (K : Type*) [Field K] {d n : ℕ} (hn : 1 ≤ n) (v : Fin d →
    Fin n → ℤ) (σ₀ : Fin d) {i₁ i₂ : Fin n} (hlt : i₁ < i₂) (heq : v σ₀ i₁ = v σ₀ i₂) :
    Module.finrank K ((Fin d → Matrix (Fin n) (Fin n) K) ⧸ filZeroSubmodule K v) < d * (n * (n -
    1) / 2) := by
  rw [finrank_filQuot K v]
  exact filQuotDim_lt_of_collision hn v σ₀ hlt heq

end HodgeTateFiltration

section AdjointAndTangentCancellation

/-- Concrete $K$-linear adjoint matrix commutator operator $\mathrm{ad}_A(X) = A X - X A$. -/
def adCommMap {K : Type*} [Field K] {n : ℕ} (A : Matrix (Fin n) (Fin n) K) : Matrix (Fin n) (Fin
    n) K →ₗ[K] Matrix (Fin n) (Fin n) K where
  toFun X := A * X - X * A
  map_add' X Y := by rw [mul_add, add_mul, sub_add_sub_comm]
  map_smul' c X := by rw [RingHom.id_apply, mul_smul_comm, smul_mul_assoc, smul_sub]
/-- Explicit evaluation of the adjoint commutator operator as $A X - X A$. -/
@[scoped simp] theorem adCommMap_apply {K : Type*} [Field K] {n : ℕ} (A X : Matrix (Fin n) (Fin
    n) K) : adCommMap A X = A * X - X * A := rfl
/-- Every matrix lies in the kernel of its own adjoint commutator operator. -/
@[scoped simp] theorem adCommMap_self {K : Type*} [Field K] {n : ℕ} (A : Matrix (Fin n) (Fin n)
    K) : adCommMap A A = 0 := sub_self (A * A)
/-- The identity matrix induces the zero adjoint commutator operator on $\mathfrak{gl}_n(K)$. -/
@[scoped simp] theorem adCommMap_one {K : Type*} [Field K] {n : ℕ} (X : Matrix (Fin n) (Fin n)
    K) : adCommMap (1 : Matrix (Fin n) (Fin n) K) X = 0 := by simp [adCommMap_apply]
/-- Every scalar multiple of the identity matrix has identically zero adjoint commutator. -/
theorem adCommMap_smul_one {K : Type*} [Field K] {n : ℕ} (c : K) (X : Matrix (Fin n) (Fin n) K)
    : adCommMap (c • (1 : Matrix (Fin n) (Fin n) K)) X = 0 := by
  rw [adCommMap_apply, smul_mul_assoc, one_mul, mul_smul_comm, mul_one, sub_self]
/-- Skew-symmetry $\mathrm{ad}_A(B) = -\mathrm{ad}_B(A)$ of the matrix Lie bracket. -/
theorem adCommMap_skew {K : Type*} [Field K] {n : ℕ} (A B : Matrix (Fin n) (Fin n) K) :
    adCommMap A B = -adCommMap B A := by simp [adCommMap_apply, neg_sub]
/-- Leibniz derivation law $\mathrm{ad}_A(X Y) = \mathrm{ad}_A(X) Y + X \mathrm{ad}_A(Y)$. -/
theorem adCommMap_mul_leibniz {K : Type*} [Field K] {n : ℕ} (A X Y : Matrix (Fin n) (Fin n) K) :
    adCommMap A (X * Y) = adCommMap A X * Y + X * adCommMap A Y := by
  simp only [adCommMap_apply, sub_mul, mul_sub, Matrix.mul_assoc]
  abel
/-- Cyclic Jacobi identity for the concrete adjoint matrix commutator on $\mathfrak{gl}_n(K)$. -/
theorem adCommMap_jacobi {K : Type*} [Field K] {n : ℕ} (A B C : Matrix (Fin n) (Fin n) K) :
    adCommMap A (adCommMap B C) + adCommMap B (adCommMap C A) + adCommMap C (adCommMap A B) = 0
    := by
  simp only [adCommMap_apply, mul_sub, sub_mul, Matrix.mul_assoc]
  abel
/-- Every adjoint commutator $\mathrm{ad}_A(X) = A X - X A$ has trace zero. -/
theorem trace_adCommMap {K : Type*} [Field K] {n : ℕ} (A X : Matrix (Fin n) (Fin n) K) :
    (adCommMap A X).trace = 0 := by
  rw [adCommMap_apply, Matrix.trace_sub, Matrix.trace_mul_comm A X, sub_self]
/-- The kernel of $\mathrm{ad}_A$ is precisely the matrix centralizer $\{X \mid A X = X A\}$. -/
theorem mem_ker_adCommMap_iff {K : Type*} [Field K] {n : ℕ} {A X : Matrix (Fin n) (Fin n) K} : X
    ∈ LinearMap.ker (adCommMap A) ↔ A * X = X * A := by
  rw [LinearMap.mem_ker, adCommMap_apply, sub_eq_zero]
/-- Rank-nullity identity $\dim_K \ker(\mathrm{ad}_A) + \dim_K \mathrm{im}(\mathrm{ad}_A) = n^2$. -/
theorem finrank_adCommMap_rankNullity {K : Type*} [Field K] {n : ℕ} (A : Matrix (Fin n) (Fin n)
    K) : Module.finrank K (LinearMap.ker (adCommMap A)) + Module.finrank K (LinearMap.range
    (adCommMap A)) = n ^ 2 := by
  have hrn := LinearMap.finrank_range_add_finrank_ker (adCommMap A)
  rw [Module.finrank_matrix, Fintype.card_fin, Module.finrank_self, mul_one, ← sq] at hrn
  omega
private theorem one_mat_ne_zero {K : Type*} [Field K] {n : ℕ} (hn : 1 ≤ n) : (1 : Matrix (Fin n)
    (Fin n) K) ≠ 0 := by
  intro h
  let i₀ : Fin n := ⟨0, by omega⟩
  have h10 : (1 : Matrix (Fin n) (Fin n) K) i₀ i₀ = 0 := by
    rw [h]
    rfl
  simp at h10
private theorem finrank_submod_pos_of_one {K : Type*} [Field K] {n : ℕ} (hn : 1 ≤ n) (W :
    Submodule K (Matrix (Fin n) (Fin n) K)) (hone : (1 : Matrix (Fin n) (Fin n) K) ∈ W) : 1 ≤
    Module.finrank K W := by
  have hne : (⟨1, hone⟩ : W) ≠ 0 := Subtype.coe_ne_coe.mp (one_mat_ne_zero hn)
  have hpos : 0 < Module.finrank K W := Module.finrank_pos_iff_exists_ne_zero.mpr ⟨⟨1, hone⟩, hne⟩
  omega
/-- For $n \ge 1$, the matrix centralizer dimension lies between $1$ and $n^2$. -/
theorem finrank_ker_adCommMap_bounds {K : Type*} [Field K] {n : ℕ} (hn : 1 ≤ n) (A : Matrix (Fin
    n) (Fin n) K) : 1 ≤ Module.finrank K (LinearMap.ker (adCommMap A)) ∧ Module.finrank K
    (LinearMap.ker (adCommMap A)) ≤ n ^ 2 := by
  have hone : (1 : Matrix (Fin n) (Fin n) K) ∈ LinearMap.ker (adCommMap A) := by
    rw [mem_ker_adCommMap_iff, mul_one, one_mul]
  have hrn := finrank_adCommMap_rankNullity A
  exact ⟨finrank_submod_pos_of_one hn _ hone, by omega⟩
/-- Filtered $(\varphi, N)$-module over $K$ with Frobenius, monodromy, inertia, and weights. -/
structure FilteredPhiNModule (K : Type*) (n d r : ℕ) where
  /-- Matrix of the crystalline Frobenius operator in rank $n$. -/
  frobMat : Matrix (Fin n) (Fin n) K
  /-- Matrix of the Weil--Deligne monodromy operator in rank $n$. -/
  monodMat : Matrix (Fin n) (Fin n) K
  /-- Family of $r$ matrix operators representing the inertial type. -/
  inertAct : Fin r → Matrix (Fin n) (Fin n) K
  /-- Labeled Hodge--Tate integer weights across $d$ embeddings. -/
  htWeights : Fin d → Fin n → ℤ
/-- Admissibility for scalar $q \in K$: invertible Frobenius, $\Phi N = q N \Phi$, regular
weights. -/
def IsAdmissiblePhiN {K : Type*} [Field K] {n d r : ℕ} (q : K) (M : FilteredPhiNModule K n d r)
    : Prop :=
  IsUnit M.frobMat.det ∧ M.frobMat * M.monodMat = q • (M.monodMat * M.frobMat) ∧
    IsRegularHT M.htWeights
/-- Simultaneous commutation of every inertial operator with Frobenius and monodromy. -/
def IsInertialCompat {K : Type*} [Field K] {n d r : ℕ} (M : FilteredPhiNModule K n d r) : Prop :=
  ∀ k : Fin r, M.frobMat * M.inertAct k = M.inertAct k * M.frobMat ∧
    M.monodMat * M.inertAct k = M.inertAct k * M.monodMat
/-- Joint framing coboundary map evaluating commutators with Frobenius, monodromy, and inertia. -/
def phiNCoboundary {K : Type*} [Field K] {n d r : ℕ} (M : FilteredPhiNModule K n d r) : Matrix
    (Fin n) (Fin n) K →ₗ[K] Matrix (Fin n) (Fin n) K × Matrix (Fin n) (Fin n) K × (Fin r →
    Matrix (Fin n) (Fin n) K) :=
  LinearMap.prod (adCommMap M.frobMat)
    (LinearMap.prod (adCommMap M.monodMat) (LinearMap.pi (fun k ↦ adCommMap (M.inertAct k))))
/-- Centralizer submodule $H^0 \subseteq M_n(K)$ commuting with Frobenius, monodromy, and inertia.
-/
def phiNCentralizer {K : Type*} [Field K] {n d r : ℕ} (M : FilteredPhiNModule K n d r) :
    Submodule K (Matrix (Fin n) (Fin n) K) := LinearMap.ker (phiNCoboundary M)
/-- Membership in $H^0$ holds iff the matrix commutes with Frobenius, monodromy, and inertia. -/
theorem mem_phiNCentralizer_iff {K : Type*} [Field K] {n d r : ℕ} {M : FilteredPhiNModule K n d
    r} {X : Matrix (Fin n) (Fin n) K} : X ∈ phiNCentralizer M ↔ M.frobMat * X = X * M.frobMat ∧
    M.monodMat * X = X * M.monodMat ∧ ∀ k : Fin r, M.inertAct k * X = X * M.inertAct k := by
  change (adCommMap M.frobMat X,
      (adCommMap M.monodMat X, fun k ↦ adCommMap (M.inertAct k) X)) = (0, (0, 0)) ↔ _
  simp only [Prod.mk.injEq, funext_iff, Pi.zero_apply, adCommMap_apply, sub_eq_zero]
/-- Rank-nullity identity $\dim_K H^0 + \dim_K \mathrm{im}(\delta_{\varphi, N, \tau}) = n^2$. -/
theorem finrank_phiNCentralizer_add {K : Type*} [Field K] {n d r : ℕ} (M : FilteredPhiNModule K
    n d r) : Module.finrank K (phiNCentralizer M) + Module.finrank K (LinearMap.range
    (phiNCoboundary M)) = n ^ 2 := by
  unfold phiNCentralizer
  have hrn := LinearMap.finrank_range_add_finrank_ker (phiNCoboundary M)
  rw [Module.finrank_matrix, Fintype.card_fin, Module.finrank_self, mul_one, ← sq] at hrn
  omega
/-- For $n \ge 1$, the centralizer dimension $h^0 = \dim_K H^0$ satisfies $1 \le h^0 \le n^2$. -/
theorem finrank_phiNCentralizer_bounds {K : Type*} [Field K] {n d r : ℕ} (hn : 1 ≤ n) (M :
    FilteredPhiNModule K n d r) : 1 ≤ Module.finrank K (phiNCentralizer M) ∧ Module.finrank K
    (phiNCentralizer M) ≤ n ^ 2 := by
  have hone : (1 : Matrix (Fin n) (Fin n) K) ∈ phiNCentralizer M := by
    rw [mem_phiNCentralizer_iff]
    simp
  have hrn := finrank_phiNCentralizer_add M
  exact ⟨finrank_submod_pos_of_one hn _ hone, by omega⟩
/-- Generic-fiber framed tangent dimension $n^2 + d \cdot (n(n - 1) / 2)$. -/
def framedTanDim (n d : ℕ) : ℕ := n ^ 2 + d * (n * (n - 1) / 2)
/-- Relative flat Krull dimension $1 + n^2 + d \cdot (n(n - 1) / 2)$ over the coefficient ring. -/
def relFlatDim (n d : ℕ) : ℕ := 1 + framedTanDim n d
/-- Unobstructed Bloch--Kato tangent dimension $h^0 + d \cdot (n(n - 1) / 2)$ when $H^2_f = 0$. -/
def crysEulerH1Dim (h0 n d : ℕ) : ℕ := h0 + d * (n * (n - 1) / 2)
/-- Guarded $h^0$-cancellation $(n^2 - h^0) + (h^0 + d(n(n - 1)/2)) = n^2 + d(n(n - 1)/2)$. -/
theorem framedTanDim_cancel_h0 {h0 n d : ℕ} (hn : 1 ≤ n) (hh0 : h0 ≤ n ^ 2) : 1 ≤ framedTanDim n
    d ∧ Even (n * (n - 1)) ∧ (n ^ 2 - h0) + crysEulerH1Dim h0 n d = framedTanDim n d := by
  have hsq : 1 ≤ n ^ 2 := by nlinarith
  have hpos : 1 ≤ framedTanDim n d := by
    unfold framedTanDim
    omega
  refine ⟨hpos, Nat.even_mul_pred_self n, ?_⟩
  unfold crysEulerH1Dim framedTanDim
  omega
/-- Unobstructed exact framing sequences cancel $\dim_K H^0$ to yield $n^2 + d \cdot (n(n - 1) /
2)$. -/
theorem exact_framing_finrank_eq {K Tsq H1f : Type*} [Field K] [AddCommGroup Tsq] [Module K Tsq]
    [Module.Finite K Tsq] [AddCommGroup H1f] [Module K H1f] {n d : ℕ} (hn
    : 1 ≤ n) {v : Fin d → Fin n → ℤ} (hv : IsRegularHT v) (H0 : Submodule K (Matrix (Fin n) (Fin
    n) K)) (δ : Matrix (Fin n) (Fin n) K →ₗ[K] Tsq) (p : Tsq →ₗ[K] H1f) (hker : LinearMap.ker δ
    = H0) (hexact : LinearMap.range δ = LinearMap.ker p) (hsurj : Function.Surjective p) (heuler
    : Module.finrank K H1f = Module.finrank K H0 + Module.finrank K ((Fin d → Matrix (Fin n)
    (Fin n) K) ⧸ filZeroSubmodule K v)) : Module.finrank K Tsq = framedTanDim n d ∧
    Module.finrank K Tsq = n ^ 2 + d * (n * (n - 1) / 2) := by
  have hp := LinearMap.finrank_range_add_finrank_ker p
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, ← hexact] at hp
  have hδ := LinearMap.finrank_range_add_finrank_ker δ
  rw [hker, Module.finrank_matrix, Fintype.card_fin, Module.finrank_self, mul_one, ← sq] at hδ
  have hfil := finrank_filQuot_of_regular K hn hv
  unfold framedTanDim
  exact ⟨by omega, by omega⟩
/-- Obstructed exact framing sequences have dimension $n^2 + d \cdot (n(n - 1) / 2) + \dim_K
H^2_f$. -/
theorem exact_framing_obstructed_eq {K Tsq H1f H2f : Type*} [Field K] [AddCommGroup Tsq] [Module
    K Tsq] [Module.Finite K Tsq] [AddCommGroup H1f] [Module K H1f]
    [AddCommGroup H2f] [Module K H2f] {n d : ℕ} (hn : 1 ≤ n) {v : Fin d →
    Fin n → ℤ} (hv : IsRegularHT v) (H0 : Submodule K (Matrix (Fin n) (Fin n) K)) (δ : Matrix
    (Fin n) (Fin n) K →ₗ[K] Tsq) (p : Tsq →ₗ[K] H1f) (hker : LinearMap.ker δ = H0) (hexact :
    LinearMap.range δ = LinearMap.ker p) (hsurj : Function.Surjective p) (heuler :
    Module.finrank K H1f = Module.finrank K H0 + Module.finrank K ((Fin d → Matrix (Fin n) (Fin
    n) K) ⧸ filZeroSubmodule K v) + Module.finrank K H2f) : Module.finrank K Tsq = framedTanDim
    n d + Module.finrank K H2f := by
  have hp := LinearMap.finrank_range_add_finrank_ker p
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, ← hexact] at hp
  have hδ := LinearMap.finrank_range_add_finrank_ker δ
  rw [hker, Module.finrank_matrix, Fintype.card_fin, Module.finrank_self, mul_one, ← sq] at hδ
  have hfil := finrank_filQuot_of_regular K hn hv
  unfold framedTanDim
  omega
/-- Canonical concrete framing map from $M_n(K)$ into the framed crystalline tangent space. -/
def phiNFramingMap {K : Type*} [Field K] {n d r : ℕ} (M : FilteredPhiNModule K n d r) : Matrix
    (Fin n) (Fin n) K →ₗ[K] LinearMap.range (phiNCoboundary M) × (phiNCentralizer M × ((Fin d →
    Matrix (Fin n) (Fin n) K) ⧸ filZeroSubmodule K M.htWeights)) :=
  LinearMap.prod (phiNCoboundary M).rangeRestrict 0
/-- Canonical concrete unframing projection onto $H^0(M) \times (\prod_\sigma M_n(K) /
\mathrm{Fil}^0_v)$. -/
def phiNUnframingMap {K : Type*} [Field K] {n d r : ℕ} (M : FilteredPhiNModule K n d r) :
    LinearMap.range (phiNCoboundary M) × (phiNCentralizer M × ((Fin d → Matrix (Fin n) (Fin n)
    K) ⧸ filZeroSubmodule K M.htWeights)) →ₗ[K] phiNCentralizer M × ((Fin d → Matrix (Fin n)
    (Fin n) K) ⧸ filZeroSubmodule K M.htWeights) :=
  LinearMap.snd K (LinearMap.range (phiNCoboundary M)) _
/-- Exactness of $0 \to H^0(M) \to M_n(K) \to T^{\square}(M) \to H^1_f(M) \to 0$. -/
theorem phiNFraming_exact {K : Type*} [Field K] {n d r : ℕ} (M : FilteredPhiNModule K n d r) :
    LinearMap.ker (phiNFramingMap M) = phiNCentralizer M ∧ LinearMap.range (phiNFramingMap M) =
    LinearMap.ker (phiNUnframingMap M) ∧ Function.Surjective (phiNUnframingMap M) := by
  refine ⟨?_, ?_, fun z ↦ ⟨(0, z), rfl⟩⟩
  · ext X
    change ((phiNCoboundary M).rangeRestrict X, (0 : phiNCentralizer M × _)) = (0, 0) ↔
      phiNCoboundary M X = 0
    simp [Subtype.ext_iff]
  · ext x
    simp only [phiNFramingMap, phiNUnframingMap, LinearMap.mem_range, LinearMap.prod_apply,
      LinearMap.mem_ker, LinearMap.snd_apply]
    refine ⟨fun ⟨X, hX⟩ ↦ hX ▸ rfl, fun hx ↦ ?_⟩
    rcases x with ⟨⟨y, X, rfl⟩, z⟩
    simp only at hx
    exact hx ▸ ⟨X, rfl⟩
/-- Every admissible module of rank $n \ge 1$ has framed dimension $n^2 + d \cdot (n(n - 1) / 2)$.
-/
theorem finrank_phiNFramedTan {K : Type*} [Field K] {n d r : ℕ} (hn : 1 ≤ n) {q : K} {M :
    FilteredPhiNModule K n d r} (hM : IsAdmissiblePhiN q M) : IsUnit M.frobMat.det ∧
    Module.finrank K (LinearMap.range (phiNCoboundary M) × (phiNCentralizer M × ((Fin d → Matrix
    (Fin n) (Fin n) K) ⧸ filZeroSubmodule K M.htWeights))) = framedTanDim n d := by
  have hex := phiNFraming_exact M
  exact ⟨hM.1, (exact_framing_finrank_eq hn hM.2.2 (phiNCentralizer M) (phiNFramingMap M)
    (phiNUnframingMap M) hex.1 hex.2.1 hex.2.2 Module.finrank_prod).1⟩
/-- Admissible modules of equal rank $n \ge 1$ and degree $d$ have equal framed tangent dimension.
-/
theorem finrank_phiNFramedTan_indep {K : Type*} [Field K] {n d r₁ r₂ : ℕ} (hn : 1 ≤ n) {q₁ q₂ :
    K} {M₁ : FilteredPhiNModule K n d r₁} {M₂ : FilteredPhiNModule K n d r₂} (hM₁ :
    IsAdmissiblePhiN q₁ M₁) (hM₂ : IsAdmissiblePhiN q₂ M₂) : Module.finrank K (LinearMap.range
    (phiNCoboundary M₁) × (phiNCentralizer M₁ × ((Fin d → Matrix (Fin n) (Fin n) K) ⧸
    filZeroSubmodule K M₁.htWeights))) = Module.finrank K (LinearMap.range (phiNCoboundary M₂) ×
    (phiNCentralizer M₂ × ((Fin d → Matrix (Fin n) (Fin n) K) ⧸ filZeroSubmodule K
    M₂.htWeights))) := by rw [(finrank_phiNFramedTan hn hM₁).2, (finrank_phiNFramedTan hn hM₂).2]

end AdjointAndTangentCancellation

section SaturatedAndReducedQuotient

/-- Absence of non-zero $\ell$-torsion in an additive commutative monoid. -/
def IsPrimeTorsionFree (l : ℕ) (A : Type*) [AddCommMonoid A] : Prop := ∀ x : A, l • x = 0 → x = 0
/-- Concrete $\ell$-saturation ideal $(J : \ell^\infty) = \{r \in R \mid \exists k,\, \ell^k r \in
J\}$. -/
def primeSatIdeal {R : Type*} [CommRing R] (l : ℕ) (J : Ideal R) : Ideal R where
  carrier := {r : R | ∃ k : ℕ, (l : R) ^ k * r ∈ J}
  zero_mem' := ⟨0, by simp⟩
  add_mem' {x y} := fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ by
    refine ⟨a + b, ?_⟩
    have hcalc : (l : R) ^ (a + b) * (x + y) =
        (l : R) ^ b * ((l : R) ^ a * x) + (l : R) ^ a * ((l : R) ^ b * y) := by ring
    exact hcalc ▸ J.add_mem (J.mul_mem_left _ ha) (J.mul_mem_left _ hb)
  smul_mem' c {x} := fun ⟨k, hk⟩ ↦ by
    refine ⟨k, ?_⟩
    have hcalc : (l : R) ^ k * (c • x) = c * ((l : R) ^ k * x) := by
      simp only [smul_eq_mul]
      ring
    exact hcalc ▸ J.mul_mem_left c hk
/-- Radical $\ell$-saturation ideal $\sqrt{(J : \ell^\infty)}$ cutting out the reduced $\ell$-flat
locus. -/
def primeSatRadIdeal {R : Type*} [CommRing R] (l : ℕ) (J : Ideal R) : Ideal R :=
  (primeSatIdeal l J).radical
/-- An element lies in $(J : \ell^\infty)$ iff some power $\ell^k$ multiplies it into $J$. -/
@[scoped simp] theorem mem_primeSatIdeal_iff {R : Type*} [CommRing R] {l : ℕ} {J : Ideal R} {r :
    R} : r ∈ primeSatIdeal l J ↔ ∃ k : ℕ, (l : R) ^ k * r ∈ J := Iff.rfl
/-- Inclusion chain $J \subseteq (J : \ell^\infty) \subseteq \sqrt{(J : \ell^\infty)}$. -/
theorem le_primeSatIdeal {R : Type*} [CommRing R] (l : ℕ) (J : Ideal R) : J ≤ primeSatIdeal l J
    ∧ primeSatIdeal l J ≤ primeSatRadIdeal l J :=
  ⟨fun _ hr ↦ ⟨0, by simpa using hr⟩, Ideal.le_radical⟩
/-- Idempotence $((J : \ell^\infty) : \ell^\infty) = (J : \ell^\infty)$ of $\ell$-saturation. -/
theorem primeSatIdeal_idem {R : Type*} [CommRing R] (l : ℕ) (J : Ideal R) : primeSatIdeal l
    (primeSatIdeal l J) = primeSatIdeal l J := by
  apply le_antisymm _ (le_primeSatIdeal l (primeSatIdeal l J)).1
  intro r ⟨a, b, hab⟩
  have hcalc : (l : R) ^ (a + b) * r = (l : R) ^ b * ((l : R) ^ a * r) := by ring
  exact ⟨a + b, hcalc ▸ hab⟩
/-- For an odd prime $\ell \ge 3$, the quotient $R / (J : \ell^\infty)$ is $\ell$-torsion-free. -/
theorem quotient_primeSatIdeal_tf {R : Type*} [CommRing R] (l : ℕ) [Fact l.Prime] (hl : 3 ≤ l)
    (J : Ideal R) : Odd l ∧ IsPrimeTorsionFree l (R ⧸ primeSatIdeal l J) := by
  refine ⟨(Fact.out : l.Prime).odd_of_ne_two (by omega), fun x hx ↦ ?_⟩
  rcases Ideal.Quotient.mk_surjective x with ⟨r, rfl⟩
  have hmem : (l : R) * r ∈ primeSatIdeal l J := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_mul, map_natCast]
    simpa [nsmul_eq_mul] using hx
  rcases hmem with ⟨k, hk⟩
  have hcalc : (l : R) ^ (k + 1) * r = (l : R) ^ k * ((l : R) * r) := by ring
  exact (Ideal.Quotient.eq_zero_iff_mem).mpr ⟨k + 1, hcalc ▸ hk⟩
/-- For $\ell \ge 3$, $(J : \ell^\infty) = J$ iff the quotient $R / J$ is $\ell$-torsion-free. -/
theorem primeSatIdeal_eq_iff_tf {R : Type*} [CommRing R] (l : ℕ) [Fact l.Prime] (hl : 3 ≤ l) (J
    : Ideal R) : primeSatIdeal l J = J ↔ IsPrimeTorsionFree l (R ⧸ J) := by
  refine ⟨fun heq ↦ heq ▸ (quotient_primeSatIdeal_tf l hl J).2, fun htf ↦ ?_⟩
  apply le_antisymm _ (le_primeSatIdeal l J).1
  intro r ⟨k, hk⟩
  induction k with
  | zero => simpa using hk
  | succ m ih =>
    apply ih
    have hcalc : (l : R) * ((l : R) ^ m * r) = (l : R) ^ (m + 1) * r := by ring
    have hzero : l • Ideal.Quotient.mk J ((l : R) ^ m * r) = 0 := by
      rw [nsmul_eq_mul, ← map_natCast (Ideal.Quotient.mk J), ← map_mul,
        Ideal.Quotient.eq_zero_iff_mem, hcalc]
      exact hk
    exact (Ideal.Quotient.eq_zero_iff_mem).mp (htf _ hzero)
private theorem isReduced_quot_of_rad {R : Type*} [CommRing R] {I : Ideal R} (hI : I.IsRadical)
    : IsReduced (R ⧸ I) := by
  have hker : RingHom.ker (Ideal.Quotient.mk I) = I := Ideal.mk_ker
  exact (RingHom.ker_isRadical_iff_reduced_of_surjective
    (f := Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective).mp (hker.symm ▸ hI)
private theorem isRadical_of_isReduced_quot {R : Type*} [CommRing R] {I : Ideal R} (hred :
    IsReduced (R ⧸ I)) : I.IsRadical := by
  have hker : RingHom.ker (Ideal.Quotient.mk I) = I := Ideal.mk_ker
  exact hker ▸ (RingHom.ker_isRadical_iff_reduced_of_surjective
    (f := Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective).mpr hred
/-- For $\ell \ge 3$, $\sqrt{(J : \ell^\infty)}$ is radical with reduced $\ell$-torsion-free
quotient. -/
theorem primeSatRadIdeal_props {R : Type*} [CommRing R] (l : ℕ) [Fact l.Prime] (hl : 3 ≤ l) (J :
    Ideal R) : (primeSatRadIdeal l J).IsRadical ∧ IsReduced (R ⧸ primeSatRadIdeal l J) ∧
    IsPrimeTorsionFree l (R ⧸ primeSatRadIdeal l J) := by
  have hrad : (primeSatRadIdeal l J).IsRadical := Ideal.radical_isRadical (primeSatIdeal l J)
  refine ⟨hrad, isReduced_quot_of_rad hrad, ?_⟩
  rw [← primeSatIdeal_eq_iff_tf l hl]
  apply le_antisymm _ (le_primeSatIdeal l _).1
  intro r ⟨k, m, j, hmj⟩
  have hcalc : (l : R) ^ (j + k * m) * r ^ m = (l : R) ^ j * (((l : R) ^ k * r) ^ m) := by ring
  exact ⟨m, j + k * m, hcalc ▸ hmj⟩
/-- Maps into reduced $\ell$-torsion-free rings vanishing on $J$ vanish on $\sqrt{(J :
\ell^\infty)}$. -/
theorem ker_le_primeSatRadIdeal {R B : Type*} [CommRing R] [CommRing B] [IsReduced B] (l : ℕ)
    [Fact l.Prime] (hl : 3 ≤ l) {J : Ideal R} (htf : IsPrimeTorsionFree l B) (φ : R →+* B) (hJ :
    J ≤ RingHom.ker φ) : Odd l ∧ primeSatRadIdeal l J ≤ RingHom.ker φ := by
  refine ⟨(Fact.out : l.Prime).odd_of_ne_two (by omega), fun r ⟨m, k, hk⟩ ↦ ?_⟩
  have hzero : (l : B) ^ k * φ r ^ m = 0 := by
    simpa [map_mul, map_pow, map_natCast] using hJ hk
  have hkill : ∀ s : ℕ, (l : B) ^ s * φ r ^ m = 0 → φ r ^ m = 0 := by
    intro s
    induction s with
    | zero =>
      intro hs
      simpa using hs
    | succ t ih =>
      intro hs
      apply ih
      have hmul : l • ((l : B) ^ t * φ r ^ m) = 0 := by
        simpa [nsmul_eq_mul, pow_succ', mul_assoc] using hs
      exact htf _ hmul
  exact IsNilpotent.eq_zero ⟨m, hkill k hzero⟩
/-- Kisin's specialization vanishing ideal $I_{v, \tau} = \bigcap_x \ker(\phi_x) \subseteq R$. -/
def crysQuotIdeal {R : Type*} [CommRing R] {ι : Type*} {B : ι → Type*} [∀ x, CommRing (B x)] (φ
    : (x : ι) → (R →+* B x)) : Ideal R := ⨅ x : ι, RingHom.ker (φ x)
/-- Membership in Kisin's vanishing ideal holds if and only if the element vanishes under every
admissible specialization $\phi_x$. -/
@[scoped simp] theorem mem_crysQuotIdeal_iff {R : Type*} [CommRing R] {ι : Type*} {B : ι →
    Type*} [∀ x, CommRing (B x)] {φ : (x : ι) → (R →+* B x)} {r : R} : r ∈ crysQuotIdeal φ ↔ ∀ x
    : ι, φ x r = 0 := by simp [crysQuotIdeal]
/-- Descended specialization homomorphism $R / I_{v, \tau} \to B_x$ at a locus point $x$. -/
def crysSpecLift {R : Type*} [CommRing R] {ι : Type*} {B : ι → Type*} [∀ x, CommRing (B x)] (φ :
    (x : ι) → (R →+* B x)) (x : ι) : (R ⧸ crysQuotIdeal φ) →+* B x :=
  Ideal.Quotient.lift (crysQuotIdeal φ) (φ x) (fun _ hr ↦ (mem_crysQuotIdeal_iff.mp hr) x)
/-- Evaluation of the descended specialization map on a quotient residue class recovers $\phi_x$.
-/
@[scoped simp] theorem crysSpecLift_mk {R : Type*} [CommRing R] {ι : Type*} {B : ι → Type*} [∀
    x, CommRing (B x)] (φ : (x : ι) → (R →+* B x)) (x : ι) (r : R) : crysSpecLift φ x
    (Ideal.Quotient.mk (crysQuotIdeal φ) r) = φ x r := rfl
/-- Product evaluation homomorphism $R / I_{v, \tau} \to \prod_x B_x$ across the locus. -/
def crysProdMap {R : Type*} [CommRing R] {ι : Type*} {B : ι → Type*} [∀ x, CommRing (B x)] (φ :
    (x : ι) → (R →+* B x)) : (R ⧸ crysQuotIdeal φ) →+* (∀ x : ι, B x) := RingHom.pi (fun x ↦
    crysSpecLift φ x)
/-- The canonical product evaluation map $R / I_{v, \tau} \to \prod_{x} B_x$ is injective. -/
theorem crysProdMap_injective {R : Type*} [CommRing R] {ι : Type*} {B : ι → Type*} [∀ x,
    CommRing (B x)] (φ : (x : ι) → (R →+* B x)) : Function.Injective (crysProdMap φ) := by
  rw [RingHom.injective_iff_ker_eq_bot, eq_bot_iff]
  intro q hq
  rcases Ideal.Quotient.mk_surjective q with ⟨r, rfl⟩
  rw [Submodule.mem_bot, Ideal.Quotient.eq_zero_iff_mem, mem_crysQuotIdeal_iff]
  exact fun x ↦ congrFun hq x
/-- Reduced target algebras imply $I_{v, \tau}$ is radical and $R / I_{v, \tau}$ is reduced. -/
theorem isReduced_crysQuot {R : Type*} [CommRing R] {ι : Type*} {B : ι → Type*} [∀ x, CommRing
    (B x)] [∀ x, IsReduced (B x)] (φ : (x : ι) → (R →+* B x)) : (crysQuotIdeal φ).IsRadical ∧
    IsReduced (R ⧸ crysQuotIdeal φ) := by
  have hrad : (crysQuotIdeal φ).IsRadical := by
    intro r ⟨m, hm⟩
    rw [mem_crysQuotIdeal_iff] at hm ⊢
    exact fun x ↦ IsNilpotent.eq_zero ⟨m, (map_pow (φ x) r m).symm.trans (hm x)⟩
  exact ⟨hrad, isReduced_quot_of_rad hrad⟩
/-- For $\ell \ge 3$, $\ell$-torsion-free targets make $R / I_{v, \tau}$ $\ell$-torsion-free. -/
theorem crysQuot_primeTorsionFree {R : Type*} [CommRing R] {ι : Type*} {B : ι → Type*} [∀ x,
    CommRing (B x)] (l : ℕ) [Fact l.Prime] (hl : 3 ≤ l) (φ : (x : ι) → (R →+* B x)) (htf : ∀ x :
    ι, IsPrimeTorsionFree l (B x)) : IsPrimeTorsionFree l (R ⧸ crysQuotIdeal φ) ∧ primeSatIdeal
    l (crysQuotIdeal φ) = crysQuotIdeal φ := by
  have hqtf : IsPrimeTorsionFree l (R ⧸ crysQuotIdeal φ) := by
    intro q hq
    rcases Ideal.Quotient.mk_surjective q with ⟨r, rfl⟩
    rw [Ideal.Quotient.eq_zero_iff_mem, mem_crysQuotIdeal_iff]
    intro x
    have hmul : (l : R) * r ∈ crysQuotIdeal φ := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_mul, map_natCast]
      simpa [nsmul_eq_mul] using hq
    have hx0 : l • φ x r = 0 := by
      simpa [nsmul_eq_mul, map_mul] using (mem_crysQuotIdeal_iff.mp hmul) x
    exact htf x (φ x r) hx0
  exact ⟨hqtf, (primeSatIdeal_eq_iff_tf l hl (crysQuotIdeal φ)).mpr hqtf⟩
/-- Unique factorization of $\phi_x$ and universal quotient property of $R / I_{v, \tau}$. -/
theorem crysQuot_universal_factor {R D : Type*} [CommRing R] [CommRing D] {ι : Type*} {B : ι →
    Type*} [∀ x, CommRing (B x)] (φ : (x : ι) → (R →+* B x)) (θ : R →+* D) : (∀ x : ι, ∃! ψ : (R
    ⧸ crysQuotIdeal φ) →+* B x, ψ.comp (Ideal.Quotient.mk (crysQuotIdeal φ)) = φ x) ∧ ((∃ barθ :
    (R ⧸ crysQuotIdeal φ) →+* D, barθ.comp (Ideal.Quotient.mk (crysQuotIdeal φ)) = θ) ↔
    crysQuotIdeal φ ≤ RingHom.ker θ) := by
  refine ⟨fun x ↦ ⟨crysSpecLift φ x, rfl, fun ψ hψ ↦ ?_⟩,
    ⟨?_, fun hle ↦ ⟨Ideal.Quotient.lift (crysQuotIdeal φ) θ hle, rfl⟩⟩⟩
  · ext r
    exact RingHom.congr_fun hψ r
  · rintro ⟨barθ, rfl⟩ r hr
    rw [RingHom.mem_ker, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem.mpr hr, map_zero]
/-- Uniqueness of the reduced $\ell$-torsion-free quotient ideal cutting out the locus. -/
theorem crysQuotIdeal_unique {R : Type*} [CommRing R] {ι : Type*} {B : ι → Type*} [∀ x, CommRing
    (B x)] (l : ℕ) [Fact l.Prime] (hl : 3 ≤ l) (φ : (x : ι) → (R →+* B x)) (I : Ideal R) (hred :
    IsReduced (R ⧸ I)) (htf : IsPrimeTorsionFree l (R ⧸ I)) (hfactors : ∀ x : ι, I ≤ RingHom.ker
    (φ x)) (hdense : crysQuotIdeal φ ≤ primeSatRadIdeal l I) : I = crysQuotIdeal φ := by
  apply le_antisymm (le_iInf hfactors)
  have hsat : primeSatIdeal l I = I := (primeSatIdeal_eq_iff_tf l hl I).mpr htf
  have hrad : primeSatRadIdeal l I = I := by
    unfold primeSatRadIdeal
    rw [hsat]
    exact (isRadical_of_isReduced_quot hred).radical
  exact hrad ▸ hdense

end SaturatedAndReducedQuotient

section FormalSmoothnessPowerSeries

/-- Level-$N$ truncated $K$-linear power-series evaluation $K[[X_0, \dots, X_{m-1}]] \to A$. -/
noncomputable def psTruncMap {K A : Type*} [Field K] [CommRing A] [Algebra K A] {m : ℕ} (N : ℕ)
    (b : Fin m → A) : MvPowerSeries (Fin m) K →ₗ[K] A :=
  (MvPolynomial.aeval b).toLinearMap.comp (MvPowerSeries.truncTotal (R := K) N)
/-- Truncated power-series evaluation at level $N \ge 1$ sends $1$ to $1$. -/
theorem psTruncMap_one {K A : Type*} [Field K] [CommRing A] [Algebra K A] {m N : ℕ} (hN : 1 ≤ N)
    (b : Fin m → A) : psTruncMap N b (1 : MvPowerSeries (Fin m) K) = 1 := by
  have hne : N ≠ 0 := by omega
  change MvPolynomial.aeval b (MvPowerSeries.truncTotal (R := K) N 1) = 1
  rw [MvPowerSeries.truncTotal_one hne, map_one]
/-- Truncated evaluation at level $N \ge 1$ recovers the $K$-algebra map on constants. -/
theorem psTruncMap_C {K A : Type*} [Field K] [CommRing A] [Algebra K A] {m N : ℕ} (hN : 1 ≤ N)
    (b : Fin m → A) (c : K) : psTruncMap N b (MvPowerSeries.C c) = algebraMap K A c := by
  have hc : (MvPowerSeries.C c : MvPowerSeries (Fin m) K) = c • (1 : MvPowerSeries (Fin m) K) := by
    ext d
    simp [MvPowerSeries.coeff_C, MvPowerSeries.coeff_one]
  rw [hc, map_smul, psTruncMap_one hN b, Algebra.smul_def, mul_one]
/-- Truncated evaluation at level $N \ge 2$ maps the $i$-th variable $X_i$ to $b_i$. -/
theorem psTruncMap_X {K A : Type*} [Field K] [CommRing A] [Algebra K A] {m N : ℕ} (hN : 2 ≤ N)
    (b : Fin m → A) (i : Fin m) : psTruncMap N b (MvPowerSeries.X i : MvPowerSeries (Fin m) K) =
    b i := by
  let fX : MvPowerSeries (Fin m) K := MvPowerSeries.X i
  let pX : MvPolynomial (Fin m) K := MvPolynomial.X i
  have htrunc : MvPowerSeries.truncTotal (R := K) N fX = pX := by
    ext d
    have h1 : (MvPowerSeries.truncTotal (R := K) N fX).coeff d =
        if d.degree < N then MvPowerSeries.coeff d fX else 0 :=
      MvPowerSeries.coeff_truncTotal_eq_ite fX
    have h2 : MvPowerSeries.coeff d fX = if d = Finsupp.single i 1 then (1 : K) else 0 :=
      MvPowerSeries.coeff_X d i
    have h3 : pX.coeff d = if Finsupp.single i 1 = d then (1 : K) else 0 :=
      MvPolynomial.coeff_X i d
    rw [h1, h2, h3]
    by_cases hd : d = Finsupp.single i 1
    · subst hd
      simp
      omega
    · simp [hd, Ne.symm hd]
  change MvPolynomial.aeval b (MvPowerSeries.truncTotal (R := K) N fX) = b i
  rw [htrunc, MvPolynomial.aeval_X]
private theorem aeval_monomial_mem_pow {K A : Type*} [Field K] [CommRing A] [Algebra K A] {m :
    ℕ} {M : Ideal A} {b : Fin m → A} (hb : ∀ i, b i ∈ M) (d : Fin m →₀ ℕ) (c : K) :
    MvPolynomial.aeval b (MvPolynomial.monomial d c) ∈ M ^ d.degree := by
  rw [MvPolynomial.aeval_monomial]
  suffices hprod : (d.prod fun i e ↦ b i ^ e) ∈ M ^ d.degree from
    Ideal.mul_mem_left (M ^ d.degree) (algebraMap K A c) hprod
  induction d using Finsupp.induction with
  | zero => simp
  | single_add i e y hi he ih =>
    have h1 : (Finsupp.single i e + y).prod (fun j k ↦ b j ^ k) =
        b i ^ e * y.prod (fun j k ↦ b j ^ k) := by
      rw [Finsupp.prod_add_index' (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _)]
      exact congrArg (· * _) (Finsupp.prod_single_index (pow_zero (b i)))
    rw [h1, map_add, Finsupp.degree_single, pow_add]
    exact Ideal.mul_mem_mul (Ideal.pow_mem_pow (hb i) e) ih
private theorem ideal_pow_eq_bot_of_le {A : Type*} [CommRing A] {M : Ideal A} {N D : ℕ} (hM : M
    ^ N = ⊥) (hle : N ≤ D) : M ^ D = ⊥ := by
  have hsplit : D = N + (D - N) := by omega
  rw [eq_bot_iff, hsplit, pow_add, hM]
  exact (Ideal.mul_le_left : (⊥ : Ideal A) * M ^ (D - N) ≤ ⊥)
private theorem aeval_eq_zero_of_low_deg {K A : Type*} [Field K] [CommRing A] [Algebra K A] {m N
    : ℕ} {M : Ideal A} (hM : M ^ N = ⊥) {b : Fin m → A} (hb : ∀ i, b i ∈ M) (P : MvPolynomial
    (Fin m) K) (hlow : ∀ d : Fin m →₀ ℕ, d.degree < N → P.coeff d = 0) : MvPolynomial.aeval b P
    = 0 := by
  rw [P.as_sum, map_sum]
  apply Finset.sum_eq_zero
  intro d _
  by_cases hd : d.degree < N
  · rw [hlow d hd, MvPolynomial.monomial_zero, map_zero]
  · have hmem := aeval_monomial_mem_pow hb d (P.coeff d)
    rw [ideal_pow_eq_bot_of_le hM (le_of_not_gt hd), Submodule.mem_bot] at hmem
    exact hmem
/-- Truncated evaluation preserves multiplication on $b_i \in M$ whenever $M^N = 0$. -/
theorem psTruncMap_mul_of_nilp {K A : Type*} [Field K] [CommRing A] [Algebra K A] {m N : ℕ} {M :
    Ideal A} (hM : M ^ N = ⊥) {b : Fin m → A} (hb : ∀ i, b i ∈ M) (f g : MvPowerSeries (Fin m)
    K) : psTruncMap N b (f * g) = psTruncMap N b f * psTruncMap N b g := by
  let tf := MvPowerSeries.truncTotal (R := K) N f
  let tg := MvPowerSeries.truncTotal (R := K) N g
  let tfg := MvPowerSeries.truncTotal (R := K) N (f * g)
  have hzero : MvPolynomial.aeval b (tfg - tf * tg) = 0 := by
    apply aeval_eq_zero_of_low_deg hM hb (tfg - tf * tg)
    intro d hd
    dsimp only [tfg, tf, tg]
    rw [MvPolynomial.coeff_sub, MvPowerSeries.coeff_truncTotal (f * g) hd,
      MvPowerSeries.coeff_truncTotal_mul_truncTotal_eq_coeff_mul f g hd, sub_self]
  exact sub_eq_zero.mp (by simpa [tfg, tf, tg, psTruncMap, map_sub, map_mul] using hzero)
/-- Nilpotent power-series evaluation $K$-algebra homomorphism $K[[X_0, \dots, X_{m-1}]] \to A$. -/
noncomputable def psNilpAlgHom {K A : Type*} [Field K] [CommRing A] [Algebra K A] {m N : ℕ} (hN
    : 1 ≤ N) {M : Ideal A} (hM : M ^ N = ⊥) (b : Fin m → A) (hb : ∀ i, b i ∈ M) : MvPowerSeries
    (Fin m) K →ₐ[K] A where
  toFun := psTruncMap N b
  map_one' := psTruncMap_one hN b
  map_mul' := psTruncMap_mul_of_nilp hM hb
  map_zero' := map_zero (psTruncMap N b)
  map_add' := map_add (psTruncMap N b)
  commutes' := psTruncMap_C hN b
/-- Raising the truncation cutoff $N' \ge N$ leaves nilpotent power-series evaluation unchanged. -/
theorem psNilpAlgHom_indep_level {K A : Type*} [Field K] [CommRing A] [Algebra K A] {m N N' : ℕ}
    (hN : 1 ≤ N) (hle : N ≤ N') {M : Ideal A} (hM : M ^ N = ⊥) (hM' : M ^ N' = ⊥) (b : Fin m →
    A) (hb : ∀ i, b i ∈ M) : psNilpAlgHom (K := K) (le_trans hN hle) hM' b hb = psNilpAlgHom (K
    := K) hN hM b hb := by
  ext f
  let tN' := MvPowerSeries.truncTotal (R := K) N' f
  let tN := MvPowerSeries.truncTotal (R := K) N f
  change MvPolynomial.aeval b tN' = MvPolynomial.aeval b tN
  apply sub_eq_zero.mp
  rw [← map_sub]
  apply aeval_eq_zero_of_low_deg hM hb (tN' - tN)
  intro d hd
  dsimp only [tN', tN]
  rw [MvPolynomial.coeff_sub, MvPowerSeries.coeff_truncTotal f (lt_of_lt_of_le hd hle),
    MvPowerSeries.coeff_truncTotal f hd, sub_self]
/-- Along $\pi : B \to C$ with $(\ker \pi)^2 = 0$, $M_C^N = 0$ implies $(\pi^{-1}(M_C))^{2 N} =
0$. -/
theorem comap_pow_two_mul_eq_bot {B C : Type*} [CommRing B] [CommRing C] (π : B →+* C) (hsq :
    (RingHom.ker π) ^ 2 = ⊥) {N : ℕ} {MC : Ideal C} (hMC : MC ^ N = ⊥) : (Ideal.comap π MC) ^ (2
    * N) = ⊥ := by
  have hle_ker : (Ideal.comap π MC) ^ N ≤ RingHom.ker π := by
    have hmap : Ideal.map π ((Ideal.comap π MC) ^ N) ≤ MC ^ N := by
      rw [Ideal.map_pow]
      exact pow_le_pow_left' Ideal.map_comap_le N
    rw [hMC, le_bot_iff, Ideal.map_eq_bot_iff_le_ker] at hmap
    exact hmap
  rw [eq_bot_iff, mul_comm, pow_mul]
  exact le_trans (pow_le_pow_left' hle_ker 2) (le_of_eq hsq)
/-- Formal smoothness of $K[[X_0, \dots, X_{m-1}]]$ across surjective square-zero thickenings. -/
theorem psSqZero_formal_smooth {K B C : Type*} [Field K] [CommRing B] [Algebra K B] [CommRing C]
    [Algebra K C] {m N : ℕ} (hN : 1 ≤ N) (π : B →ₐ[K] C) (hsurj : Function.Surjective π) (hsq :
    (RingHom.ker π.toRingHom) ^ 2 = ⊥) {MC : Ideal C} (hMC : MC ^ N = ⊥) (cbar : Fin m → C)
    (hcbar : ∀ i, cbar i ∈ MC) : ∃ ψ : MvPowerSeries (Fin m) K →ₐ[K] B, π.comp ψ = psNilpAlgHom
    hN hMC cbar hcbar := by
  choose b hb_lift using fun i ↦ hsurj (cbar i)
  have hb_mem : ∀ i, b i ∈ Ideal.comap π.toRingHom MC := by
    intro i
    change π (b i) ∈ MC
    rw [hb_lift i]
    exact hcbar i
  have h2N : 1 ≤ 2 * N := by omega
  have hMB := comap_pow_two_mul_eq_bot π.toRingHom hsq hMC
  refine ⟨psNilpAlgHom h2N hMB b hb_mem, ?_⟩
  ext f
  have hmap : π (psNilpAlgHom h2N hMB b hb_mem f) =
      MvPolynomial.aeval cbar (MvPowerSeries.truncTotal (R := K) (2 * N) f) := by
    change π (MvPolynomial.aeval b (MvPowerSeries.truncTotal (R := K) (2 * N) f)) = _
    rw [MvPolynomial.comp_aeval_apply, funext hb_lift]
  rw [AlgHom.comp_apply, hmap]
  have hMC2 : MC ^ (2 * N) = ⊥ := ideal_pow_eq_bot_of_le hMC (by omega)
  exact AlgHom.congr_fun
    (psNilpAlgHom_indep_level (K := K) hN (by omega : N ≤ 2 * N) hMC hMC2 cbar hcbar) f
/-- First-order lifting $K[[X_0, \dots, X_{m-1}]] \to B$ attached to $v \in (\ker \pi)^m$. -/
noncomputable def psAugLift {K B : Type*} [Field K] [CommRing B] [Algebra K B] {m : ℕ} (π : B
    →ₐ[K] K) (hsq : (RingHom.ker π.toRingHom) ^ 2 = ⊥) (v : Fin m → RingHom.ker π.toRingHom) :
    MvPowerSeries (Fin m) K →ₐ[K] B :=
  psNilpAlgHom (by omega : 1 ≤ 2) hsq (fun i ↦ (v i : B)) (fun i ↦ (v i).2)
/-- First-order liftings send $X_i \mapsto v_i$ and augment to the constant coefficient. -/
theorem psAugLift_spec {K B : Type*} [Field K] [CommRing B] [Algebra K B] {m : ℕ} (π : B →ₐ[K]
    K) (hsq : (RingHom.ker π.toRingHom) ^ 2 = ⊥) (v : Fin m → RingHom.ker π.toRingHom) : (∀ i :
    Fin m, psAugLift π hsq v (MvPowerSeries.X i) = (v i : B)) ∧ (∀ f : MvPowerSeries (Fin m) K,
    π (psAugLift π hsq v f) = MvPowerSeries.constantCoeff f) := by
  refine ⟨fun i ↦ psTruncMap_X (K := K) (by omega : 2 ≤ 2) (fun j ↦ (v j : B)) i, fun f ↦ ?_⟩
  change π (MvPolynomial.aeval (fun i ↦ (v i : B)) (MvPowerSeries.truncTotal (R := K) 2 f)) = _
  rw [MvPolynomial.comp_aeval_apply]
  have hv0 : (fun i ↦ π (v i : B)) = (0 : Fin m → K) := funext (fun i ↦ (v i).2)
  rw [hv0, MvPolynomial.aeval_zero, Algebra.algebraMap_self, RingHom.id_apply,
    MvPowerSeries.constantCoeff_truncTotal_eq_ite]
  simp
/-- Injectivity of the tangent lifting map on augmented square-zero thickenings. -/
theorem psAugLift_injective {K B : Type*} [Field K] [CommRing B] [Algebra K B] {m : ℕ} (π : B
    →ₐ[K] K) (hsq : (RingHom.ker π.toRingHom) ^ 2 = ⊥) : Function.Injective (psAugLift π hsq :
    (Fin m → RingHom.ker π.toRingHom) → _) := by
  intro v₁ v₂ hEq
  ext i
  have hXi := AlgHom.congr_fun hEq (MvPowerSeries.X i)
  rw [(psAugLift_spec π hsq v₁).1 i, (psAugLift_spec π hsq v₂).1 i] at hXi
  exact hXi
/-- Equidimensionality of the formal power-series hull in $n^2 + d \cdot (n(n - 1) / 2)$
variables. -/
theorem kisinHull_tangent_finrank {K : Type*} [Field K] {n d r : ℕ} (hn : 1 ≤ n) {q : K} {M :
    FilteredPhiNModule K n d r} (hM : IsAdmissiblePhiN q M) : Module.finrank K (Fin
    (framedTanDim n d) → K) = Module.finrank K (LinearMap.range (phiNCoboundary M) ×
    (phiNCentralizer M × ((Fin d → Matrix (Fin n) (Fin n) K) ⧸ filZeroSubmodule K M.htWeights)))
    ∧ Module.finrank K (Fin (framedTanDim n d) → K) = n ^ 2 + d * (n * (n - 1) / 2) ∧ relFlatDim
    n d = 1 + (n ^ 2 + d * (n * (n - 1) / 2)) := by
  have htan := (finrank_phiNFramedTan hn hM).2
  have hpi : Module.finrank K (Fin (framedTanDim n d) → K) = framedTanDim n d := by
    rw [Module.finrank_pi, Fintype.card_fin]
  exact ⟨hpi.trans htan.symm, hpi, rfl⟩

end FormalSmoothnessPowerSeries

section GroundRealizations

/-- Ground framed tangent dimensions $5, 6, 7$ for rank $n = 2$ and degrees $d = 1, 2, 3$. -/
theorem groundDim_rankTwo : framedTanDim 2 1 = 5 ∧ framedTanDim 2 2 = 6 ∧ framedTanDim 2 3 = 7
    := by decide
/-- Ground dimensions: relative $(2, 1) \mapsto 6$ and framed $(3, 2) \mapsto 15$, $(3, 3) \mapsto
18$. -/
theorem groundDim_rankThree : relFlatDim 2 1 = 6 ∧ framedTanDim 3 2 = 15 ∧ framedTanDim 3 3 = 18
    := by decide
/-- Rank-$2$, degree-$2$ scalar crystalline module over $\mathbb{Q}$ with $h^0 = 4$. -/
def scalarCrysTwo : FilteredPhiNModule ℚ 2 2 2 where
  frobMat := Matrix.diagonal ![3, 3]
  monodMat := 0
  inertAct := ![1, 1]
  htWeights := ![![2, 0], ![3, -1]]
/-- Rank-$2$, degree-$2$ regular diagonal crystalline module over $\mathbb{Q}$ with $h^0 = 2$. -/
def diagCrysTwo : FilteredPhiNModule ℚ 2 2 2 where
  frobMat := Matrix.diagonal ![3, 5]
  monodMat := 0
  inertAct := ![Matrix.diagonal ![1, -1], 1]
  htWeights := ![![2, 0], ![4, 1]]
/-- Rank-$2$, degree-$2$ Steinberg semistable module over $\mathbb{Q}$ with $N \ne 0$ and $h^0 =
1$. -/
def steinbergSemiTwo : FilteredPhiNModule ℚ 2 2 2 where
  frobMat := Matrix.diagonal ![6, 2]
  monodMat := Matrix.of ![![0, 1], ![0, 0]]
  inertAct := ![1, 1]
  htWeights := ![![2, 0], ![3, -1]]
/-- Rank-$3$, degree-$2$ regular diagonal crystalline module over $\mathbb{Q}$ with $h^0 = 3$. -/
def regDiagCrysThree : FilteredPhiNModule ℚ 3 2 2 where
  frobMat := Matrix.diagonal ![2, 3, 5]
  monodMat := 0
  inertAct := ![Matrix.diagonal ![1, -1, 1], Matrix.diagonal ![1, 1, -1]]
  htWeights := ![![4, 1, -2], ![5, 2, 0]]
private theorem regular_of_pairs {d n : ℕ} {v : Fin d → Fin n → ℤ} (h : ∀ σ : Fin d, ∀ p ∈
    strictUpperPairs n, v σ p.2 < v σ p.1) : IsRegularHT v :=
  fun σ i j hij ↦ h σ (i, j) (mem_strictUpperPairs_iff.mpr hij)
private theorem diag_comm_rat {n : ℕ} (d₁ d₂ : Fin n → ℚ) : Matrix.diagonal d₁ * Matrix.diagonal
    d₂ = Matrix.diagonal d₂ * Matrix.diagonal d₁ := by
  rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  exact congrArg Matrix.diagonal (funext fun i ↦ mul_comm (d₁ i) (d₂ i))
/-- Admissibility and inertial compatibility of the scalar rank-$2$ crystalline ground module. -/
theorem scalarCrysTwo_admissible : IsAdmissiblePhiN (3 : ℚ) scalarCrysTwo ∧ IsInertialCompat
    scalarCrysTwo ∧ scalarCrysTwo.monodMat = 0 := by
  refine ⟨⟨?_, by simp [scalarCrysTwo], regular_of_pairs (by decide)⟩, ?_, rfl⟩
  · rw [scalarCrysTwo, Matrix.det_diagonal, Fin.prod_univ_two]
    exact isUnit_iff_ne_zero.mpr (by norm_num)
  · intro k
    fin_cases k
    · simp [scalarCrysTwo]
    · simp [scalarCrysTwo]
/-- Admissibility, inertial compatibility, and distinct eigenvalues of the diagonal rank-$2$
module. -/
theorem diagCrysTwo_admissible : IsAdmissiblePhiN (5 : ℚ) diagCrysTwo ∧ IsInertialCompat
    diagCrysTwo ∧ diagCrysTwo.frobMat 0 0 ≠ diagCrysTwo.frobMat 1 1 := by
  refine ⟨⟨?_, by simp [diagCrysTwo], regular_of_pairs (by decide)⟩, ?_, by norm_num [diagCrysTwo]⟩
  · rw [diagCrysTwo, Matrix.det_diagonal, Fin.prod_univ_two]
    exact isUnit_iff_ne_zero.mpr (by norm_num)
  · intro k
    fin_cases k
    · exact ⟨diag_comm_rat _ _, by simp [diagCrysTwo]⟩
    · simp [diagCrysTwo]
private theorem mat_two_ext {A B : Matrix (Fin 2) (Fin 2) ℚ} (h00 : A 0 0 = B 0 0) (h01 : A 0 1
    = B 0 1) (h10 : A 1 0 = B 1 0) (h11 : A 1 1 = B 1 1) : A = B := by
  ext i j
  fin_cases i
  · fin_cases j
    · exact h00
    · exact h01
  · fin_cases j
    · exact h10
    · exact h11
/-- Admissibility, inertial compatibility, and $N \ne 0$ for the Steinberg rank-$2$ module. -/
theorem steinbergSemiTwo_admissible : IsAdmissiblePhiN (3 : ℚ) steinbergSemiTwo ∧
    IsInertialCompat steinbergSemiTwo ∧ steinbergSemiTwo.monodMat ≠ 0 := by
  refine ⟨⟨?_, ?_, regular_of_pairs (by decide)⟩, ?_, ?_⟩
  · rw [steinbergSemiTwo, Matrix.det_diagonal, Fin.prod_univ_two]
    exact isUnit_iff_ne_zero.mpr (by norm_num)
  · ext i j
    have hL : (steinbergSemiTwo.frobMat * steinbergSemiTwo.monodMat) i j =
        (![6, 2] : Fin 2 → ℚ) i * steinbergSemiTwo.monodMat i j :=
      Matrix.diagonal_mul (![6, 2] : Fin 2 → ℚ) steinbergSemiTwo.monodMat i j
    have hR : ((3 : ℚ) • (steinbergSemiTwo.monodMat * steinbergSemiTwo.frobMat)) i j =
        3 * (steinbergSemiTwo.monodMat i j * (![6, 2] : Fin 2 → ℚ) j) := by
      rw [Matrix.smul_apply, smul_eq_mul]
      exact congrArg (3 * ·)
        (Matrix.mul_diagonal (![6, 2] : Fin 2 → ℚ) steinbergSemiTwo.monodMat i j)
    rw [hL, hR]
    fin_cases i
    · fin_cases j
      · norm_num [steinbergSemiTwo]
      · norm_num [steinbergSemiTwo]
    · fin_cases j
      · norm_num [steinbergSemiTwo]
      · norm_num [steinbergSemiTwo]
  · intro k
    fin_cases k
    · simp [steinbergSemiTwo]
    · simp [steinbergSemiTwo]
  · intro h0
    have h01 : steinbergSemiTwo.monodMat 0 1 = 0 := congrFun (congrFun h0 0) 1
    norm_num [steinbergSemiTwo] at h01
/-- Admissibility, inertial compatibility, and framed tangent dimension $15$ in rank $3$. -/
theorem regDiagCrysThree_admissible : IsAdmissiblePhiN (5 : ℚ) regDiagCrysThree ∧
    IsInertialCompat regDiagCrysThree ∧ Module.finrank ℚ (LinearMap.range (phiNCoboundary
    regDiagCrysThree) × (phiNCentralizer regDiagCrysThree × ((Fin 2 → Matrix (Fin 3) (Fin 3) ℚ)
    ⧸ filZeroSubmodule ℚ regDiagCrysThree.htWeights))) = 15 := by
  have hadm : IsAdmissiblePhiN (5 : ℚ) regDiagCrysThree := by
    refine ⟨?_, by simp [regDiagCrysThree], regular_of_pairs (by decide)⟩
    rw [regDiagCrysThree, Matrix.det_diagonal, Fin.prod_univ_three]
    exact isUnit_iff_ne_zero.mpr (by norm_num)
  have hinert : IsInertialCompat regDiagCrysThree := fun k ↦ by
    fin_cases k
    · exact ⟨diag_comm_rat _ _, by simp [regDiagCrysThree]⟩
    · exact ⟨diag_comm_rat _ _, by simp [regDiagCrysThree]⟩
  exact ⟨hadm, hinert,
    (finrank_phiNFramedTan (by decide : 1 ≤ 3) hadm).2.trans groundDim_rankThree.2.1⟩
private theorem mat_two_eq_diag_of_off {X : Matrix (Fin 2) (Fin 2) ℚ} (h01 : X 0 1 = 0) (h10 : X
    1 0 = 0) : X = Matrix.diagonal ![X 0 0, X 1 1] := mat_two_ext rfl h01 h10 rfl
/-- The scalar rank-$2$ crystalline ground module has full centralizer dimension $h^0 = 4$. -/
theorem finrank_h0_scalarCrysTwo : Module.finrank ℚ (phiNCentralizer scalarCrysTwo) = 4 := by
  have htop : phiNCentralizer scalarCrysTwo = ⊤ := by
    rw [eq_top_iff]
    intro X _
    rw [mem_phiNCentralizer_iff]
    have hfrob : scalarCrysTwo.frobMat = (3 : ℚ) • (1 : Matrix (Fin 2) (Fin 2) ℚ) :=
      mat_two_ext (by norm_num [scalarCrysTwo]) (by norm_num [scalarCrysTwo])
        (by norm_num [scalarCrysTwo]) (by norm_num [scalarCrysTwo])
    refine ⟨?_, by simp [scalarCrysTwo], fun k ↦ ?_⟩
    · rw [hfrob, smul_mul_assoc, one_mul, mul_smul_comm, mul_one]
    · fin_cases k
      · simp [scalarCrysTwo]
      · simp [scalarCrysTwo]
  rw [htop, finrank_top, Module.finrank_matrix, Fintype.card_fin, Module.finrank_self]
private theorem mem_diag_cent_iff (X : Matrix (Fin 2) (Fin 2) ℚ) : X ∈ phiNCentralizer
    diagCrysTwo ↔ X 0 1 = 0 ∧ X 1 0 = 0 := by
  rw [mem_phiNCentralizer_iff]
  refine ⟨fun h ↦ ?_, fun ⟨h01, h10⟩ ↦ ?_⟩
  · have h01 := congrFun (congrFun h.1 0) 1
    have h10 := congrFun (congrFun h.1 1) 0
    simp only [diagCrysTwo, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one] at h01 h10
    exact ⟨by linarith, by linarith⟩
  · rw [mat_two_eq_diag_of_off h01 h10]
    refine ⟨diag_comm_rat _ _, by simp [diagCrysTwo], fun k ↦ ?_⟩
    fin_cases k
    · exact diag_comm_rat _ _
    · simp [diagCrysTwo]
/-- The regular diagonal rank-$2$ crystalline ground module has $h^0 = 2$. -/
theorem finrank_h0_diagCrysTwo : Module.finrank ℚ (phiNCentralizer diagCrysTwo) = 2 := by
  let e : phiNCentralizer diagCrysTwo ≃ₗ[ℚ] (Fin 2 → ℚ) :=
    { toFun := fun X i ↦ X.1 i i, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
      invFun := fun d ↦ ⟨Matrix.diagonal d, (mem_diag_cent_iff _).mpr ⟨by simp, by simp⟩⟩
      left_inv := fun X ↦ by
        rcases (mem_diag_cent_iff X.1).mp X.2 with ⟨h01, h10⟩
        exact Subtype.ext ((mat_two_ext (by simp) (by simp [h01]) (by simp [h10]) (by simp) :
          Matrix.diagonal (fun i : Fin 2 ↦ X.1 i i) = X.1))
      right_inv := fun d ↦ funext fun i ↦ by simp }
  rw [LinearEquiv.finrank_eq e, Module.finrank_pi, Fintype.card_fin]
/-- The Steinberg semistable rank-$2$ ground module has scalar centralizer dimension $h^0 = 1$. -/
theorem finrank_h0_steinbergSemiTwo : Module.finrank ℚ (phiNCentralizer steinbergSemiTwo) = 1 :=
    by
  have hmem : ∀ X : Matrix (Fin 2) (Fin 2) ℚ,
      X ∈ phiNCentralizer steinbergSemiTwo ↔ X 0 1 = 0 ∧ X 1 0 = 0 ∧ X 0 0 = X 1 1 := by
    intro X
    rw [mem_phiNCentralizer_iff]
    refine ⟨fun h ↦ ?_, fun ⟨h01, h10, hdiag⟩ ↦ ?_⟩
    · have hf01 := congrFun (congrFun h.1 0) 1
      have hf10 := congrFun (congrFun h.1 1) 0
      have hm01 := congrFun (congrFun h.2.1 0) 1
      simp only [steinbergSemiTwo, Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal_apply,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one] at hf01 hf10 hm01
      simp at hf01 hf10
      exact ⟨by linarith, by linarith, by linarith⟩
    · have hX : X = (X 0 0) • (1 : Matrix (Fin 2) (Fin 2) ℚ) :=
        mat_two_ext (by simp) (by simp [h01]) (by simp [h10]) (by simp [hdiag.symm])
      rw [hX]
      exact ⟨by rw [mul_smul_comm, mul_one, smul_mul_assoc, one_mul],
        by rw [mul_smul_comm, mul_one, smul_mul_assoc, one_mul],
        fun _ ↦ by rw [mul_smul_comm, mul_one, smul_mul_assoc, one_mul]⟩
  let e : phiNCentralizer steinbergSemiTwo ≃ₗ[ℚ] ℚ :=
    { toFun := fun X ↦ X.1 0 0, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
      invFun := fun c ↦ ⟨c • (1 : Matrix (Fin 2) (Fin 2) ℚ),
        (hmem _).mpr ⟨by simp, by simp, by simp⟩⟩
      left_inv := fun X ↦ by
        rcases (hmem X.1).mp X.2 with ⟨h01, h10, hdiag⟩
        exact Subtype.ext (mat_two_ext (by simp) (by simp [h01]) (by simp [h10])
          (by simp [hdiag.symm]))
      right_inv := fun c ↦ by simp }
  rw [LinearEquiv.finrank_eq e, Module.finrank_self]
/-- Rank-$2$ ground modules have $h^0 \in \{4, 2, 1\}$ yet identical framed tangent dimension $6$.
-/
theorem centralizer_jump_same_tanDim : (Module.finrank ℚ (phiNCentralizer scalarCrysTwo) = 4 ∧
    Module.finrank ℚ (phiNCentralizer diagCrysTwo) = 2 ∧ Module.finrank ℚ (phiNCentralizer
    steinbergSemiTwo) = 1) ∧ Module.finrank ℚ (LinearMap.range (phiNCoboundary scalarCrysTwo) ×
    (phiNCentralizer scalarCrysTwo × ((Fin 2 → Matrix (Fin 2) (Fin 2) ℚ) ⧸ filZeroSubmodule ℚ
    scalarCrysTwo.htWeights))) = 6 ∧ Module.finrank ℚ (LinearMap.range (phiNCoboundary
    diagCrysTwo) × (phiNCentralizer diagCrysTwo × ((Fin 2 → Matrix (Fin 2) (Fin 2) ℚ) ⧸
    filZeroSubmodule ℚ diagCrysTwo.htWeights))) = 6 := by
  refine ⟨⟨finrank_h0_scalarCrysTwo, finrank_h0_diagCrysTwo, finrank_h0_steinbergSemiTwo⟩, ?_, ?_⟩
  · rw [(finrank_phiNFramedTan (by decide : 1 ≤ 2) scalarCrysTwo_admissible.1).2,
      groundDim_rankTwo.2.1]
  · rw [(finrank_phiNFramedTan (by decide : 1 ≤ 2) diagCrysTwo_admissible.1).2,
      groundDim_rankTwo.2.1]
/-- The Steinberg semistable rank-$2$ ground module also has framed tangent dimension $6$. -/
theorem steinberg_tanDim_six : Module.finrank ℚ (LinearMap.range (phiNCoboundary
    steinbergSemiTwo) × (phiNCentralizer steinbergSemiTwo × ((Fin 2 → Matrix (Fin 2) (Fin 2) ℚ)
    ⧸ filZeroSubmodule ℚ steinbergSemiTwo.htWeights))) = 6 := by
  rw [(finrank_phiNFramedTan (by decide : 1 ≤ 2) steinbergSemiTwo_admissible.1).2,
    groundDim_rankTwo.2.1]
/-- Two-point characteristic-zero specialization family $\mathbb{Z}[X] \to \mathbb{Z}$ at $3$ and
$5$. -/
noncomputable def oddPrimeTwoSpec : Fin 2 → (Polynomial ℤ →+* ℤ) :=
  ![Polynomial.evalRingHom 3, Polynomial.evalRingHom 5]
/-- Ground quotient at $3$ and $5$ is reduced and both $3$-torsion-free and $5$-torsion-free. -/
theorem oddPrimeTwoSpec_reduced_tf : IsReduced (Polynomial ℤ ⧸ crysQuotIdeal oddPrimeTwoSpec) ∧
    IsPrimeTorsionFree 3 (Polynomial ℤ ⧸ crysQuotIdeal oddPrimeTwoSpec) ∧ IsPrimeTorsionFree 5
    (Polynomial ℤ ⧸ crysQuotIdeal oddPrimeTwoSpec) := by
  have htfZ : ∀ l : ℕ, l ≠ 0 → ∀ _ : Fin 2, IsPrimeTorsionFree l ℤ := by
    intro l hl _ z hz
    have hmul : (l : ℤ) * z = 0 := by simpa [nsmul_eq_mul] using hz
    rcases mul_eq_zero.mp hmul with hl0 | hz0
    · exact absurd (Nat.cast_eq_zero.mp hl0) hl
    · exact hz0
  have hp3 : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hp5 : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  exact ⟨(isReduced_crysQuot oddPrimeTwoSpec).2,
    (crysQuot_primeTorsionFree 3 (by decide) oddPrimeTwoSpec (htfZ 3 (by decide))).1,
    (crysQuot_primeTorsionFree 5 (by decide) oddPrimeTwoSpec (htfZ 5 (by decide))).1⟩

end GroundRealizations

section SharpnessCounterexamples
/-- Strict Hodge--Tate regularity of the weights of the scalar rank-$2$ crystalline module. -/
theorem scalarCrysTwo_isRegularHT : IsRegularHT scalarCrysTwo.htWeights :=
  scalarCrysTwo_admissible.1.2.2
/-- Irregular rank-$3$, degree-$2$ weights carrying the colliding tuple $(2, 2, 0)$ at $\sigma =
0$. -/
def collidingWeightsThree : Fin 2 → Fin 3 → ℤ := ![![2, 2, 0], ![3, 1, 0]]
/-- Weak Hodge--Tate monotonicity and $\sigma = 0$ collision of the irregular rank-$3$ weights. -/
theorem collidingWeightsThree_semireg :
    IsSemiregularHT collidingWeightsThree ∧ collidingWeightsThree 0 0 = 2 := by
  have hsemi : ∀ σ : Fin 2, ∀ i j : Fin 3, i ≤ j →
      collidingWeightsThree σ j ≤ collidingWeightsThree σ i := by decide
  exact ⟨hsemi, rfl⟩
/-- Sharpness (a): colliding weights $(2, 2, 0)$ drop counts strictly to $2 < 3$ and $5 < 6$. -/
theorem sharpness_colliding_weights : posRootCount ![2, 2, 0] = 2 ∧ ¬IsRegularHT
    collidingWeightsThree ∧ Module.finrank ℚ ((Fin 2 → Matrix (Fin 3) (Fin 3) ℚ) ⧸
    filZeroSubmodule ℚ collidingWeightsThree) = 5 := by
  have hnotreg : ¬IsRegularHT collidingWeightsThree := by
    intro hreg
    have hlt := hreg 0 (by decide : (0 : Fin 3) < 1)
    simp [collidingWeightsThree] at hlt
  have hfil : filQuotDim collidingWeightsThree = 5 := by decide
  refine ⟨by decide, hnotreg, ?_⟩
  rw [finrank_filQuot ℚ collidingWeightsThree, hfil]
/-- Unsaturated $\ell$-torsion ideal $(\ell X) \subseteq \mathbb{Z}[X]$ with non-zero torsion
$[X]$. -/
noncomputable def torsionIdealPoly (l : ℕ) : Ideal (Polynomial ℤ) :=
  Ideal.span {(l : Polynomial ℤ) * Polynomial.X}
/-- Membership in the unsaturated $\ell$-torsion ideal holds iff $\ell X$ divides the polynomial. -/
@[scoped simp] theorem mem_torsionIdealPoly_iff {l : ℕ} {P : Polynomial ℤ} :
    P ∈ torsionIdealPoly l ↔ (l : Polynomial ℤ) * Polynomial.X ∣ P := Ideal.mem_span_singleton
/-- The generator $3 X$ belongs to the unsaturated $3$-torsion ideal of $\mathbb{Z}[X]$. -/
theorem torsionIdealPoly_three_mem : (3 : Polynomial ℤ) * Polynomial.X ∈ torsionIdealPoly 3 :=
  Ideal.subset_span (Set.mem_singleton _)
/-- Sharpness (b): $\mathbb{Z}[X] / (\ell X)$ has $\ell$-torsion for $\ell \ge 3$, cured by
$\ell$-saturation. -/
theorem sharpness_unsat_torsion (l : ℕ) [Fact l.Prime] (hl : 3 ≤ l) : ¬IsPrimeTorsionFree l
    (Polynomial ℤ ⧸ torsionIdealPoly l) ∧ Polynomial.X ∈ primeSatIdeal l (torsionIdealPoly l) ∧
    IsPrimeTorsionFree l (Polynomial ℤ ⧸ primeSatIdeal l (torsionIdealPoly l)) := by
  refine ⟨?_, ?_, (quotient_primeSatIdeal_tf l hl (torsionIdealPoly l)).2⟩
  · intro htf
    have hkill : l • Ideal.Quotient.mk (torsionIdealPoly l) Polynomial.X = 0 := by
      have hmem : (l : Polynomial ℤ) * Polynomial.X ∈ torsionIdealPoly l :=
        Ideal.subset_span (Set.mem_singleton _)
      rw [nsmul_eq_mul, ← map_natCast (Ideal.Quotient.mk (torsionIdealPoly l)), ← map_mul,
        Ideal.Quotient.eq_zero_iff_mem]
      exact hmem
    have hXmem : Polynomial.X ∈ torsionIdealPoly l :=
      (Ideal.Quotient.eq_zero_iff_mem).mp (htf _ hkill)
    rw [torsionIdealPoly, Ideal.mem_span_singleton] at hXmem
    rcases hXmem with ⟨Q, hQ⟩
    have hc1 := congrArg (fun P : Polynomial ℤ ↦ P.coeff 1) hQ
    have hrhs : (((l : Polynomial ℤ) * Polynomial.X) * Q).coeff 1 = (l : ℤ) * Q.coeff 0 := by
      rw [mul_assoc, ← Polynomial.C_eq_natCast, Polynomial.coeff_C_mul, Polynomial.coeff_X_mul]
    rw [Polynomial.coeff_X_one, hrhs] at hc1
    have habs : (1 : ℕ) = l * (Q.coeff 0).natAbs := by
      simpa [Int.natAbs_mul] using congrArg Int.natAbs hc1
    rcases Nat.eq_zero_or_pos (Q.coeff 0).natAbs with h0 | hpos
    · rw [h0, mul_zero] at habs
      omega
    · have hge : 3 ≤ l * (Q.coeff 0).natAbs := le_trans hl (Nat.le_mul_of_pos_right l hpos)
      omega
  · refine ⟨1, ?_⟩
    rw [pow_one]
    exact Ideal.subset_span (Set.mem_singleton _)
/-- Ground unsaturated $\ell$-torsion failure instantiated at odd primes $\ell = 3$ and $\ell =
5$. -/
theorem sharpness_unsat_three_five : ¬IsPrimeTorsionFree 3 (Polynomial ℤ ⧸ torsionIdealPoly 3) ∧
    ¬IsPrimeTorsionFree 5 (Polynomial ℤ ⧸ torsionIdealPoly 5) := by
  have hp3 : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hp5 : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  exact ⟨(sharpness_unsat_torsion 3 (by decide)).1, (sharpness_unsat_torsion 5 (by decide)).1⟩
/-- Concrete obstructed framing map into a rank-$2$, degree-$2$ space with $H^2_f = \mathbb{Q}$. -/
def obstructedFramingDelta : Matrix (Fin 2) (Fin 2) ℚ →ₗ[ℚ] LinearMap.range (phiNCoboundary
    scalarCrysTwo) × (phiNCentralizer scalarCrysTwo × ((Fin 2 → Matrix (Fin 2) (Fin 2) ℚ) ⧸
    filZeroSubmodule ℚ scalarCrysTwo.htWeights) × ℚ) :=
  LinearMap.prod (phiNCoboundary scalarCrysTwo).rangeRestrict 0
/-- Concrete obstructed unframing projection onto the $7$-dimensional obstructed $H^1_f$ space. -/
def obstructedUnframingProj : LinearMap.range (phiNCoboundary scalarCrysTwo) × (phiNCentralizer
    scalarCrysTwo × ((Fin 2 → Matrix (Fin 2) (Fin 2) ℚ) ⧸ filZeroSubmodule ℚ
    scalarCrysTwo.htWeights) × ℚ) →ₗ[ℚ] phiNCentralizer scalarCrysTwo × ((Fin 2 → Matrix (Fin 2)
    (Fin 2) ℚ) ⧸ filZeroSubmodule ℚ scalarCrysTwo.htWeights) × ℚ :=
  LinearMap.snd ℚ (LinearMap.range (phiNCoboundary scalarCrysTwo)) _
/-- Sharpness (c): a $1$-dimensional obstruction $H^2_f = \mathbb{Q}$ shifts framed dimension from
$6$ to $7$. -/
theorem sharpness_obstructed_shift : LinearMap.ker obstructedFramingDelta = phiNCentralizer
    scalarCrysTwo ∧ LinearMap.range obstructedFramingDelta = LinearMap.ker
    obstructedUnframingProj ∧ Module.finrank ℚ (LinearMap.range (phiNCoboundary scalarCrysTwo) ×
    (phiNCentralizer scalarCrysTwo × ((Fin 2 → Matrix (Fin 2) (Fin 2) ℚ) ⧸ filZeroSubmodule ℚ
    scalarCrysTwo.htWeights) × ℚ)) = framedTanDim 2 2 + 1 := by
  have hker : LinearMap.ker obstructedFramingDelta = phiNCentralizer scalarCrysTwo := by
    ext X
    change ((phiNCoboundary scalarCrysTwo).rangeRestrict X,
      (0 : phiNCentralizer scalarCrysTwo × _)) = (0, 0) ↔ phiNCoboundary scalarCrysTwo X = 0
    simp [Subtype.ext_iff]
  have hex : LinearMap.range obstructedFramingDelta = LinearMap.ker obstructedUnframingProj := by
    ext x
    simp only [obstructedFramingDelta, obstructedUnframingProj, LinearMap.mem_range,
      LinearMap.prod_apply, LinearMap.mem_ker, LinearMap.snd_apply]
    refine ⟨fun ⟨X, hX⟩ ↦ hX ▸ rfl, fun hx ↦ ?_⟩
    rcases x with ⟨⟨y, X, rfl⟩, z⟩
    simp only at hx
    exact hx ▸ ⟨X, rfl⟩
  have hsurj : Function.Surjective obstructedUnframingProj := fun z ↦ ⟨(0, z), rfl⟩
  have heuler : Module.finrank ℚ (phiNCentralizer scalarCrysTwo ×
      ((Fin 2 → Matrix (Fin 2) (Fin 2) ℚ) ⧸ filZeroSubmodule ℚ scalarCrysTwo.htWeights) × ℚ) =
      Module.finrank ℚ (phiNCentralizer scalarCrysTwo) +
        Module.finrank ℚ
          ((Fin 2 → Matrix (Fin 2) (Fin 2) ℚ) ⧸ filZeroSubmodule ℚ scalarCrysTwo.htWeights) +
        Module.finrank ℚ ℚ := by rw [Module.finrank_prod, Module.finrank_prod, add_assoc]
  have hobstr := exact_framing_obstructed_eq (H2f := ℚ) (by decide : 1 ≤ 2)
    scalarCrysTwo_admissible.1.2.2 (phiNCentralizer scalarCrysTwo)
    obstructedFramingDelta obstructedUnframingProj hker hex hsurj heuler
  rw [Module.finrank_self] at hobstr
  exact ⟨hker, hex, hobstr⟩

end SharpnessCounterexamples

end NumberTheory.GaloisDeformation.PotentiallyCrystallineRing
