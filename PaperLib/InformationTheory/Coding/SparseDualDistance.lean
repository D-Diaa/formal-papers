module

public import Cslib.Computability.Circuit.Boolean.Complexity
public import Cslib.Probability.PMF
public import CslibFrontier.Foundations.Data.BitString.ZModTwo
public import Mathlib.InformationTheory.Hamming
public import PaperLib.InformationTheory.Coding.CoveringRate
public import TauCeti.InformationTheory.Coding.Matrix
public import TauCeti.InformationTheory.Coding.MinimumDistance.Basic

import CslibFrontier.Computability.Circuit.Complexity
import CslibFrontier.Probability.PMF.Event
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.FieldTheory.Finiteness
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PaperLib.InformationTheory.Coding.GilbertVarshamov

/-!
# Column-Sparse Matrices, Dual Distance, Circuit Sampling, and Random Gilbert–Varshamov Bounds

This module develops column-$k$-sparse matrices, dual-distance lower bounds, circuit-sampleable
binary matrix distributions, and non-asymptotic random parity-check and random generator
Gilbert–Varshamov tail bounds over finite fields under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main definitions

* `PaperLib.InformationTheory.IsColumnKSparse`: predicate asserting every column of a matrix
  `A : Matrix (Fin n) (Fin m) F` has exact Hamming weight `k`.
* `PaperLib.InformationTheory.HasDualDistanceAtLeast`: predicate asserting every nonzero vector `x`
  in the right kernel `A *ᵥ x = 0` has Hamming weight at least `d`.
* `PaperLib.InformationTheory.IsCircuitSampleableMatrixDist`: predicate asserting a binary matrix
  distribution `M : PMF (Matrix (Fin n) (Fin m) (ZMod 2))` is the pushforward of `r` uniform bits
  through a multi-output De Morgan Boolean circuit of gate complexity at most `s`.

## Main results

Inside `namespace PaperLib.InformationTheory`:
* `isColumnKSparse_iff`, `IsColumnKSparse.hammingNorm_mulVec_le`, `isColumnKSparse_one`,
  `not_isColumnKSparse_of_lt`: column-$k$-sparsity weight expansion, identity witness, and row-count
  sharpness.
* `hasDualDistanceAtLeast_iff`, `HasDualDistanceAtLeast.mono`, `HasDualDistanceAtLeast.zero`,
  `hasDualDistanceAtLeast_iff_checkedBy`, `hasDualDistanceAtLeast_iff_linearIndependent_cols`,
  `hasDualDistanceAtLeast_one`, `exists_columnThreeSparse_dualDistance_four`,
  `not_hasDualDistanceAtLeast_three_of_choose_lt`: dual-distance characterizations via `A.checkedBy`
  and $r$-wise column linear independence, $K_4$ incidence witness, and pigeonhole sharpness bound.
* `isCircuitSampleableMatrixDist_iff`, `IsCircuitSampleableMatrixDist.mono_size`,
  `isCircuitSampleableMatrixDist_uniform`,
  `not_isCircuitSampleableMatrixDist_uniform_zero_bits`: circuit-sampleable matrix distributions,
  zero-gate uniform sampling witness, and zero-seed sharpness counterexample.
* `prob_random_parityCheck_not_hasDualDistanceAtLeast_le`,
  `prob_random_generator_minWeight_lt_le`: non-asymptotic Gilbert–Varshamov tail bounds for
  uniformly random parity-check and generator matrices over arbitrary finite fields.

## References

* F. J. MacWilliams and N. J. A. Sloane (1977), *The Theory of Error-Correcting Codes*,
  North-Holland, Ch. 1 & Ch. 17, ISBN 0-444-85193-3.
* R. G. Gallager (1963), *Low-Density Parity-Check Codes*, MIT Press, ISBN 978-0-262-57177-7.
* V. Guruswami, A. Rudra, and M. Sudan (2025), *Essential Coding Theory*, Ch. 3 & Ch. 4.
-/

public section

namespace PaperLib.InformationTheory

open Matrix MeasureTheory Cslib.Probability
open scoped ENNReal BigOperators

/-! ### Column-`k`-Sparse Matrices -/

/-- A matrix `A : Matrix (Fin n) (Fin m) F` is *column-$k$-sparse* if every column of `A` has
exact Hamming weight `k`. -/
@[expose] def IsColumnKSparse {F : Type*} [Zero F] [DecidableEq F] {n m : ℕ}
    (A : Matrix (Fin n) (Fin m) F) (k : ℕ) : Prop :=
  ∀ j : Fin m, hammingNorm (fun i ↦ A i j) = k

/-- Characterization of `IsColumnKSparse`. -/
theorem isColumnKSparse_iff {F : Type*} [Zero F] [DecidableEq F] {n m : ℕ}
    {A : Matrix (Fin n) (Fin m) F} {k : ℕ} :
    IsColumnKSparse A k ↔ ∀ j : Fin m, hammingNorm (fun i ↦ A i j) = k := Iff.rfl

/-- Multiplying a vector `x` by a column-$k$-sparse matrix expands its Hamming weight by at most
a factor of `k`. -/
theorem IsColumnKSparse.hammingNorm_mulVec_le {F : Type*} [Semiring F] [DecidableEq F] {n m : ℕ}
    {A : Matrix (Fin n) (Fin m) F} {k : ℕ} (hA : IsColumnKSparse A k) (x : Fin m → F) :
    hammingNorm (A *ᵥ x) ≤ k * hammingNorm x := by
  let S : Finset (Fin m) := Finset.univ.filter fun j : Fin m ↦ x j ≠ 0
  have hsub :
      (Finset.univ.filter fun i : Fin n ↦ (A *ᵥ x) i ≠ 0) ⊆
        S.biUnion (fun j ↦ Finset.univ.filter fun i : Fin n ↦ A i j ≠ 0) := by
    intro i hi
    rw [Finset.mem_filter] at hi
    rw [Finset.mem_biUnion]
    have hne : ∑ j : Fin m, A i j * x j ≠ 0 := by simpa [Matrix.mulVec, dotProduct] using hi.2
    obtain ⟨j, _, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, fun hxj ↦ hj (by simp [hxj])⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ i, fun haij ↦ hj (by simp [haij])⟩⟩
  calc
    hammingNorm (A *ᵥ x)
        = (Finset.univ.filter fun i : Fin n ↦ (A *ᵥ x) i ≠ 0).card := rfl
    _ ≤ (S.biUnion (fun j ↦ Finset.univ.filter fun i : Fin n ↦ A i j ≠ 0)).card :=
        Finset.card_le_card hsub
    _ ≤ ∑ j ∈ S, (Finset.univ.filter fun i : Fin n ↦ A i j ≠ 0).card := Finset.card_biUnion_le
    _ = ∑ _j ∈ S, k := Finset.sum_congr rfl fun j _ ↦ hA j
    _ = k * hammingNorm x := by rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm]; rfl

/-- The `n × n` identity matrix over any nontrivial zero-one type (such as `ZMod 2`) is
column-`1`-sparse. -/
@[simp] theorem isColumnKSparse_one {F : Type*} [Zero F] [One F] [NeZero (1 : F)] [DecidableEq F]
    (n : ℕ) : IsColumnKSparse (1 : Matrix (Fin n) (Fin n) F) 1 := by
  intro j
  have hfilt :
      (Finset.univ.filter fun i : Fin n ↦ (1 : Matrix (Fin n) (Fin n) F) i j ≠ 0) = {j} := by
    ext i
    simp [Matrix.one_apply, one_ne_zero]
  change (Finset.univ.filter fun i : Fin n ↦ (1 : Matrix (Fin n) (Fin n) F) i j ≠ 0).card = 1
  rw [hfilt, Finset.card_singleton]

/-- Row-count sharpness: when $m > 0$ and $n < k$, no $n \times m$ matrix can be
column-$k$-sparse. -/
theorem not_isColumnKSparse_of_lt {F : Type*} [Zero F] [DecidableEq F] {n m k : ℕ}
    (hm : 0 < m) (hnk : n < k) (A : Matrix (Fin n) (Fin m) F) :
    ¬ IsColumnKSparse A k := by
  intro hA
  have hle : hammingNorm (fun i : Fin n ↦ A i ⟨0, hm⟩) ≤ n := by
    simpa using hammingNorm_le_card_fintype (x := fun i : Fin n ↦ A i ⟨0, hm⟩)
  have heq := hA ⟨0, hm⟩
  omega

/-! ### Dual Distance Lower Bounds -/

/-- A matrix `A : Matrix (Fin n) (Fin m) F` has *dual distance at least `d`* if every nonzero
vector `x` in the right kernel `A *ᵥ x = 0` has Hamming weight at least `d`. -/
@[expose] def HasDualDistanceAtLeast {F : Type*} [Semiring F] [DecidableEq F] {n m : ℕ}
    (A : Matrix (Fin n) (Fin m) F) (d : ℕ) : Prop :=
  ∀ x : Fin m → F, x ≠ 0 → A *ᵥ x = 0 → d ≤ hammingNorm x

/-- Characterization of `HasDualDistanceAtLeast`. -/
theorem hasDualDistanceAtLeast_iff {F : Type*} [Semiring F] [DecidableEq F] {n m : ℕ}
    {A : Matrix (Fin n) (Fin m) F} {d : ℕ} :
    HasDualDistanceAtLeast A d ↔
      ∀ x : Fin m → F, x ≠ 0 → A *ᵥ x = 0 → d ≤ hammingNorm x := Iff.rfl

/-- Dual distance lower bounds are antitone in the threshold `d`. -/
theorem HasDualDistanceAtLeast.mono {F : Type*} [Semiring F] [DecidableEq F] {n m d₁ d₂ : ℕ}
    {A : Matrix (Fin n) (Fin m) F} (hA : HasDualDistanceAtLeast A d₂) (hd : d₁ ≤ d₂) :
    HasDualDistanceAtLeast A d₁ :=
  fun x hx hAx ↦ hd.trans (hA x hx hAx)

/-- Every matrix trivially has dual distance at least `0`. -/
@[simp] theorem HasDualDistanceAtLeast.zero {F : Type*} [Semiring F] [DecidableEq F] {n m : ℕ}
    (A : Matrix (Fin n) (Fin m) F) : HasDualDistanceAtLeast A 0 :=
  fun _ _ _ ↦ Nat.zero_le _

/-- When the linear code `A.checkedBy` checked by `A` is nontrivial, `HasDualDistanceAtLeast A d`
is equivalent to `d ≤ Set.hammingMinDist (A.checkedBy : Set (Fin m → F))`. -/
theorem hasDualDistanceAtLeast_iff_checkedBy {F : Type*} [Field F] [DecidableEq F] {n m : ℕ}
    {A : Matrix (Fin n) (Fin m) F} (hA : A.checkedBy ≠ ⊥) {d : ℕ} :
    HasDualDistanceAtLeast A d ↔ d ≤ Set.hammingMinDist (A.checkedBy : Set (Fin m → F)) := by
  have hAdd : A.checkedBy.toAddSubgroup ≠ ⊥ := fun h ↦ hA <| by
    ext x
    simpa using SetLike.ext_iff.mp h x
  rw [show (A.checkedBy : Set (Fin m → F)) = (A.checkedBy.toAddSubgroup : Set (Fin m → F)) from rfl,
    Set.le_hammingMinDist_iff_hammingNorm hAdd, hasDualDistanceAtLeast_iff]
  exact ⟨fun h x hx hx0 ↦ h x hx0 ((Matrix.mem_checkedBy_iff (H := A) (x := x)).mp hx),
    fun h x hx0 hAx ↦ h x ((Matrix.mem_checkedBy_iff (H := A) (x := x)).mpr hAx) hx0⟩

private lemma mulVec_eq_sum_col {F : Type*} [CommSemiring F] {n m : ℕ}
    (A : Matrix (Fin n) (Fin m) F) (x : Fin m → F) :
    A *ᵥ x = ∑ j : Fin m, x j • A.col j := by
  ext i
  simp [Matrix.mulVec, dotProduct, Matrix.col, mul_comm]

/-- Over a field `F`, a matrix `A` has dual distance at least `r + 1` if and only if every subset
of at most `r` columns of `A` is linearly independent over `F`. -/
theorem hasDualDistanceAtLeast_iff_linearIndependent_cols {F : Type*} [Field F] [DecidableEq F]
    {n m : ℕ} (A : Matrix (Fin n) (Fin m) F) (r : ℕ) :
    HasDualDistanceAtLeast A (r + 1) ↔
      ∀ R : Finset (Fin m), R.card ≤ r → LinearIndependent F (fun j : R ↦ A.col j.1) := by
  constructor
  · intro hA R hR
    rw [Fintype.linearIndependent_iff]
    intro g hg
    let x : Fin m → F := fun j ↦ if hj : j ∈ R then g ⟨j, hj⟩ else 0
    have hAx : A *ᵥ x = 0 := by
      rw [mulVec_eq_sum_col]
      have hsum : (∑ j : Fin m, x j • A.col j) = ∑ j ∈ R, x j • A.col j :=
        (Finset.sum_subset (Finset.subset_univ R) fun j _ hjR ↦ by simp [x, hjR]).symm
      rw [hsum, ← Finset.sum_coe_sort R (fun j ↦ x j • A.col j)]
      convert hg using 1
      exact Finset.sum_congr rfl fun j _ ↦ by simp [x, j.2]
    have hnorm : hammingNorm x ≤ r := by
      refine (Finset.card_le_card ?_).trans hR
      intro j hj
      rw [Finset.mem_filter] at hj
      by_contra hjR
      exact hj.2 (by simp [x, hjR])
    have hx0 : x = 0 := by
      by_contra hne
      have hge := hA x hne hAx
      omega
    intro j
    simpa [x, j.2] using congrFun hx0 j.1
  · intro hli x hx0 hAx
    by_contra hlt
    push Not at hlt
    let R : Finset (Fin m) := Finset.univ.filter fun j : Fin m ↦ x j ≠ 0
    have hR : R.card ≤ r := Nat.le_of_lt_succ hlt
    have hcomb : ∑ j : R, x j.1 • A.col j.1 = 0 := by
      rw [Finset.sum_coe_sort R (fun j ↦ x j • A.col j)]
      have hsum : (∑ j ∈ R, x j • A.col j) = ∑ j : Fin m, x j • A.col j :=
        Finset.sum_subset (Finset.subset_univ R) fun j _ hjR ↦ by
          have hxj : x j = 0 := by
            by_contra hne
            exact hjR (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩)
          simp [hxj]
      rw [hsum, ← mulVec_eq_sum_col]
      exact hAx
    have hall := (Fintype.linearIndependent_iff.mp (hli R hR)) (fun j : R ↦ x j.1) hcomb
    apply hx0
    ext j
    by_cases hxj : x j = 0
    · exact hxj
    · exact hall ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hxj⟩⟩

/-- The `n × n` identity matrix over any semiring has trivial right kernel and hence dual distance
at least `d` for every `d : ℕ`. -/
theorem hasDualDistanceAtLeast_one {F : Type*} [Semiring F] [DecidableEq F] (n d : ℕ) :
    HasDualDistanceAtLeast (1 : Matrix (Fin n) (Fin n) F) d := by
  intro x hx hAx
  rw [Matrix.one_mulVec] at hAx
  exact absurd hAx hx

private def k4IncidenceMatrix : Matrix (Fin 6) (Fin 4) (ZMod 2) :=
  Matrix.of ![![1, 1, 0, 0], ![1, 0, 1, 0], ![1, 0, 0, 1],
              ![0, 1, 1, 0], ![0, 1, 0, 1], ![0, 0, 1, 1]]

/-- Non-degenerate column-$3$-sparse binary $6 \times 4$ matrix witness (the edge-vertex incidence
matrix of $K_4$) achieving exact dual distance $4$. -/
theorem exists_columnThreeSparse_dualDistance_four :
    ∃ A : Matrix (Fin 6) (Fin 4) (ZMod 2),
      IsColumnKSparse A 3 ∧ HasDualDistanceAtLeast A 4 ∧ ¬ HasDualDistanceAtLeast A 5 := by
  refine ⟨k4IncidenceMatrix, ?_, ?_, ?_⟩
  · rw [isColumnKSparse_iff]
    decide
  · rw [hasDualDistanceAtLeast_iff]
    decide
  · rw [hasDualDistanceAtLeast_iff]
    decide

private lemma zmod2_eq_of_ne_zero_iff {a b : ZMod 2} (h : a ≠ 0 ↔ b ≠ 0) : a = b := by
  revert a b h
  decide

/-- **Pigeonhole sharpness bound**: if $\binom{n}{k} < m$, then no column-$k$-sparse binary
$n \times m$ matrix has dual distance at least $3$, since two distinct columns share the same
support and sum to $0$ over $\mathbb{F}_2$. -/
theorem not_hasDualDistanceAtLeast_three_of_choose_lt {n m k : ℕ}
    (h : n.choose k < m) {A : Matrix (Fin n) (Fin m) (ZMod 2)} (hA : IsColumnKSparse A k) :
    ¬ HasDualDistanceAtLeast A 3 := by
  intro hd
  let supp : Fin m → Finset (Fin n) := fun j ↦ Finset.univ.filter fun i : Fin n ↦ A i j ≠ 0
  have hmaps : ∀ j ∈ (Finset.univ : Finset (Fin m)),
      supp j ∈ (Finset.univ : Finset (Fin n)).powersetCard k := fun j _ ↦
    Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hA j⟩
  have hcard :
      ((Finset.univ : Finset (Fin n)).powersetCard k).card <
        (Finset.univ : Finset (Fin m)).card := by simpa [Finset.card_powersetCard] using h
  obtain ⟨j₁, _, j₂, _, hne, heq⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard hmaps
  have hcol : ∀ i : Fin n, A i j₁ = A i j₂ := fun i ↦
    zmod2_eq_of_ne_zero_iff (by simpa [supp] using Finset.ext_iff.mp heq i)
  let x : Fin m → ZMod 2 := fun j ↦ (if j = j₁ then 1 else 0) + (if j = j₂ then 1 else 0)
  have hx0 : x ≠ 0 := fun h0 ↦ by
    have hj₁ := congrFun h0 j₁
    simp [x, hne] at hj₁
  have hAx : A *ᵥ x = 0 := by
    ext i
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, x, mul_add, Finset.sum_add_distrib,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hcol i]
    exact CharTwo.add_self_eq_zero (A i j₂)
  have hsupp_x : (Finset.univ.filter fun j : Fin m ↦ x j ≠ 0) = {j₁, j₂} := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, x]
    by_cases h1 : j = j₁
    · subst h1; simp [hne]
    · by_cases h2 : j = j₂
      · subst h2; simp [hne.symm]
      · simp [h1, h2]
  have hnorm : hammingNorm x = 2 := by
    change (Finset.univ.filter fun j : Fin m ↦ x j ≠ 0).card = 2
    rw [hsupp_x, Finset.card_pair hne]
  have h3 := hd x hx0 hAx
  omega

/-! ### Circuit-Sampleable Binary Matrix Distributions -/

/-- A binary matrix distribution `M` over `Matrix (Fin n) (Fin m) (ZMod 2)` is
*`(r, s)`-circuit-sampleable* if it is the pushforward of the uniform distribution on `r` bits
through a multi-output De Morgan Boolean circuit of gate complexity at most `s`. -/
@[expose] def IsCircuitSampleableMatrixDist {n m : ℕ}
    (M : PMF (Matrix (Fin n) (Fin m) (ZMod 2))) (r s : ℕ) : Prop :=
  ∃ f : (Fin r → Bool) → (Fin (n * m) → Bool),
    Cslib.Circuits.complexity Cslib.Circuits.Boolean.interpretation f ≤ s ∧
    M = (PMF.uniformOfFintype (Fin r → Bool)).map
      (fun ω ↦ Matrix.of fun i j ↦
        Cslib.BitString.bitEquiv.symm (f ω (finProdFinEquiv (i, j))))

/-- Characterization of `IsCircuitSampleableMatrixDist`. -/
theorem isCircuitSampleableMatrixDist_iff {n m : ℕ}
    {M : PMF (Matrix (Fin n) (Fin m) (ZMod 2))} {r s : ℕ} :
    IsCircuitSampleableMatrixDist M r s ↔
      ∃ f : (Fin r → Bool) → (Fin (n * m) → Bool),
        Cslib.Circuits.complexity Cslib.Circuits.Boolean.interpretation f ≤ s ∧
        M = (PMF.uniformOfFintype (Fin r → Bool)).map
          (fun ω ↦ Matrix.of fun i j ↦
            Cslib.BitString.bitEquiv.symm (f ω (finProdFinEquiv (i, j)))) := Iff.rfl

/-- Increasing the circuit gate budget preserves `IsCircuitSampleableMatrixDist`. -/
theorem IsCircuitSampleableMatrixDist.mono_size {n m r s₁ s₂ : ℕ}
    {M : PMF (Matrix (Fin n) (Fin m) (ZMod 2))}
    (hM : IsCircuitSampleableMatrixDist M r s₁) (hs : s₁ ≤ s₂) :
    IsCircuitSampleableMatrixDist M r s₂ := by
  obtain ⟨f, hf, hmap⟩ := hM
  exact ⟨f, hf.trans hs, hmap⟩

private def bitsToMatEquiv (n m : ℕ) :
    (Fin (n * m) → Bool) ≃ Matrix (Fin n) (Fin m) (ZMod 2) where
  toFun ω := Matrix.of fun i j ↦ Cslib.BitString.bitEquiv.symm (ω (finProdFinEquiv (i, j)))
  invFun A idx := Cslib.BitString.bitEquiv (A (finProdFinEquiv.symm idx).1
    (finProdFinEquiv.symm idx).2)
  left_inv ω := by
    ext idx
    simp only [Matrix.of_apply, RingEquiv.apply_symm_apply, Prod.mk.eta]
    exact congrArg ω (finProdFinEquiv.apply_symm_apply idx)
  right_inv A := by
    ext i j
    simp only [Matrix.of_apply, Equiv.symm_apply_apply, RingEquiv.symm_apply_apply]

/-- The uniform distribution over `n × m` binary matrices is `(n * m, 0)`-circuit-sampleable via
identity input wiring. -/
theorem isCircuitSampleableMatrixDist_uniform (n m : ℕ) :
    IsCircuitSampleableMatrixDist
      (PMF.uniformOfFintype (Matrix (Fin n) (Fin m) (ZMod 2))) (n * m) 0 := by
  refine ⟨fun ω ↦ ω ∘ id, (Cslib.Circuits.complexity_wiring id).le, ?_⟩
  exact (PMF.uniformOfFintype_map_equiv (bitsToMatEquiv n m)).symm

/-- Seed-length sharpness: with `r = 0` random bits, no circuit of any gate size `s` can sample the
uniform distribution on `1 × 1` binary matrices. -/
theorem not_isCircuitSampleableMatrixDist_uniform_zero_bits (s : ℕ) :
    ¬ IsCircuitSampleableMatrixDist
        (PMF.uniformOfFintype (Matrix (Fin 1) (Fin 1) (ZMod 2))) 0 s := by
  rintro ⟨f, -, hmap⟩
  let g : (Fin 0 → Bool) → Matrix (Fin 1) (Fin 1) (ZMod 2) :=
    fun ω ↦ Matrix.of fun i j ↦ Cslib.BitString.bitEquiv.symm (f ω (finProdFinEquiv (i, j)))
  let A₀ : Matrix (Fin 1) (Fin 1) (ZMod 2) := g Fin.elim0
  let A₁ : Matrix (Fin 1) (Fin 1) (ZMod 2) := Matrix.of fun _ _ ↦ A₀ 0 0 + 1
  have hne : A₁ ≠ A₀ := by
    intro heq
    have h00 := congrFun (congrFun heq 0) 0
    simp only [A₁, Matrix.of_apply, add_eq_left] at h00
    exact one_ne_zero h00
  have happ := congrArg (fun M : PMF (Matrix (Fin 1) (Fin 1) (ZMod 2)) ↦ M A₁) hmap
  simp only [PMF.uniformOfFintype_apply, PMF.map_apply] at happ
  rw [tsum_fintype] at happ
  have huniq : ∀ ω : Fin 0 → Bool, ω = Fin.elim0 := fun ω ↦ Subsingleton.elim _ _
  have hzero :
      (∑ a : Fin 0 → Bool,
        if A₁ = g a then (Fintype.card (Fin 0 → Bool) : ℝ≥0∞)⁻¹ else 0) = 0 := by
    refine Finset.sum_eq_zero fun a _ ↦ ?_
    rw [huniq a]
    exact ite_eq_right_iff.mpr fun h ↦ absurd h hne
  rw [hzero] at happ
  have hcard : (Fintype.card (Matrix (Fin 1) (Fin 1) (ZMod 2)) : ℝ≥0∞) = 2 := by
    change (Fintype.card (Fin 1 → Fin 1 → ZMod 2) : ℝ≥0∞) = 2
    simp [ZMod.card]
  rw [hcard] at happ
  exact absurd happ (by norm_num)

/-! ### Random Parity-Check and Random Generator Gilbert–Varshamov Bounds -/

private lemma card_row_orth_eq {F : Type*} [Field F] [Fintype F] [DecidableEq F] {m : ℕ}
    {x : Fin m → F} (hx : x ≠ 0) :
    (Finset.univ.filter fun row : Fin m → F ↦ dotProduct row x = 0).card * Fintype.card F =
      Fintype.card F ^ m := by
  have ⟨j₀, hj₀⟩ : ∃ j₀ : Fin m, x j₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hx (funext hall)
  let e : (Fin m → F) ≃ ({y : Fin m → F // dotProduct y x = 0} × F) :=
    { toFun := fun row ↦
        let d := dotProduct row x
        (⟨Function.update row j₀ (row j₀ - d / x j₀), by
          have hfull : row j₀ * x j₀ + ∑ j ∈ Finset.univ.erase j₀, row j * x j = d :=
            Finset.add_sum_erase Finset.univ (fun j ↦ row j * x j) (Finset.mem_univ j₀)
          simp only [dotProduct]
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀), Function.update_self]
          have herase :
              ∑ j ∈ Finset.univ.erase j₀,
                Function.update row j₀ (row j₀ - d / x j₀) j * x j =
              ∑ j ∈ Finset.univ.erase j₀, row j * x j :=
            Finset.sum_congr rfl fun j hj ↦ by
              rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
          rw [herase, sub_mul, div_mul_cancel₀ _ hj₀, sub_add_eq_add_sub, hfull, sub_self]⟩,
        d)
      invFun := fun p ↦ Function.update p.1.1 j₀ (p.1.1 j₀ + p.2 / x j₀)
      left_inv := fun row ↦ by
        ext j
        by_cases hj : j = j₀
        · subst hj
          simp
        · simp [hj]
      right_inv := fun ⟨⟨y, hy⟩, c⟩ ↦ by
        have hdot : dotProduct (Function.update y j₀ (y j₀ + c / x j₀)) x = c := by
          have hy' : y j₀ * x j₀ + ∑ i ∈ Finset.univ.erase j₀, y i * x i = 0 :=
            (Finset.add_sum_erase Finset.univ (fun i ↦ y i * x i) (Finset.mem_univ j₀)).trans hy
          simp only [dotProduct]
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀), Function.update_self]
          have herase :
              ∑ i ∈ Finset.univ.erase j₀,
                Function.update y j₀ (y j₀ + c / x j₀) i * x i =
              ∑ i ∈ Finset.univ.erase j₀, y i * x i :=
            Finset.sum_congr rfl fun i hi ↦ by
              rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
          rw [herase, add_mul, div_mul_cancel₀ _ hj₀, add_right_comm, hy', zero_add]
        apply Prod.ext
        · apply Subtype.ext
          ext j
          by_cases hj : j = j₀
          · subst hj; simp [hdot]
          · simp [hj]
        · exact hdot }
  have hcard := Fintype.card_congr e
  simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_prod] at hcard
  rw [Fintype.card_subtype] at hcard
  exact hcard.symm

private lemma prob_uniform_matrix_mulVec_eq_zero {F : Type*} [Field F] [Fintype F]
    {n m : ℕ} {x : Fin m → F} (hx : x ≠ 0) :
    ((PMF.uniformOfFintype (Matrix (Fin n) (Fin m) F)).toOuterMeasure
      {H | H *ᵥ x = 0}).toReal = (Fintype.card F : ℝ) ^ (-(n : ℝ)) := by
  classical
  set q := Fintype.card F
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr Fintype.card_pos
  let rowOrth : Finset (Fin m → F) := Finset.univ.filter fun row : Fin m → F ↦ dotProduct row x = 0
  have hrow := card_row_orth_eq hx
  have hrowR : (rowOrth.card : ℝ) = (q : ℝ) ^ m / (q : ℝ) := by
    apply eq_div_of_mul_eq hq_pos.ne'
    exact_mod_cast hrow
  let matOrth : Finset (Matrix (Fin n) (Fin m) F) :=
    Finset.univ.filter fun H : Matrix (Fin n) (Fin m) F ↦ H *ᵥ x = 0
  have hmat_card : matOrth.card = rowOrth.card ^ n := by
    let emb : {H : Matrix (Fin n) (Fin m) F // H ∈ matOrth} ≃ (Fin n → {r // r ∈ rowOrth}) :=
      { toFun := fun ⟨H, hH⟩ i ↦
          ⟨H i, by
            rw [Finset.mem_filter] at hH ⊢
            exact ⟨Finset.mem_univ _, congrFun hH.2 i⟩⟩
        invFun := fun f ↦
          ⟨Matrix.of fun i j ↦ (f i).1 j, by
            rw [Finset.mem_filter]
            refine ⟨Finset.mem_univ _, funext fun i ↦ ?_⟩
            have hi := (f i).2
            rw [Finset.mem_filter] at hi
            exact hi.2⟩
        left_inv := fun ⟨H, _⟩ ↦ by ext i j; rfl
        right_inv := fun f ↦ by ext i j; rfl }
    have hc := Fintype.card_congr emb
    simpa [Fintype.card_coe] using hc
  rw [PMF.toOuterMeasure_apply_fintype]
  have hsum :
      (∑ H : Matrix (Fin n) (Fin m) F,
        ({H | H *ᵥ x = 0} : Set (Matrix (Fin n) (Fin m) F)).indicator
          (PMF.uniformOfFintype (Matrix (Fin n) (Fin m) F)) H) =
      (matOrth.card : ℝ≥0∞) * (Fintype.card (Matrix (Fin n) (Fin m) F) : ℝ≥0∞)⁻¹ := by
    simp only [Set.indicator_apply, Set.mem_ofPred, PMF.uniformOfFintype_apply, ← Finset.sum_filter]
    change (∑ _H ∈ matOrth, (Fintype.card (Matrix (Fin n) (Fin m) F) : ℝ≥0∞)⁻¹) = _
    rw [Finset.sum_const, nsmul_eq_mul]
  rw [hsum, ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_inv, ENNReal.toReal_natCast]
  have htot : (Fintype.card (Matrix (Fin n) (Fin m) F) : ℝ) = ((q : ℝ) ^ m) ^ n := by
    change (Fintype.card (Fin n → Fin m → F) : ℝ) = ((q : ℝ) ^ m) ^ n
    simp [q]
  rw [htot, hmat_card, Nat.cast_pow, hrowR, div_pow]
  have hqm_pos : (0 : ℝ) < ((q : ℝ) ^ m) ^ n := by positivity
  field_simp [hq_pos.ne', hqm_pos.ne']
  rw [Real.rpow_neg hq_pos.le, Real.rpow_natCast, mul_inv_cancel₀ (pow_ne_zero n hq_pos.ne')]

/-- **Random Parity-Check Gilbert–Varshamov Bound**: over any finite field $F$ of size $q = |F|$,
for $0 < \delta \le 1 - q^{-1}$, $\varepsilon \in \mathbb{R}$, and $\ell \ge (H_q(\delta) +
\varepsilon) m$, a uniformly random parity-check matrix $H \in F^{\ell \times m}$ fails to have
dual distance at least $\lceil \delta m \rceil$ with probability at most $q^{-\varepsilon m}$. -/
theorem prob_random_parityCheck_not_hasDualDistanceAtLeast_le
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] {ℓ m : ℕ} {δ ε : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 - (Fintype.card F : ℝ)⁻¹)
    (hℓ : (Real.qaryEntropyBase (Fintype.card F) δ + ε) * (m : ℝ) ≤ (ℓ : ℝ)) :
    ((PMF.uniformOfFintype (Matrix (Fin ℓ) (Fin m) F)).toOuterMeasure
      {H | ¬ HasDualDistanceAtLeast H ⌈δ * (m : ℝ)⌉₊}).toReal ≤
      (Fintype.card F : ℝ) ^ (-ε * (m : ℝ)) := by
  set q := Fintype.card F
  have hq2 : 2 ≤ q := Fintype.one_lt_card
  have hq_ge1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (by omega : 1 ≤ q)
  have hq_pos : (0 : ℝ) < (q : ℝ) := by positivity
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp only [Nat.cast_zero, mul_zero, Real.rpow_zero]
    have hceil0 : ⌈(0 : ℝ)⌉₊ = 0 := Nat.ceil_zero
    have hempty :
        ({H : Matrix (Fin ℓ) (Fin 0) F | ¬ HasDualDistanceAtLeast H 0} : Set _) = ∅ := by
      ext H
      simp
    rw [hceil0, hempty, measure_empty, ENNReal.toReal_zero]
    exact zero_le_one
  · set d := ⌈δ * (m : ℝ)⌉₊
    have hd1 : 1 ≤ d := Nat.succ_le_of_lt (Nat.ceil_pos.mpr (mul_pos hδ0 (Nat.cast_pos.mpr hm)))
    let B : Finset (Fin m → F) :=
      (TauCeti.hammingBall (0 : Fin m → F) (d - 1)).erase 0
    have hsub :
        ({H : Matrix (Fin ℓ) (Fin m) F | ¬ HasDualDistanceAtLeast H d} : Set _) ⊆
          ⋃ x ∈ B, {H : Matrix (Fin ℓ) (Fin m) F | H *ᵥ x = 0} := by
      intro H hH
      simp only [Set.mem_ofPred, hasDualDistanceAtLeast_iff, not_forall, not_le] at hH
      obtain ⟨x, hx0, hHx, hwt⟩ := hH
      refine Set.mem_iUnion₂.mpr ⟨x, ?_, hHx⟩
      refine Finset.mem_erase.mpr ⟨hx0, ?_⟩
      rw [TauCeti.mem_hammingBall, hammingDist_zero_left]
      omega
    let μ := (PMF.uniformOfFintype (Matrix (Fin ℓ) (Fin m) F)).toOuterMeasure
    have hunion :
        μ {H | ¬ HasDualDistanceAtLeast H d} ≤ ∑ x ∈ B, μ {H | H *ᵥ x = 0} :=
      (measure_mono hsub).trans (measure_biUnion_finset_le B _)
    have hfin : (∑ x ∈ B, μ {H | H *ᵥ x = 0}) ≠ ⊤ :=
      ENNReal.sum_ne_top.mpr fun _ _ ↦ PMF.toOuterMeasure_ne_top _ _
    have htoReal :
        (μ {H | ¬ HasDualDistanceAtLeast H d}).toReal ≤
          ∑ x ∈ B, (μ {H | H *ᵥ x = 0}).toReal := by
      exact (ENNReal.toReal_mono hfin hunion).trans_eq
        (ENNReal.toReal_sum fun _ _ ↦ PMF.toOuterMeasure_ne_top _ _)
    have hterm :
        ∀ x ∈ B, (μ {H | H *ᵥ x = 0}).toReal = (q : ℝ) ^ (-(ℓ : ℝ)) := fun x hx ↦
      prob_uniform_matrix_mulVec_eq_zero (Finset.ne_of_mem_erase hx)
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul] at htoReal
    have hB_le : (B.card : ℝ) ≤ (TauCeti.hammingBallVolume q m (d - 1) : ℝ) := by
      have hcard_ball :
          (TauCeti.hammingBall (0 : Fin m → F) (d - 1)).card =
            TauCeti.hammingBallVolume q m (d - 1) :=
        (TauCeti.card_hammingBall (0 : Fin m → F) (d - 1)).trans (by rw [Fintype.card_fin])
      have herase : B.card ≤ (TauCeti.hammingBall (0 : Fin m → F) (d - 1)).card :=
        Finset.card_erase_le
      exact_mod_cast herase.trans_eq hcard_ball
    have hd_sub : ((d - 1 : ℕ) : ℝ) ≤ δ * (m : ℝ) := by
      rw [Nat.cast_sub hd1, Nat.cast_one]
      linarith [Nat.ceil_lt_add_one (mul_pos hδ0 (Nat.cast_pos.mpr hm)).le]
    have hvol :
        (TauCeti.hammingBallVolume q m (d - 1) : ℝ) ≤
          (q : ℝ) ^ ((m : ℝ) * Real.qaryEntropyBase q δ) :=
      Coding.hammingBallVolume_le_rpow_qaryEntropyBase_of_le hq2 hδ0.le hδ1 hd_sub
    calc
      (μ {H | ¬ HasDualDistanceAtLeast H d}).toReal
          ≤ (B.card : ℝ) * (q : ℝ) ^ (-(ℓ : ℝ)) := htoReal
      _ ≤ (q : ℝ) ^ ((m : ℝ) * Real.qaryEntropyBase q δ) * (q : ℝ) ^ (-(ℓ : ℝ)) :=
          mul_le_mul_of_nonneg_right (hB_le.trans hvol) (Real.rpow_nonneg hq_pos.le _)
      _ = (q : ℝ) ^ ((m : ℝ) * Real.qaryEntropyBase q δ - (ℓ : ℝ)) := by
          rw [← Real.rpow_add hq_pos, sub_eq_add_neg]
      _ ≤ (q : ℝ) ^ (-ε * (m : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le hq_ge1 (by linarith)

private lemma prob_uniform_vecMul_mem_set {F : Type*} [Field F] [Fintype F]
    {k n : ℕ} {u : Fin k → F} (hu : u ≠ 0) (S : Finset (Fin n → F)) :
    ((PMF.uniformOfFintype (Matrix (Fin k) (Fin n) F)).toOuterMeasure
      {G | u ᵥ* G ∈ S}).toReal = (S.card : ℝ) * (Fintype.card F : ℝ) ^ (-(n : ℝ)) := by
  classical
  have ⟨i₀, hi₀⟩ : ∃ i₀ : Fin k, u i₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hu (funext hall)
  set q := Fintype.card F
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  let Rest := {i : Fin k // i ≠ i₀} → Fin n → F
  let φ : Matrix (Fin k) (Fin n) F ≃ ((Fin n → F) × Rest) :=
    { toFun := fun G ↦ (u ᵥ* G, fun i j ↦ G i.1 j)
      invFun := fun p ↦
        Matrix.of fun i j ↦
          if h : i = i₀ then
            (p.1 j - ∑ r : {r : Fin k // r ≠ i₀}, u r.1 * p.2 r j) / u i₀
          else p.2 ⟨i, h⟩ j
      left_inv := fun G ↦ by
        ext i j
        simp only [Matrix.of_apply]
        split_ifs with h
        · subst h
          have hsum :
              (u ᵥ* G) j = u i * G i j + ∑ r : {r : Fin k // r ≠ i}, u r.1 * G r.1 j := by
            simp only [Matrix.vecMul, dotProduct]
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
            congr 1
            exact Finset.sum_bij (fun (r : Fin k) hr ↦ (⟨r,
              Finset.ne_of_mem_erase hr⟩ : {r : Fin k // r ≠ i}))
              (fun _ _ ↦ Finset.mem_univ _)
              (fun _ _ _ _ h ↦ congrArg Subtype.val h)
              (fun r _ ↦ ⟨r.1, Finset.mem_erase.mpr ⟨r.2, Finset.mem_univ _⟩, rfl⟩)
              (fun _ _ ↦ rfl)
          rw [hsum, add_sub_cancel_right, mul_div_cancel_left₀ _ hi₀]
        · rfl
      right_inv := fun ⟨y, rest⟩ ↦ by
        apply Prod.ext
        · ext j
          simp only [Matrix.vecMul, dotProduct, Matrix.of_apply]
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
          simp only [↓reduceDIte, mul_div_cancel₀ _ hi₀]
          have herase :
              (∑ i ∈ Finset.univ.erase i₀,
                u i * (if h : i = i₀ then
                    (y j - ∑ r : {r : Fin k // r ≠ i₀}, u r.1 * rest r j) / u i₀
                  else rest ⟨i, h⟩ j)) =
              ∑ r : {r : Fin k // r ≠ i₀}, u r.1 * rest r j :=
            Finset.sum_bij
              (fun (r : Fin k) hr ↦ (⟨r, Finset.ne_of_mem_erase hr⟩ : {r : Fin k // r ≠ i₀}))
              (fun _ _ ↦ Finset.mem_univ _)
              (fun _ _ _ _ h ↦ congrArg Subtype.val h)
              (fun r _ ↦ ⟨r.1, Finset.mem_erase.mpr ⟨r.2, Finset.mem_univ _⟩, rfl⟩)
              (fun r hr ↦ by simp [Finset.ne_of_mem_erase hr])
          rw [herase, sub_add_cancel]
        · ext i j
          simp [i.2] }
  let hit : Finset (Matrix (Fin k) (Fin n) F) :=
    Finset.univ.filter fun G : Matrix (Fin k) (Fin n) F ↦ u ᵥ* G ∈ S
  have hcard_hit : hit.card = S.card * Fintype.card Rest := by
    let eHit : {G // G ∈ hit} ≃ ({y // y ∈ S} × Rest) :=
      { toFun := fun ⟨G, hG⟩ ↦
          (⟨(φ G).1, (Finset.mem_filter.mp hG).2⟩, (φ G).2)
        invFun := fun ⟨⟨y, hy⟩, rest⟩ ↦
          ⟨φ.symm (y, rest), by
            rw [Finset.mem_filter]
            refine ⟨Finset.mem_univ _, ?_⟩
            have h1 : (φ (φ.symm (y, rest))).1 = y :=
              congrArg Prod.fst (φ.apply_symm_apply (y, rest))
            have h2 : u ᵥ* φ.symm (y, rest) = y := h1
            rw [h2]; exact hy⟩
        left_inv := fun ⟨G, _⟩ ↦ Subtype.ext (φ.symm_apply_apply G)
        right_inv := fun p ↦ by
          rcases p with ⟨⟨y, _⟩, rest⟩
          dsimp only
          have h := φ.apply_symm_apply (y, rest)
          have h1 : (φ (φ.symm (y, rest))).1 = y := congrArg Prod.fst h
          have h2 : (φ (φ.symm (y, rest))).2 = rest := congrArg Prod.snd h
          exact Prod.ext (Subtype.ext h1) h2 }
    simpa [Fintype.card_coe, Fintype.card_prod] using Fintype.card_congr eHit
  have hcard_tot : Fintype.card (Matrix (Fin k) (Fin n) F) = q ^ n * Fintype.card Rest := by
    have h := Fintype.card_congr φ
    simpa [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, q] using h
  rw [PMF.toOuterMeasure_apply_fintype]
  have hsum :
      (∑ G : Matrix (Fin k) (Fin n) F,
        ({G | u ᵥ* G ∈ S} : Set (Matrix (Fin k) (Fin n) F)).indicator
          (PMF.uniformOfFintype (Matrix (Fin k) (Fin n) F)) G) =
      (hit.card : ℝ≥0∞) * (Fintype.card (Matrix (Fin k) (Fin n) F) : ℝ≥0∞)⁻¹ := by
    simp only [Set.indicator_apply, Set.mem_ofPred, PMF.uniformOfFintype_apply, ← Finset.sum_filter]
    change (∑ _G ∈ hit, (Fintype.card (Matrix (Fin k) (Fin n) F) : ℝ≥0∞)⁻¹) = _
    rw [Finset.sum_const, nsmul_eq_mul]
  rw [hsum, ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    hcard_hit, hcard_tot]
  push_cast
  have hrest_pos : (0 : ℝ) < (Fintype.card Rest : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hqn_pos : (0 : ℝ) < (q : ℝ) ^ n := by positivity
  rw [Real.rpow_neg hq_pos.le, Real.rpow_natCast]
  field_simp [hrest_pos.ne', hqn_pos.ne']

/-- **Random Generator Gilbert–Varshamov Bound**: over any finite field $F$ of size $q = |F|$, for
$0 \le \delta \le 1 - q^{-1}$, $\varepsilon \in \mathbb{R}$, and
$k \le (1 - H_q(\delta) - \varepsilon) n$, a uniformly random generator matrix
$G \in F^{k \times n}$ has some nonzero message $u \in F^k \setminus \{0\}$ with
$\mathrm{wt}(u G) < \delta n$ with probability at most $q^{-\varepsilon n}$ (so with probability at
least $1 - q^{-\varepsilon n}$, encoding $u \mapsto u G$ is injective and generates a
$k$-dimensional
linear code of minimum distance at least $\lceil \delta n \rceil$). -/
theorem prob_random_generator_minWeight_lt_le
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] {k n : ℕ} {δ ε : ℝ}
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1 - (Fintype.card F : ℝ)⁻¹)
    (hk : (k : ℝ) ≤ (1 - Real.qaryEntropyBase (Fintype.card F) δ - ε) * (n : ℝ)) :
    ((PMF.uniformOfFintype (Matrix (Fin k) (Fin n) F)).toOuterMeasure
      {G | ∃ u : Fin k → F, u ≠ 0 ∧ (hammingNorm (u ᵥ* G) : ℝ) < δ * (n : ℝ)}).toReal ≤
      (Fintype.card F : ℝ) ^ (-ε * (n : ℝ)) := by
  set q := Fintype.card F
  have hq2 : 2 ≤ q := Fintype.one_lt_card
  have hq_ge1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (by omega : 1 ≤ q)
  have hq_pos : (0 : ℝ) < (q : ℝ) := by positivity
  rcases hδ0.eq_or_lt with rfl | hδ_pos
  · have hempty :
        ({G : Matrix (Fin k) (Fin n) F |
          ∃ u : Fin k → F, u ≠ 0 ∧ (hammingNorm (u ᵥ* G) : ℝ) < 0 * (n : ℝ)} : Set _) = ∅ := by
      ext G
      simp only [zero_mul, Set.mem_ofPred, Set.mem_empty_iff_false, iff_false, not_exists,
        not_and, not_lt]
      intro _ _
      exact Nat.cast_nonneg _
    rw [hempty, measure_empty, ENNReal.toReal_zero]
    exact Real.rpow_nonneg hq_pos.le _
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hempty :
        ({G : Matrix (Fin k) (Fin 0) F |
          ∃ u : Fin k → F, u ≠ 0 ∧ (hammingNorm (u ᵥ* G) : ℝ) < δ * (0 : ℕ)} : Set _) = ∅ := by
      ext G
      simp only [Nat.cast_zero, mul_zero, Set.mem_ofPred, Set.mem_empty_iff_false, iff_false,
        not_exists, not_and, not_lt]
      intro _ _
      exact Nat.cast_nonneg _
    rw [hempty, measure_empty, ENNReal.toReal_zero, Nat.cast_zero, mul_zero, Real.rpow_zero]
    exact zero_le_one
  · set d := ⌈δ * (n : ℝ)⌉₊
    have hd1 : 1 ≤ d := Nat.succ_le_of_lt (Nat.ceil_pos.mpr (mul_pos hδ_pos (Nat.cast_pos.mpr hn)))
    let S : Finset (Fin n → F) := TauCeti.hammingBall (0 : Fin n → F) (d - 1)
    let U : Finset (Fin k → F) := Finset.univ.erase 0
    have hsub :
        ({G : Matrix (Fin k) (Fin n) F |
          ∃ u : Fin k → F, u ≠ 0 ∧ (hammingNorm (u ᵥ* G) : ℝ) < δ * (n : ℝ)} : Set _) ⊆
          ⋃ u ∈ U, {G : Matrix (Fin k) (Fin n) F | u ᵥ* G ∈ S} := by
      intro G ⟨u, hu0, hwt⟩
      refine Set.mem_iUnion₂.mpr ⟨u, Finset.mem_erase.mpr ⟨hu0, Finset.mem_univ _⟩, ?_⟩
      change u ᵥ* G ∈ S
      rw [TauCeti.mem_hammingBall, hammingDist_zero_left]
      have hlt : hammingNorm (u ᵥ* G) < d := Nat.lt_ceil.mpr hwt
      omega
    let μ := (PMF.uniformOfFintype (Matrix (Fin k) (Fin n) F)).toOuterMeasure
    have hunion :
        μ {G | ∃ u : Fin k → F, u ≠ 0 ∧ (hammingNorm (u ᵥ* G) : ℝ) < δ * (n : ℝ)} ≤
          ∑ u ∈ U, μ {G | u ᵥ* G ∈ S} :=
      (measure_mono hsub).trans (measure_biUnion_finset_le U _)
    have hfin : (∑ u ∈ U, μ {G | u ᵥ* G ∈ S}) ≠ ⊤ :=
      ENNReal.sum_ne_top.mpr fun _ _ ↦ PMF.toOuterMeasure_ne_top _ _
    have htoReal :
        (μ {G | ∃ u : Fin k → F, u ≠ 0 ∧ (hammingNorm (u ᵥ* G) : ℝ) < δ * (n : ℝ)}).toReal ≤
          ∑ u ∈ U, (μ {G | u ᵥ* G ∈ S}).toReal :=
      (ENNReal.toReal_mono hfin hunion).trans_eq
        (ENNReal.toReal_sum fun _ _ ↦ PMF.toOuterMeasure_ne_top _ _)
    have hterm :
        ∀ u ∈ U, (μ {G | u ᵥ* G ∈ S}).toReal = (S.card : ℝ) * (q : ℝ) ^ (-(n : ℝ)) :=
      fun u hu ↦ prob_uniform_vecMul_mem_set (Finset.ne_of_mem_erase hu) S
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul] at htoReal
    have hU_le : (U.card : ℝ) ≤ (q : ℝ) ^ (k : ℝ) := by
      rw [Real.rpow_natCast]
      have hle : U.card ≤ Fintype.card (Fin k → F) := Finset.card_le_univ U
      simpa [Fintype.card_fun, Fintype.card_fin, q] using (Nat.cast_le (α := ℝ)).mpr hle
    have hd_sub : ((d - 1 : ℕ) : ℝ) ≤ δ * (n : ℝ) := by
      rw [Nat.cast_sub hd1, Nat.cast_one]
      linarith [Nat.ceil_lt_add_one (mul_pos hδ_pos (Nat.cast_pos.mpr hn)).le]
    have hS_le : (S.card : ℝ) ≤ (q : ℝ) ^ ((n : ℝ) * Real.qaryEntropyBase q δ) := by
      have hcard_S : S.card = TauCeti.hammingBallVolume q n (d - 1) :=
        (TauCeti.card_hammingBall (0 : Fin n → F) (d - 1)).trans (by rw [Fintype.card_fin])
      rw [hcard_S]
      exact Coding.hammingBallVolume_le_rpow_qaryEntropyBase_of_le hq2 hδ_pos.le hδ1 hd_sub
    calc
      (μ {G | ∃ u : Fin k → F, u ≠ 0 ∧ (hammingNorm (u ᵥ* G) : ℝ) < δ * (n : ℝ)}).toReal
          ≤ (U.card : ℝ) * ((S.card : ℝ) * (q : ℝ) ^ (-(n : ℝ))) := htoReal
      _ ≤ (q : ℝ) ^ (k : ℝ) *
            ((q : ℝ) ^ ((n : ℝ) * Real.qaryEntropyBase q δ) * (q : ℝ) ^ (-(n : ℝ))) := by
          refine mul_le_mul hU_le ?_ (by positivity) (by positivity)
          exact mul_le_mul_of_nonneg_right hS_le (Real.rpow_nonneg hq_pos.le _)
      _ = (q : ℝ) ^ ((k : ℝ) + (n : ℝ) * Real.qaryEntropyBase q δ - (n : ℝ)) := by
          rw [← Real.rpow_add hq_pos, ← Real.rpow_add hq_pos]
          congr 1
          ring
      _ ≤ (q : ℝ) ^ (-ε * (n : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le hq_ge1 (by linarith)

end PaperLib.InformationTheory
