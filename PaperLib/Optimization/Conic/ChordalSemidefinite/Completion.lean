module

public import PaperLib.Combinatorics.SimpleGraph.Chordal.JunctionTree
public import PaperLib.Optimization.Conic.ChordalSemidefinite.Defs
public import TauCeti.LinearAlgebra.Matrix.PosSemidef

import PaperLib.Combinatorics.SimpleGraph.Chordal.Elimination
import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.LinearAlgebra.Matrix.SchurComplement

/-!
# Clique Selectors, Generalized Three-Block Completion, Agler Decomposition, and Grone Completion

Clique extraction/inflation operators, generalized Moore–Penrose three-block PSD completion, and
the fundamental chordal semidefinite decomposition and completion theorems over `ℝ` and `ℂ`
(`[RCLike 𝕜]`) under standard Lean axioms:

1. **Clique selectors, extraction, and inflation**: `PaperLib.Matrix.cliqueSelector C R` ($P_C$),
   principal submatrix extraction `PaperLib.Matrix.extractClique C Q` ($P_C Q P_C^*$), zero-padded
   clique inflation `PaperLib.Matrix.inflateClique C Q_C` ($P_C^* Q_C P_C$), sub-clique embedding
   `PaperLib.Matrix.restrictClique`, trace adjunction
   `PaperLib.Matrix.hermTraceInner_inflateClique_left`,
   PSD equivalence `posSemidef_inflateClique_iff`, and sparsity preservation
   `hasGraphSparsity_inflateClique`.
2. **Generalized three-block PSD completion**: `PaperLib.Matrix.posSemidef_threeBlock_completion`,
   completing two overlapping PSD block matrices `(A, B; B*, D)` and `(D, C; C*, F)` with
   potentially singular overlap `D` via `X = B D⁺ C` using the continuous functional calculus
   pseudoinverse `cfc (fun x ↦ x⁻¹) D`.
3. **Agler–Helton–McCullough–Rodman theorem**:
   `PaperLib.Matrix.posSemidef_and_hasGraphSparsity_iff_exists_sum_inflateClique` characterizing
   `G`-sparse PSD matrices on a finite chordal graph `G` as sums of clique-supported PSD matrices
   over `G.maximalCliquesFinset`.
4. **Grone–Johnson–Sá–Wolkowicz theorem**:
   `PaperLib.Matrix.isPsdCompletable_iff_forall_maximalCliques_posSemidef` characterizing `G`-PSD
   completable matrices on a finite chordal graph `G` via PSDness of all maximal-clique principal
   submatrices `extractClique C Q`.
5. **Dual-cone characterization**:
   `PaperLib.Matrix.isPsdCompletable_iff_forall_hasGraphSparsity_posSemidef_hermTraceInner_nonneg`
   and `hasGraphSparsity_and_posSemidef_iff_forall_isPsdCompletable_hermTraceInner_nonneg`.

## Main definitions

- `PaperLib.Matrix.cliqueSelector`, `PaperLib.Matrix.extractClique`,
  `PaperLib.Matrix.inflateClique`, `PaperLib.Matrix.restrictClique`.

## Main results

- `PaperLib.Matrix.cliqueSelector_mul_mul_conjTranspose`,
  `PaperLib.Matrix.conjTranspose_cliqueSelector_mul_mul`,
  `PaperLib.Matrix.extractClique_inflateClique`, `PaperLib.Matrix.posSemidef_inflateClique_iff`,
  `PaperLib.Matrix.hasGraphSparsity_inflateClique`,
  `PaperLib.Matrix.hermTraceInner_inflateClique_left`.
- `PaperLib.Matrix.posSemidef_threeBlock_completion`.
- `PaperLib.Matrix.posSemidef_and_hasGraphSparsity_iff_exists_sum_inflateClique`.
- `PaperLib.Matrix.isPsdCompletable_iff_forall_maximalCliques_posSemidef`.
- `PaperLib.Matrix.isPsdCompletable_iff_forall_hasGraphSparsity_posSemidef_hermTraceInner_nonneg`,
`PaperLib.Matrix.hasGraphSparsity_and_posSemidef_iff_forall_isPsdCompletable_hermTraceInner_nonneg`.

## References

- R. Grone, C. R. Johnson, E. M. Sá, and H. Wolkowicz, *Positive definite completions of partial
  Hermitian matrices*, Linear Algebra Appl. 58 (1984), 109–124,
  `doi:10.1016/0024-3795(84)90207-6`.
- J. Agler, J. W. Helton, S. McCullough, and L. Rodman, *Positive semidefinite matrices with a
  given sparsity pattern*, Linear Algebra Appl. 107 (1988), 101–149,
  `doi:10.1016/0024-3795(88)90240-6`.
- M. Fukuda, M. Kojima, K. Murota, and K. Nakata, *Exploiting Sparsity in Semidefinite
  Programming via Matrix Completion I: General Framework*, SIAM J. Optim. 11 (2001), 647–674,
  `doi:10.1137/s1052623400366218`.
- L. Vandenberghe and M. S. Andersen, *Chordal Graphs and Semidefinite Optimization*, Foundations
  and Trends in Optimization, Now Publishers (2015), `doi:10.1561/9781680830392`.
-/

public section

open scoped Matrix ComplexConjugate ComplexOrder

namespace PaperLib.Matrix

open _root_.Matrix

section CliqueOperators

variable {V R : Type*}

/-- Clique selector matrix `P_C : Matrix C V R` with `(P_C)_{c, v} = 1` if `c.1 = v` and `0`
otherwise. -/
@[expose]
noncomputable def cliqueSelector (C : Finset V) (R : Type*) [Zero R] [One R] : Matrix C V R := by
  classical exact Matrix.of fun c v ↦ if c.1 = v then 1 else 0

/-- Definitional formula for `PaperLib.Matrix.cliqueSelector`. -/
theorem cliqueSelector_def (C : Finset V) (R : Type*) [Zero R] [One R] :
    cliqueSelector C R = by classical exact Matrix.of fun c v ↦ if c.1 = v then 1 else 0 := rfl

/-- Entrywise formula for `PaperLib.Matrix.cliqueSelector`. -/
@[simp, grind =] theorem cliqueSelector_apply (C : Finset V) (R : Type*) [Zero R] [One R]
    [DecidableEq V] (c : C) (v : V) :
    cliqueSelector C R c v = if c.1 = v then 1 else 0 := by
  classical
  simp only [cliqueSelector_def, of_apply]
  split_ifs <;> rfl

/-- Principal submatrix extraction `E_C(Q) = P_C Q P_C^* : Matrix C C R`. -/
@[expose]
def extractClique (C : Finset V) (Q : Matrix V V R) : Matrix C C R :=
  Q.submatrix Subtype.val Subtype.val

/-- Definitional formula for `PaperLib.Matrix.extractClique`. -/
theorem extractClique_def (C : Finset V) (Q : Matrix V V R) :
    extractClique C Q = Q.submatrix Subtype.val Subtype.val := rfl

@[simp, grind =] theorem extractClique_apply (C : Finset V) (Q : Matrix V V R) (i j : C) :
    extractClique C Q i j = Q i.1 j.1 := rfl

@[simp] theorem extractClique_zero (C : Finset V) [Zero R] :
    extractClique C (0 : Matrix V V R) = 0 := rfl

@[simp] theorem extractClique_add (C : Finset V) [Add R] (P Q : Matrix V V R) :
    extractClique C (P + Q) = extractClique C P + extractClique C Q := rfl

@[simp] theorem extractClique_sub (C : Finset V) [Sub R] (P Q : Matrix V V R) :
    extractClique C (P - Q) = extractClique C P - extractClique C Q := rfl

@[simp] theorem extractClique_smul {α : Type*} (C : Finset V) [SMul α R] (c : α)
    (Q : Matrix V V R) :
    extractClique C (c • Q) = c • extractClique C Q := rfl

@[simp] theorem extractClique_conjTranspose (C : Finset V) [Star R] (Q : Matrix V V R) :
    extractClique C Qᴴ = (extractClique C Q)ᴴ := rfl

/-- Principal submatrix extraction preserves Hermiticity. -/
theorem IsHermitian.extractClique (C : Finset V) [Star R] {Q : Matrix V V R}
    (hQ : Q.IsHermitian) : (extractClique C Q).IsHermitian :=
  hQ.submatrix Subtype.val

/-- Principal submatrix extraction preserves positive semidefiniteness. -/
theorem PosSemidef.extractClique (C : Finset V) [Ring R] [PartialOrder R] [StarRing R]
    {Q : Matrix V V R} (hQ : Q.PosSemidef) : (extractClique C Q).PosSemidef :=
  hQ.submatrix Subtype.val

/-- Zero-padded clique inflation `I_C(Q_C) = P_C^* Q_C P_C : Matrix V V R`. -/
@[expose]
noncomputable def inflateClique (C : Finset V) [Zero R] (Q_C : Matrix C C R) : Matrix V V R := by
  classical exact Matrix.of fun i j ↦
    if hi : i ∈ C then if hj : j ∈ C then Q_C ⟨i, hi⟩ ⟨j, hj⟩ else 0 else 0

/-- Definitional formula for `PaperLib.Matrix.inflateClique`. -/
theorem inflateClique_def (C : Finset V) [Zero R] (Q_C : Matrix C C R) :
    inflateClique C Q_C = by classical exact Matrix.of fun i j ↦
      if hi : i ∈ C then if hj : j ∈ C then Q_C ⟨i, hi⟩ ⟨j, hj⟩ else 0 else 0 := rfl

@[simp, grind =] theorem inflateClique_apply (C : Finset V) [Zero R] (Q_C : Matrix C C R)
    [DecidablePred (· ∈ C)] (i j : V) :
    inflateClique C Q_C i j =
      if hi : i ∈ C then if hj : j ∈ C then Q_C ⟨i, hi⟩ ⟨j, hj⟩ else 0 else 0 := by
  classical
  simp only [inflateClique_def, of_apply]
  split_ifs <;> rfl

theorem inflateClique_apply_of_mem {C : Finset V} [Zero R] (Q_C : Matrix C C R) {i j : V}
    (hi : i ∈ C) (hj : j ∈ C) :
    inflateClique C Q_C i j = Q_C ⟨i, hi⟩ ⟨j, hj⟩ := by
  classical simp [inflateClique_apply, hi, hj]

theorem inflateClique_apply_of_notMem_left {C : Finset V} [Zero R] (Q_C : Matrix C C R) {i : V}
    (hi : i ∉ C) (j : V) : inflateClique C Q_C i j = 0 := by
  classical simp [inflateClique_apply, hi]

theorem inflateClique_apply_of_notMem_right {C : Finset V} [Zero R] (Q_C : Matrix C C R) (i : V)
    {j : V} (hj : j ∉ C) : inflateClique C Q_C i j = 0 := by
  classical simp [inflateClique_apply, hj]

@[simp] theorem inflateClique_zero (C : Finset V) [Zero R] :
    inflateClique C (0 : Matrix C C R) = 0 := by
  classical
  ext i j
  by_cases hi : i ∈ C <;> by_cases hj : j ∈ C <;> simp [inflateClique_apply, hi, hj]

@[simp] theorem inflateClique_add (C : Finset V) [AddZeroClass R] (P Q : Matrix C C R) :
    inflateClique C (P + Q) = inflateClique C P + inflateClique C Q := by
  classical
  ext i j
  by_cases hi : i ∈ C <;> by_cases hj : j ∈ C <;> simp [inflateClique_apply, hi, hj]

@[simp] theorem inflateClique_sub (C : Finset V) [AddGroup R] (P Q : Matrix C C R) :
    inflateClique C (P - Q) = inflateClique C P - inflateClique C Q := by
  classical
  ext i j
  by_cases hi : i ∈ C <;> by_cases hj : j ∈ C <;> simp [inflateClique_apply, hi, hj]

@[simp] theorem inflateClique_smul {α : Type*} (C : Finset V) [Zero R] [SMulZeroClass α R]
    (c : α) (Q : Matrix C C R) :
    inflateClique C (c • Q) = c • inflateClique C Q := by
  classical
  ext i j
  by_cases hi : i ∈ C <;> by_cases hj : j ∈ C <;> simp [inflateClique_apply, hi, hj]

@[simp] theorem inflateClique_conjTranspose (C : Finset V) [AddMonoid R] [StarAddMonoid R]
    (Q : Matrix C C R) :
    inflateClique C Qᴴ = (inflateClique C Q)ᴴ := by
  classical
  ext i j
  by_cases hi : i ∈ C <;> by_cases hj : j ∈ C <;> simp [inflateClique_apply, hi, hj]

theorem inflateClique_sum {ι : Type*} (s : Finset ι) (C : Finset V) [AddCommMonoid R]
    (f : ι → Matrix C C R) :
    inflateClique C (∑ i ∈ s, f i) = ∑ i ∈ s, inflateClique C (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, inflateClique_add, ih]

/-- Clique inflation preserves Hermiticity. -/
theorem IsHermitian.inflateClique (C : Finset V) [AddMonoid R] [StarAddMonoid R]
    {Q : Matrix C C R} (hQ : Q.IsHermitian) : (inflateClique C Q).IsHermitian := by
  rw [IsHermitian, ← inflateClique_conjTranspose, hQ.eq]

@[simp] theorem extractClique_inflateClique (C : Finset V) [Zero R] (Q : Matrix C C R) :
    extractClique C (inflateClique C Q) = Q := by
  classical
  ext ⟨i, hi⟩ ⟨j, hj⟩
  simp [extractClique_apply, hi, hj]

/-- Selector identity `P_C Q P_C* = extractClique C Q`. -/
theorem cliqueSelector_mul_mul_conjTranspose [Fintype V] [NonAssocSemiring R] [StarRing R]
    (C : Finset V) (Q : Matrix V V R) :
    cliqueSelector C R * Q * (cliqueSelector C R)ᴴ = extractClique C Q := by
  classical
  ext i j
  simp only [Matrix.mul_apply, conjTranspose_apply, cliqueSelector_apply, extractClique_apply]
  have h1 : ∀ x, (∑ k : V, (if i.1 = k then (1 : R) else 0) * Q k x) = Q i.1 x := fun x ↦ by
    rw [Finset.sum_eq_single i.1]
    · simp
    · intro k _ hne; simp [Ne.symm hne]
    · intro hnot; exact (hnot (Finset.mem_univ _)).elim
  simp_rw [h1]
  rw [Finset.sum_eq_single j.1]
  · simp
  · intro x _ hne; simp [Ne.symm hne]
  · intro hnot; exact (hnot (Finset.mem_univ _)).elim

/-- Selector identity `P_C* Q_C P_C = inflateClique C Q_C`. -/
theorem conjTranspose_cliqueSelector_mul_mul [NonAssocSemiring R] [StarRing R]
    (C : Finset V) (Q_C : Matrix C C R) :
    (cliqueSelector C R)ᴴ * Q_C * cliqueSelector C R = inflateClique C Q_C := by
  classical
  ext i j
  simp only [Matrix.mul_apply, conjTranspose_apply, cliqueSelector_apply, inflateClique_apply]
  by_cases hi : i ∈ C <;> by_cases hj : j ∈ C
  · simp only [hi, hj, ↓reduceDIte]
    have h1 : ∀ b : C,
        (∑ a : C, star (if a.1 = i then (1 : R) else 0) * Q_C a b) = Q_C ⟨i, hi⟩ b := fun b ↦ by
      rw [Finset.sum_eq_single ⟨i, hi⟩]
      · simp
      · intro a _ hne
        have hne' : a.1 ≠ i := fun h ↦ hne (Subtype.ext h)
        simp [hne']
      · intro hnot; exact (hnot (Finset.mem_univ _)).elim
    simp_rw [h1]
    rw [Finset.sum_eq_single ⟨j, hj⟩]
    · simp
    · intro b _ hne
      have hne' : b.1 ≠ j := fun h ↦ hne (Subtype.ext h)
      simp [hne']
    · intro hnot; exact (hnot (Finset.mem_univ _)).elim
  · simp only [hi, hj, ↓reduceDIte]
    refine Finset.sum_eq_zero fun b _ ↦ ?_
    have hne : b.1 ≠ j := fun h ↦ hj (h ▸ b.2)
    simp [hne]
  · simp only [hi, ↓reduceDIte]
    refine Finset.sum_eq_zero fun b _ ↦ ?_
    have hzero : (∑ a : C, star (if a.1 = i then (1 : R) else 0) * Q_C a b) = 0 :=
      Finset.sum_eq_zero fun a _ ↦ by
        have hne : a.1 ≠ i := fun h ↦ hi (h ▸ a.2)
        simp [hne]
    rw [hzero, zero_mul]
  · simp only [hi, ↓reduceDIte]
    refine Finset.sum_eq_zero fun b _ ↦ ?_
    have hne : b.1 ≠ j := fun h ↦ hj (h ▸ b.2)
    simp [hne]

/-- Positive semidefiniteness of an inflated clique matrix is equivalent to positive
semidefiniteness of the underlying clique block. -/
theorem posSemidef_inflateClique_iff [Ring R] [PartialOrder R] [StarRing R] (C : Finset V)
    (Q_C : Matrix C C R) :
    (inflateClique C Q_C).PosSemidef ↔ Q_C.PosSemidef := by
  classical
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · simpa only [extractClique_inflateClique] using PosSemidef.extractClique C h
  · refine ⟨IsHermitian.inflateClique C h.isHermitian, fun x ↦ ?_⟩
    let y : C →₀ R :=
      { support := x.support.subtype (· ∈ C)
        toFun := fun c ↦ x c.1
        mem_support_toFun := fun c ↦ by simp }
    have hy := h.2 y
    have hsum :
        (y.sum fun i yi ↦ y.sum fun j yj ↦ star yi * Q_C i j * yj) =
          x.sum fun i xi ↦ x.sum fun j xj ↦ star xi * inflateClique C Q_C i j * xj := by
      simp only [Finsupp.sum, y, Finsupp.coe_mk]
      have hinner : ∀ i : C,
          (∑ j ∈ x.support.subtype (· ∈ C), star (x i.1) * Q_C i j * x j.1) =
            ∑ j ∈ x.support, star (x i.1) * inflateClique C Q_C i.1 j * x j := by
        intro i
        have hb :
            (∑ j ∈ x.support.subtype (· ∈ C), star (x i.1) * Q_C i j * x j.1) =
              ∑ j ∈ x.support.filter (· ∈ C), star (x i.1) * inflateClique C Q_C i.1 j * x j :=
          Finset.sum_bij (fun j _ ↦ j.1)
            (fun j hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_subtype.mp hj, j.2⟩)
            (fun _ _ _ _ h ↦ Subtype.ext h)
            (fun j hj ↦ ⟨⟨j, (Finset.mem_filter.mp hj).2⟩,
              Finset.mem_subtype.mpr (Finset.mem_filter.mp hj).1, rfl⟩)
            (fun j _ ↦ by rw [inflateClique_apply_of_mem _ i.2 j.2])
        rw [hb, Finset.sum_filter]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        by_cases hj : j ∈ C
        · simp [hj]
        · simp only [hj, ↓reduceIte]
          rw [inflateClique_apply_of_notMem_right _ _ hj, mul_zero, zero_mul]
      have houter :
          (∑ i ∈ x.support.subtype (· ∈ C), ∑ j ∈ x.support.subtype (· ∈ C),
              star (x i.1) * Q_C i j * x j.1) =
            ∑ i ∈ x.support.subtype (· ∈ C), ∑ j ∈ x.support,
              star (x i.1) * inflateClique C Q_C i.1 j * x j :=
        Finset.sum_congr rfl fun i _ ↦ hinner i
      have ha :
          (∑ i ∈ x.support.subtype (· ∈ C), ∑ j ∈ x.support,
              star (x i.1) * inflateClique C Q_C i.1 j * x j) =
            ∑ i ∈ x.support.filter (· ∈ C), ∑ j ∈ x.support,
              star (x i) * inflateClique C Q_C i j * x j :=
        Finset.sum_bij (fun i _ ↦ i.1)
          (fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_subtype.mp hi, i.2⟩)
          (fun _ _ _ _ h ↦ Subtype.ext h)
          (fun i hi ↦ ⟨⟨i, (Finset.mem_filter.mp hi).2⟩,
            Finset.mem_subtype.mpr (Finset.mem_filter.mp hi).1, rfl⟩)
          (fun _ _ ↦ rfl)
      rw [houter, ha, Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hi : i ∈ C
      · simp [hi]
      · simp only [hi, ↓reduceIte]
        symm
        exact Finset.sum_eq_zero fun j _ ↦ by
          rw [inflateClique_apply_of_notMem_left _ hi, mul_zero, zero_mul]
    rwa [← hsum]

/-- Zero-padding a matrix on a sub-clique `S ⊆ C` up to `Matrix C C R`. -/
@[expose]
noncomputable def restrictClique {S C : Finset V} (_hSC : S ⊆ C) [Zero R]
    (Q_S : Matrix S S R) : Matrix C C R := by
  classical exact Matrix.of fun i j ↦
    if hi : i.1 ∈ S then if hj : j.1 ∈ S then Q_S ⟨i.1, hi⟩ ⟨j.1, hj⟩ else 0 else 0

theorem restrictClique_apply {S C : Finset V} (hSC : S ⊆ C) [Zero R] (Q_S : Matrix S S R)
    [DecidablePred (· ∈ S)] (i j : C) :
    restrictClique hSC Q_S i j =
      if hi : i.1 ∈ S then if hj : j.1 ∈ S then Q_S ⟨i.1, hi⟩ ⟨j.1, hj⟩ else 0 else 0 := by
  classical
  simp only [restrictClique, of_apply]
  split_ifs <;> rfl

theorem inflateClique_restrictClique {S C : Finset V} (hSC : S ⊆ C) [Zero R]
    (Q_S : Matrix S S R) :
    inflateClique C (restrictClique hSC Q_S) = inflateClique S Q_S := by
  classical
  ext i j
  by_cases hiC : i ∈ C <;> by_cases hjC : j ∈ C
  · by_cases hiS : i ∈ S <;> by_cases hjS : j ∈ S
    · simp [inflateClique_apply, restrictClique_apply, hiC, hjC, hiS, hjS]
    · simp [inflateClique_apply, restrictClique_apply, hiC, hjC, hiS, hjS]
    · simp [inflateClique_apply, restrictClique_apply, hiC, hjC, hiS]
    · simp [inflateClique_apply, restrictClique_apply, hiC, hjC, hiS]
  · have hjS : j ∉ S := fun h ↦ hjC (hSC h)
    simp [inflateClique_apply, hiC, hjC, hjS]
  · have hiS : i ∉ S := fun h ↦ hiC (hSC h)
    simp [inflateClique_apply, hiC, hiS]
  · have hiS : i ∉ S := fun h ↦ hiC (hSC h)
    simp [inflateClique_apply, hiC, hiS]

theorem posSemidef_restrictClique {S C : Finset V} (hSC : S ⊆ C)
    [Ring R] [PartialOrder R] [StarRing R] {Q_S : Matrix S S R} (hQ : Q_S.PosSemidef) :
    (restrictClique hSC Q_S).PosSemidef := by
  rw [← posSemidef_inflateClique_iff C, inflateClique_restrictClique,
    posSemidef_inflateClique_iff S]
  exact hQ

/-- Inflation along any clique `C` of `G` has graph sparsity pattern `G`. -/
theorem hasGraphSparsity_inflateClique {G : SimpleGraph V} {C : Finset V} [Zero R]
    (hC : G.IsClique (C : Set V)) (Q_C : Matrix C C R) :
    HasGraphSparsity G (inflateClique C Q_C) := by
  intro i j hne hnadj
  by_cases hi : i ∈ C
  · by_cases hj : j ∈ C
    · exact (hnadj (hC hi hj hne)).elim
    · exact inflateClique_apply_of_notMem_right Q_C i hj
  · exact inflateClique_apply_of_notMem_left Q_C hi j

private lemma sum_dite_mem_finset {α : Type*} [Fintype α]
    (C : Finset α) [DecidablePred (· ∈ C)] (f : C → ℝ) :
    (∑ a : α, if ha : a ∈ C then f ⟨a, ha⟩ else 0) = ∑ a : C, f a := by
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ C)]
  have h0 : (∑ a ∈ Finset.univ.filter (fun a ↦ ¬ a ∈ C),
      if ha : a ∈ C then f ⟨a, ha⟩ else 0) = 0 :=
    Finset.sum_eq_zero fun a ha ↦ by simp [(Finset.mem_filter.mp ha).2]
  rw [h0, add_zero]
  symm
  refine Finset.sum_bij (fun a _ ↦ a.1) (fun a _ ↦ by simp [a.2])
    (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun a ha ↦ ⟨⟨a, (Finset.mem_filter.mp ha).2⟩, Finset.mem_univ _, rfl⟩)
    (fun a _ ↦ by simp [a.2])

/-- Frobenius inner-product adjunction between `inflateClique` and `extractClique`:
`hermTraceInner (inflateClique C Q_C) M = hermTraceInner Q_C (extractClique C M)`. -/
theorem hermTraceInner_inflateClique_left [Fintype V] (C : Finset V) (Q_C : Matrix C C ℂ)
    (M : Matrix V V ℂ) :
    hermTraceInner (inflateClique C Q_C) M = hermTraceInner Q_C (extractClique C M) := by
  classical
  simp only [hermTraceInner_def, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum]
  have h1 : ∀ i : V,
      (∑ j : V, (inflateClique C Q_C i j * M j i).re) =
        if hi : i ∈ C then ∑ j : C, (Q_C ⟨i, hi⟩ j * extractClique C M j ⟨i, hi⟩).re else 0 := by
    intro i
    by_cases hi : i ∈ C
    · simp only [hi, ↓reduceDIte]
      have hterm : ∀ j : V,
          (inflateClique C Q_C i j * M j i).re =
            if hj : j ∈ C then (Q_C ⟨i, hi⟩ ⟨j, hj⟩ * M j i).re else 0 := fun j ↦ by
        by_cases hj : j ∈ C <;> simp [hi, hj, inflateClique_apply]
      simp_rw [hterm]
      exact sum_dite_mem_finset C fun j ↦ (Q_C ⟨i, hi⟩ j * extractClique C M j ⟨i, hi⟩).re
    · simp only [hi, ↓reduceDIte]
      exact Finset.sum_eq_zero fun j _ ↦ by
        rw [inflateClique_apply_of_notMem_left _ hi, zero_mul, Complex.zero_re]
  simp_rw [h1]
  exact sum_dite_mem_finset C fun i ↦ ∑ j : C, (Q_C i j * extractClique C M j i).re

/-- Frobenius inner-product adjunction in the right argument:
`hermTraceInner M (inflateClique C Q_C) = hermTraceInner (extractClique C M) Q_C`. -/
theorem hermTraceInner_inflateClique_right [Fintype V] (C : Finset V) (M : Matrix V V ℂ)
    (Q_C : Matrix C C ℂ) :
    hermTraceInner M (inflateClique C Q_C) = hermTraceInner (extractClique C M) Q_C := by
  rw [hermTraceInner_comm, hermTraceInner_inflateClique_left, hermTraceInner_comm]

end CliqueOperators

section ThreeBlockCompletion

/-- **Generalized Three-Block PSD Completion Lemma**: two positive semidefinite Hermitian block
matrices `H₁ = fromBlocks A B Bᴴ D` and `H₂ = fromBlocks D C Cᴴ F` sharing the (possibly
singular) overlap block `D` admit a joint positive semidefinite completion with corner `X = B D⁺ C`
where `D⁺ = cfc (fun x : ℝ ↦ x⁻¹) D`. -/
theorem posSemidef_threeBlock_completion {m n p 𝕜 : Type*}
    [Finite m] [Finite n] [Finite p] [RCLike 𝕜]
    {A : Matrix m m 𝕜} {B : Matrix m n 𝕜} {D : Matrix n n 𝕜}
    {C : Matrix n p 𝕜} {F : Matrix p p 𝕜}
    (h1 : (fromBlocks A B Bᴴ D).PosSemidef)
    (h2 : (fromBlocks D C Cᴴ F).PosSemidef) :
    ∃ X : Matrix m p 𝕜,
      (fromBlocks (fromBlocks A B Bᴴ D) (fromRows X C)
        (fromCols Xᴴ Cᴴ) F).PosSemidef := by
  classical
  have := Fintype.ofFinite m
  have := Fintype.ofFinite n
  have := Fintype.ofFinite p
  have hD : D.PosSemidef := by simpa only [toBlocks_fromBlocks₂₂] using h1.toBlocks₂₂
  let P : Matrix n n 𝕜 := cfc (fun x : ℝ ↦ x⁻¹) D
  have hP_herm : P.IsHermitian := IsSelfAdjoint.isHermitian IsSelfAdjoint.cfc
  have hDPD : D * P * D = D := by
    rw [hD.isHermitian.mul_cfc, hD.isHermitian.cfc_mul]
    calc cfc (fun x : ℝ ↦ x * x⁻¹ * x) D
        = cfc (fun x : ℝ ↦ x) D := cfc_congr fun x _ ↦ mul_inv_mul_cancel x
      _ = D := cfc_id' ℝ D hD.isHermitian.isSelfAdjoint
  have hPDP : P * D * P = P := by
    rw [hD.isHermitian.cfc_mul,
      ← cfc_mul _ _ _ (D.finite_real_spectrum.continuousOn _)
        (D.finite_real_spectrum.continuousOn _)]
    exact cfc_congr fun x _ ↦ by simpa only [inv_inv] using mul_inv_mul_cancel x⁻¹
  have hD_null : ∀ z : n → 𝕜, D *ᵥ ((1 - P * D) *ᵥ z) = 0 := fun z ↦ by
    rw [mulVec_mulVec, Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, hDPD, sub_self,
      zero_mulVec]
  have hB_cancel : B * P * D = B := by
    have h0 : B * (1 - P * D) = 0 := by
      ext i j
      have hz := h1.toBlocks₁₂_mulVec_eq_zero (x := (1 - P * D) *ᵥ Pi.single j 1)
        (by simpa only [toBlocks_fromBlocks₂₂] using hD_null (Pi.single j 1))
      have hzj := congrFun hz i
      simp only [toBlocks_fromBlocks₁₂, mulVec_mulVec, Pi.zero_apply] at hzj
      simpa [Matrix.mul_apply, mulVec, dotProduct, Pi.single_apply] using hzj
    rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, sub_eq_zero] at h0
    exact h0.symm
  have hC_cancel : D * P * C = C := by
    have h0 : Cᴴ * (1 - P * D) = 0 := by
      ext i j
      have hz := h2.toBlocks₂₁_mulVec_eq_zero (x := (1 - P * D) *ᵥ Pi.single j 1)
        (by simpa only [toBlocks_fromBlocks₁₁] using hD_null (Pi.single j 1))
      have hzj := congrFun hz i
      simp only [toBlocks_fromBlocks₂₁, mulVec_mulVec, Pi.zero_apply] at hzj
      simpa [Matrix.mul_apply, mulVec, dotProduct, Pi.single_apply] using hzj
    have h0' : (1 - D * P) * C = 0 := by
      have hconj := congrArg Matrix.conjTranspose h0
      rw [conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_sub, conjTranspose_one,
        conjTranspose_mul, hD.isHermitian.eq, hP_herm.eq, conjTranspose_zero] at hconj
      exact hconj
    rw [Matrix.sub_mul, Matrix.one_mul, sub_eq_zero] at h0'
    exact h0'.symm
  let X : Matrix m p 𝕜 := B * P * C
  refine ⟨X, ?_⟩
  let U : Matrix ((m ⊕ n) ⊕ p) n 𝕜 := fromRows (fromRows (B * P) 1) (Cᴴ * P)
  have hU_psd : (U * D * Uᴴ).PosSemidef := hD.mul_mul_conjTranspose_same U
  let S₁ : Matrix m m 𝕜 := A - B * P * Bᴴ
  let S₂ : Matrix p p 𝕜 := F - Cᴴ * P * C
  have hS₁ : S₁.PosSemidef := h1.schur_complement₂₂ hP_herm hPDP
  have hS₂ : S₂.PosSemidef := h2.schur_complement₁₁ hP_herm hPDP
  let R : Matrix ((m ⊕ n) ⊕ p) ((m ⊕ n) ⊕ p) 𝕜 :=
    fromBlocks (fromBlocks S₁ 0 0 0) 0 0 S₂
  have hR_psd : R.PosSemidef := by
    refine ⟨?_, fun x ↦ ?_⟩
    · simp only [R, isHermitian_fromBlocks_iff, conjTranspose_zero, true_and]
      exact ⟨⟨hS₁.isHermitian, isHermitian_zero⟩, hS₂.isHermitian⟩
    · let x₁ : m →₀ 𝕜 :=
        { support := x.support.preimage (Sum.inl ∘ Sum.inl)
            (Sum.inl_injective.comp Sum.inl_injective).injOn
          toFun := fun i ↦ x (Sum.inl (Sum.inl i))
          mem_support_toFun := fun i ↦ by
            rw [Finset.mem_preimage]
            exact Finsupp.mem_support_iff }
      let x₂ : p →₀ 𝕜 :=
        { support := x.support.preimage Sum.inr Sum.inr_injective.injOn
          toFun := fun k ↦ x (Sum.inr k)
          mem_support_toFun := fun k ↦ by
            rw [Finset.mem_preimage]
            exact Finsupp.mem_support_iff }
      have h1_nonneg := hS₁.2 x₁
      have h2_nonneg := hS₂.2 x₂
      have heq :
          (x.sum fun a xa ↦ x.sum fun b xb ↦ star xa * R a b * xb) =
            (x₁.sum fun i xi ↦ x₁.sum fun j xj ↦ star xi * S₁ i j * xj) +
              (x₂.sum fun i xi ↦ x₂.sum fun j xj ↦ star xi * S₂ i j * xj) := by
        rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp),
          Finsupp.sum_fintype _ _ (fun _ ↦ by simp),
          Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
        have hinner : ∀ a : (m ⊕ n) ⊕ p,
            (x.sum fun b xb ↦ star (x a) * R a b * xb) =
              ∑ b : (m ⊕ n) ⊕ p, star (x a) * R a b * x b := fun a ↦
          Finsupp.sum_fintype _ _ (fun _ ↦ by simp)
        have hinner1 : ∀ i : m,
            (x₁.sum fun j xj ↦ star (x₁ i) * S₁ i j * xj) =
              ∑ j : m, star (x₁ i) * S₁ i j * x₁ j := fun i ↦
          Finsupp.sum_fintype _ _ (fun _ ↦ by simp)
        have hinner2 : ∀ i : p,
            (x₂.sum fun j xj ↦ star (x₂ i) * S₂ i j * xj) =
              ∑ j : p, star (x₂ i) * S₂ i j * x₂ j := fun i ↦
          Finsupp.sum_fintype _ _ (fun _ ↦ by simp)
        simp_rw [hinner, hinner1, hinner2]
        simp [Fintype.sum_sum_type, R, x₁, x₂, add_assoc]
      rw [heq]
      exact add_nonneg h1_nonneg h2_nonneg
  have hsum_eq :
      U * D * Uᴴ + R =
        fromBlocks (fromBlocks A B Bᴴ D) (fromRows X C) (fromCols Xᴴ Cᴴ) F := by
    have hX_conj : Xᴴ = Cᴴ * P * Bᴴ := by
      simp only [X, conjTranspose_mul, hP_herm.eq, Matrix.mul_assoc]
    have hB_left : D * P * Bᴴ = Bᴴ := by
      have h := congrArg Matrix.conjTranspose hB_cancel
      simpa only [conjTranspose_mul, hD.isHermitian.eq, hP_herm.eq, Matrix.mul_assoc] using h
    have hC_right : Cᴴ * P * D = Cᴴ := by
      have h := congrArg Matrix.conjTranspose hC_cancel
      simpa only [conjTranspose_mul, hD.isHermitian.eq, hP_herm.eq, Matrix.mul_assoc] using h
    have hU_conj : Uᴴ = fromCols (fromCols (P * Bᴴ) 1) (P * C) := by
      simp only [U, conjTranspose_fromRows_eq_fromCols_conjTranspose, conjTranspose_mul,
        hP_herm.eq, conjTranspose_one, conjTranspose_conjTranspose]
    have hU_mul : U * D * Uᴴ =
        fromBlocks (fromBlocks (B * P * Bᴴ) B Bᴴ D) (fromRows X C)
          (fromCols Xᴴ Cᴴ) (Cᴴ * P * C) := by
      rw [hU_conj]
      simp only [U, fromRows_mul, Matrix.one_mul, hB_cancel, hC_right,
        mul_fromCols, Matrix.mul_one, ← Matrix.mul_assoc, hB_left, hC_cancel,
        hX_conj, X]
      ext a b
      rcases a with (i | i) | i <;> rcases b with (j | j) | j <;> simp [Matrix.mul_assoc]
    rw [hU_mul]
    ext a b
    rcases a with (i | i) | i <;> rcases b with (j | j) | j <;> simp [R, S₁, S₂]
  rw [← hsum_eq]
  exact hU_psd.add hR_psd

end ThreeBlockCompletion

section ChordalAglerAndGrone

private lemma isClique_map_subtypeVal {V : Type*} {G : SimpleGraph V} {U : Set V}
    {C' : Finset U} (hC' : (G.induce U).IsClique (C' : Set U)) :
    G.IsClique ((C'.map ⟨Subtype.val, Subtype.val_injective⟩ : Finset V) : Set V) := by
  intro a ha b hb hne
  simp only [Finset.coe_map, Function.Embedding.coeFn_mk, Set.mem_image,
    Finset.mem_coe, Subtype.exists] at ha hb
  obtain ⟨a', haU, haC, rfl⟩ := ha
  obtain ⟨b', hbU, hbC, rfl⟩ := hb
  exact hC' haC hbC fun h ↦ hne (congrArg Subtype.val h)

private lemma isClique_insert_neighborFinset_of_isSimplicial {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {v : V} (hv : G.IsSimplicial v) :
    G.IsClique ((insert v (G.neighborFinset v) : Finset V) : Set V) := by
  intro a ha b hb hne
  simp only [Finset.mem_coe] at ha hb
  rcases Finset.mem_insert.mp ha with rfl | ha <;>
    rcases Finset.mem_insert.mp hb with rfl | hb
  · exact (hne rfl).elim
  · exact (SimpleGraph.mem_neighborFinset _ _ _).mp hb
  · exact ((SimpleGraph.mem_neighborFinset _ _ _).mp ha).symm
  · exact hv ((SimpleGraph.mem_neighborFinset _ _ _).mp ha)
      ((SimpleGraph.mem_neighborFinset _ _ _).mp hb) hne

private noncomputable def liftSubClique {V R : Type*} {U : Set V} (C' : Finset U)
    {C : Finset V} (_hC : C'.map ⟨Subtype.val, Subtype.val_injective⟩ ⊆ C) [Zero R]
    (Q' : Matrix C' C' R) : Matrix C C R := by
  classical exact Matrix.of fun (i j : C) ↦
    (if hiU : i.1 ∈ U then if hjU : j.1 ∈ U then
      if hi : (⟨i.1, hiU⟩ : U) ∈ C' then if hj : (⟨j.1, hjU⟩ : U) ∈ C' then
        Q' ⟨⟨i.1, hiU⟩, hi⟩ ⟨⟨j.1, hjU⟩, hj⟩
      else 0 else 0
    else 0 else 0 : R)

private lemma inflateClique_liftSubClique_submatrix {V R : Type*} {U : Set V} (C' : Finset U)
    {C : Finset V} (hC : C'.map ⟨Subtype.val, Subtype.val_injective⟩ ⊆ C) [Zero R]
    (Q' : Matrix C' C' R) :
    (inflateClique C (liftSubClique C' hC Q')).submatrix (Subtype.val : U → V) Subtype.val =
      inflateClique C' Q' := by
  classical
  ext ⟨a, haU⟩ ⟨b, hbU⟩
  simp only [submatrix_apply, inflateClique_apply, liftSubClique, of_apply]
  by_cases haC' : (⟨a, haU⟩ : U) ∈ C' <;> by_cases hbC' : (⟨b, hbU⟩ : U) ∈ C'
  · have haC : a ∈ C := hC (Finset.mem_map.mpr ⟨⟨a, haU⟩, haC', rfl⟩)
    have hbC : b ∈ C := hC (Finset.mem_map.mpr ⟨⟨b, hbU⟩, hbC', rfl⟩)
    simp [haC, hbC, haU, hbU, haC', hbC']
  · by_cases haC : a ∈ C <;> by_cases hbC : b ∈ C <;>
      simp [haC, hbC, haU, hbU, haC', hbC']
  · by_cases haC : a ∈ C <;> by_cases hbC : b ∈ C <;>
      simp [haC, hbC, haU, hbU, haC']
  · by_cases haC : a ∈ C <;> by_cases hbC : b ∈ C <;>
      simp [haC, hbC, haU, hbU, haC']

private lemma inflateClique_liftSubClique_eq_zero_of_notMem {V R : Type*} {U : Set V}
    (C' : Finset U) {C : Finset V} (hC : C'.map ⟨Subtype.val, Subtype.val_injective⟩ ⊆ C)
    [Zero R] (Q' : Matrix C' C' R) {i j : V} (hij : i ∉ U ∨ j ∉ U) :
    inflateClique C (liftSubClique C' hC Q') i j = 0 := by
  classical
  simp only [inflateClique_apply, liftSubClique, of_apply]
  rcases hij with hiU | hjU
  · by_cases hiC : i ∈ C <;> by_cases hjC : j ∈ C <;> simp [hiC, hjC, hiU]
  · by_cases hiC : i ∈ C <;> by_cases hjC : j ∈ C
    · by_cases hiU : i ∈ U <;> simp [hiC, hjC, hiU, hjU]
    · simp [hiC, hjC]
    · simp [hiC]
    · simp [hiC]

private lemma posSemidef_liftSubClique {V R : Type*} {U : Set V} (C' : Finset U) {C : Finset V}
    (hC : C'.map ⟨Subtype.val, Subtype.val_injective⟩ ⊆ C)
    [Ring R] [PartialOrder R] [StarRing R] {Q' : Matrix C' C' R} (hQ' : Q'.PosSemidef) :
    (liftSubClique C' hC Q').PosSemidef := by
  classical
  rw [← posSemidef_inflateClique_iff C]
  have hQinf : (inflateClique C' Q').PosSemidef := (posSemidef_inflateClique_iff C' Q').mpr hQ'
  refine ⟨?_, fun x ↦ ?_⟩
  · ext i j
    simp only [conjTranspose_apply]
    by_cases hiU : i ∈ U <;> by_cases hjU : j ∈ U
    · have h := congrFun (congrFun hQinf.isHermitian.eq ⟨i, hiU⟩) ⟨j, hjU⟩
      simpa only [conjTranspose_apply, ← inflateClique_liftSubClique_submatrix C' hC Q',
        submatrix_apply] using h
    · rw [inflateClique_liftSubClique_eq_zero_of_notMem C' hC Q' (Or.inr hjU),
        inflateClique_liftSubClique_eq_zero_of_notMem C' hC Q' (Or.inl hjU), star_zero]
    · rw [inflateClique_liftSubClique_eq_zero_of_notMem C' hC Q' (Or.inl hiU),
        inflateClique_liftSubClique_eq_zero_of_notMem C' hC Q' (Or.inr hiU), star_zero]
    · rw [inflateClique_liftSubClique_eq_zero_of_notMem C' hC Q' (Or.inl hiU),
        inflateClique_liftSubClique_eq_zero_of_notMem C' hC Q' (Or.inl hjU), star_zero]
  · let y : U →₀ R :=
      { support := x.support.subtype (· ∈ U)
        toFun := fun u ↦ x u.1
        mem_support_toFun := fun u ↦ by simp }
    have hy := hQinf.2 y
    have hsum :
        (y.sum fun i yi ↦ y.sum fun j yj ↦ star yi * inflateClique C' Q' i j * yj) =
          x.sum fun i xi ↦
            x.sum fun j xj ↦ star xi * inflateClique C (liftSubClique C' hC Q') i j * xj := by
      simp only [Finsupp.sum, y, Finsupp.coe_mk, ← inflateClique_liftSubClique_submatrix C' hC Q',
        submatrix_apply]
      have hinner : ∀ i : U,
          (∑ j ∈ x.support.subtype (· ∈ U),
              star (x i.1) * inflateClique C (liftSubClique C' hC Q') i.1 j.1 * x j.1) =
            ∑ j ∈ x.support,
              star (x i.1) * inflateClique C (liftSubClique C' hC Q') i.1 j * x j := by
        intro i
        have hb :
            (∑ j ∈ x.support.subtype (· ∈ U),
                star (x i.1) * inflateClique C (liftSubClique C' hC Q') i.1 j.1 * x j.1) =
              ∑ j ∈ x.support.filter (· ∈ U),
                star (x i.1) * inflateClique C (liftSubClique C' hC Q') i.1 j * x j :=
          Finset.sum_bij (fun j _ ↦ j.1)
            (fun j hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_subtype.mp hj, j.2⟩)
            (fun _ _ _ _ h ↦ Subtype.ext h)
            (fun j hj ↦ ⟨⟨j, (Finset.mem_filter.mp hj).2⟩,
              Finset.mem_subtype.mpr (Finset.mem_filter.mp hj).1, rfl⟩)
            (fun _ _ ↦ rfl)
        rw [hb, Finset.sum_filter]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        by_cases hjU : j ∈ U
        · simp [hjU]
        · simp only [hjU, ↓reduceIte]
          rw [inflateClique_liftSubClique_eq_zero_of_notMem C' hC Q' (Or.inr hjU),
            mul_zero, zero_mul]
      have houter :
          (∑ i ∈ x.support.subtype (· ∈ U), ∑ j ∈ x.support.subtype (· ∈ U),
              star (x i.1) * inflateClique C (liftSubClique C' hC Q') i.1 j.1 * x j.1) =
            ∑ i ∈ x.support.subtype (· ∈ U), ∑ j ∈ x.support,
              star (x i.1) * inflateClique C (liftSubClique C' hC Q') i.1 j * x j :=
        Finset.sum_congr rfl fun i _ ↦ hinner i
      have ha :
          (∑ i ∈ x.support.subtype (· ∈ U), ∑ j ∈ x.support,
              star (x i.1) * inflateClique C (liftSubClique C' hC Q') i.1 j * x j) =
            ∑ i ∈ x.support.filter (· ∈ U), ∑ j ∈ x.support,
              star (x i) * inflateClique C (liftSubClique C' hC Q') i j * x j :=
        Finset.sum_bij (fun i _ ↦ i.1)
          (fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_subtype.mp hi, i.2⟩)
          (fun _ _ _ _ h ↦ Subtype.ext h)
          (fun i hi ↦ ⟨⟨i, (Finset.mem_filter.mp hi).2⟩,
            Finset.mem_subtype.mpr (Finset.mem_filter.mp hi).1, rfl⟩)
          (fun _ _ ↦ rfl)
      rw [houter, ha, Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hiU : i ∈ U
      · simp [hiU]
      · simp only [hiU, ↓reduceIte]
        symm
        exact Finset.sum_eq_zero fun j _ ↦ by
          rw [inflateClique_liftSubClique_eq_zero_of_notMem C' hC Q' (Or.inl hiU),
            mul_zero, zero_mul]
    rwa [← hsum]

private lemma posSemidef_sum_finset {ι α R : Type*} [Ring R] [PartialOrder R] [StarRing R]
    [AddLeftMono R] (s : Finset ι) (f : ι → Matrix α α R)
    (hf : ∀ i ∈ s, (f i).PosSemidef) : (∑ i ∈ s, f i).PosSemidef := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using PosSemidef.zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma agler_aux :
    ∀ n : ℕ, ∀ {V 𝕜 : Type*} [Fintype V] [RCLike 𝕜] {G : SimpleGraph V},
      Fintype.card V = n → G.IsChordal → ∀ {Q : Matrix V V 𝕜},
      Q.PosSemidef → HasGraphSparsity G Q →
      ∃ Qs : ∀ C : Finset V, Matrix C C 𝕜,
        (∀ C ∈ G.maximalCliquesFinset, (Qs C).PosSemidef) ∧
          Q = ∑ C ∈ G.maximalCliquesFinset, inflateClique C (Qs C) := by
  intro n
  induction n with
  | zero =>
    intro V 𝕜 _ _ G hcard _ Q _ _
    have hEmpty : IsEmpty V := Fintype.card_eq_zero_iff.mp hcard
    refine ⟨fun _ ↦ 0, fun _ _ ↦ PosSemidef.zero, ?_⟩
    ext i
    exact hEmpty.elim i
  | succ m ih =>
    intro V 𝕜 _ _ G hcard hG Q hQpsd hQsp
    classical
    have hNonempty : Nonempty V := Fintype.card_pos_iff.mp (by omega)
    obtain ⟨v, hv⟩ := hG.exists_isSimplicial
    let U : Set V := {v}ᶜ
    let e : Unit ⊕ U ≃ V :=
      { toFun := Sum.elim (fun _ ↦ v) Subtype.val
        invFun := fun w ↦ if hw : w = v then Sum.inl () else Sum.inr ⟨w, hw⟩
        left_inv := fun | Sum.inl () => by simp | Sum.inr u => by simp [show u.1 ≠ v from u.2]
        right_inv := fun w ↦ by by_cases hw : w = v <;> simp [hw] }
    have hcardU : Fintype.card U = m := by
      have h := Fintype.card_congr e
      simp only [Fintype.card_sum, Fintype.card_unit] at h
      omega
    let liftMap (C' : Finset U) : Finset V := C'.map ⟨Subtype.val, Subtype.val_injective⟩
    have hlifted : ∀ (Q_U : Matrix U U 𝕜),
        Q_U.PosSemidef → HasGraphSparsity (G.induce U) Q_U →
        ∃ Qs : ∀ C : Finset V, Matrix C C 𝕜,
          (∀ C ∈ G.maximalCliquesFinset, (Qs C).PosSemidef) ∧
          (∑ C ∈ G.maximalCliquesFinset, inflateClique C (Qs C)).submatrix
            (Subtype.val : U → V) Subtype.val = Q_U ∧
          (∀ i j : V, i = v ∨ j = v →
            (∑ C ∈ G.maximalCliquesFinset, inflateClique C (Qs C)) i j = 0) := by
      intro Q_U hQU_psd hQU_sp
      obtain ⟨Qs', hQs'_psd, hQs'_eq⟩ := ih hcardU (hG.induce U) hQU_psd hQU_sp
      let maxC (C' : Finset U) : Finset V :=
        if h : C' ∈ (G.induce U).maximalCliquesFinset then
          (SimpleGraph.exists_mem_maximalCliquesFinset_of_isClique
            (isClique_map_subtypeVal (SimpleGraph.isClique_of_mem_maximalCliquesFinset h))).choose
        else ∅
      have hmaxC_mem : ∀ C' ∈ (G.induce U).maximalCliquesFinset,
          maxC C' ∈ G.maximalCliquesFinset := fun C' hC' ↦ by
        simp only [maxC, hC', ↓reduceDIte]
        exact (SimpleGraph.exists_mem_maximalCliquesFinset_of_isClique
          (isClique_map_subtypeVal
            (SimpleGraph.isClique_of_mem_maximalCliquesFinset hC'))).choose_spec.1
      have hmaxC_sub : ∀ C' ∈ (G.induce U).maximalCliquesFinset, liftMap C' ⊆ maxC C' :=
        fun C' hC' ↦ by
          simp only [maxC, hC', ↓reduceDIte]
          exact (SimpleGraph.exists_mem_maximalCliquesFinset_of_isClique
            (isClique_map_subtypeVal
              (SimpleGraph.isClique_of_mem_maximalCliquesFinset hC'))).choose_spec.2
      let liftTerm (C' : Finset U) (C : Finset V) : Matrix C C 𝕜 :=
        if h : C' ∈ (G.induce U).maximalCliquesFinset ∧ maxC C' = C then
          liftSubClique C' (h.2 ▸ hmaxC_sub C' h.1) (Qs' C')
        else 0
      let Qs : ∀ C : Finset V, Matrix C C 𝕜 := fun C ↦
        ∑ C' ∈ (G.induce U).maximalCliquesFinset, liftTerm C' C
      refine ⟨Qs, fun C _ ↦ posSemidef_sum_finset _ _ fun C' _ ↦ ?_, ?_, ?_⟩
      · dsimp only [liftTerm]
        split_ifs with h
        · exact posSemidef_liftSubClique _ _ (hQs'_psd C' h.1)
        · exact PosSemidef.zero
      · ext a b
        simp only [submatrix_apply, Matrix.sum_apply]
        have hsum_swap :
            (∑ C ∈ G.maximalCliquesFinset, inflateClique C (Qs C) a.1 b.1) =
              ∑ C' ∈ (G.induce U).maximalCliquesFinset,
                ∑ C ∈ G.maximalCliquesFinset, inflateClique C (liftTerm C' C) a.1 b.1 := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun C _ ↦ ?_
          change inflateClique C
            (∑ C' ∈ (G.induce U).maximalCliquesFinset, liftTerm C' C) a.1 b.1 = _
          rw [inflateClique_sum, Matrix.sum_apply]
        rw [hsum_swap, hQs'_eq, Matrix.sum_apply]
        refine Finset.sum_congr rfl fun C' hC' ↦ ?_
        rw [Finset.sum_eq_single (maxC C')]
        · dsimp only [liftTerm]
          split_ifs with h
          · have hsubm := congrFun (congrFun
              (inflateClique_liftSubClique_submatrix C' (hmaxC_sub C' hC') (Qs' C')) a) b
            simpa only [submatrix_apply] using hsubm
          · exact (h ⟨hC', rfl⟩).elim
        · intro C _ hne
          dsimp only [liftTerm]
          split_ifs with h
          · exact (hne h.2.symm).elim
          · simp
        · intro hnot
          exact (hnot (hmaxC_mem C' hC')).elim
      · intro i j hij
        have hij' : i ∉ U ∨ j ∉ U := hij.imp (fun h ↦ by simp [U, h]) (fun h ↦ by simp [U, h])
        rw [Matrix.sum_apply]
        refine Finset.sum_eq_zero fun C _ ↦ ?_
        change inflateClique C (∑ C' ∈ (G.induce U).maximalCliquesFinset, liftTerm C' C) i j = 0
        rw [inflateClique_sum, Matrix.sum_apply]
        refine Finset.sum_eq_zero fun C' _ ↦ ?_
        dsimp only [liftTerm]
        split_ifs with h
        · exact inflateClique_liftSubClique_eq_zero_of_notMem C' _ (Qs' C') hij'
        · simp
    by_cases hQvv : Q v v = 0
    · have hM_psd : (Q.submatrix e e).PosSemidef := hQpsd.submatrix e
      have hM11 : (Q.submatrix e e).toBlocks₁₁ = 0 := by
        ext ⟨⟩ ⟨⟩
        simpa [toBlocks₁₁, e] using hQvv
      have hM21 : (Q.submatrix e e).toBlocks₂₁ = 0 := by
        have hcol := hM_psd.toBlocks₂₁_mulVec_eq_zero (x := fun _ : Unit ↦ 1)
          (by rw [hM11, zero_mulVec])
        ext u ⟨⟩
        have hu := congrFun hcol u
        simpa [mulVec, dotProduct] using hu
      have hQv : ∀ i : V, Q i v = 0 ∧ Q v i = 0 := fun i ↦ by
        by_cases hiv : i = v
        · subst hiv; exact ⟨hQvv, hQvv⟩
        · have hiU : Q i v = 0 := by
            have h := congrFun (congrFun hM21 ⟨i, hiv⟩) ()
            simpa [toBlocks₂₁, e] using h
          have hvU : Q v i = 0 := by
            have h := congrFun (congrFun hQpsd.isHermitian.eq v) i
            simpa [conjTranspose_apply, hiU] using h.symm
          exact ⟨hiU, hvU⟩
      let Q_U : Matrix U U 𝕜 := Q.submatrix Subtype.val Subtype.val
      have hQU_psd : Q_U.PosSemidef := hQpsd.submatrix Subtype.val
      have hQU_sp : HasGraphSparsity (G.induce U) Q_U :=
        fun a b hab hnadj ↦ hQsp a.1 b.1 (fun h ↦ hab (Subtype.ext h)) hnadj
      obtain ⟨Qs, hQs_psd, hQs_sub, hQs_zero⟩ := hlifted Q_U hQU_psd hQU_sp
      refine ⟨Qs, hQs_psd, ?_⟩
      ext i j
      by_cases hij : i = v ∨ j = v
      · rw [hQs_zero i j hij]
        rcases hij with rfl | rfl
        · exact (hQv j).2
        · exact (hQv i).1
      · push Not at hij
        have h := congrFun (congrFun hQs_sub ⟨i, hij.1⟩) ⟨j, hij.2⟩
        simpa [submatrix_apply, Q_U] using h.symm
    · have hdiag : 0 ≤ Q v v := hQpsd.diag_nonneg
      have hre : 0 < RCLike.re (Q v v) := by
        have hnn := RCLike.nonneg_iff.mp hdiag
        rcases lt_or_eq_of_le hnn.1 with hlt | heq
        · exact hlt
        · exfalso
          exact hQvv (RCLike.ext (by simpa using heq.symm) (by simpa using hnn.2))
      let r : ℝ := RCLike.re (Q v v)
      have hr_coe : (r : 𝕜) = Q v v :=
        RCLike.ext (by simp [r]) (by simp [(RCLike.nonneg_iff.mp hdiag).2])
      let Rmat : Matrix V V 𝕜 := (r⁻¹ : ℝ) • Matrix.vecMulVec (fun i ↦ Q i v) (star (fun i ↦ Q i v))
      have hR_psd : Rmat.PosSemidef :=
        (posSemidef_vecMulVec_self_star (fun i ↦ Q i v)).smul (inv_nonneg.mpr hre.le)
      have hR_entry : ∀ i j : V, Rmat i j = (r⁻¹ : 𝕜) * Q i v * Q v j := fun i j ↦ by
        have hQi : star (Q j v) = Q v j := by
          have h := congrFun (congrFun hQpsd.isHermitian.eq v) j
          simpa only [conjTranspose_apply] using h
        simp [Rmat, vecMulVec_apply, Pi.star_apply, hQi, RCLike.real_smul_eq_coe_mul, mul_assoc]
      have hRv : ∀ j : V, Rmat v j = Q v j := fun j ↦ by
        rw [hR_entry, ← hr_coe, ← RCLike.ofReal_inv, ← RCLike.ofReal_mul,
          inv_mul_cancel₀ hre.ne', RCLike.ofReal_one, one_mul]
      have hRv' : ∀ i : V, Rmat i v = Q i v := fun i ↦ by
        rw [hR_entry, ← hr_coe, mul_assoc, mul_comm (Q i v), ← mul_assoc, ← RCLike.ofReal_inv,
          ← RCLike.ofReal_mul, inv_mul_cancel₀ hre.ne', RCLike.ofReal_one, one_mul]
      let S : Finset V := insert v (G.neighborFinset v)
      have hS_cl : G.IsClique (S : Set V) := isClique_insert_neighborFinset_of_isSimplicial hv
      obtain ⟨C₀, hC₀_mem, hSC₀⟩ := SimpleGraph.exists_mem_maximalCliquesFinset_of_isClique hS_cl
      have hR_supp : ∀ i j : V, i ∉ S ∨ j ∉ S → Rmat i j = 0 := fun i j hij ↦ by
        rw [hR_entry]
        rcases hij with hi | hj
        · have hne : i ≠ v := fun h ↦ hi (h ▸ Finset.mem_insert_self _ _)
          have hnadj : ¬ G.Adj v i := fun h ↦
            hi (Finset.mem_insert_of_mem ((SimpleGraph.mem_neighborFinset _ _ _).mpr h))
          rw [hQsp i v hne fun h ↦ hnadj h.symm, mul_zero, zero_mul]
        · have hne : v ≠ j := fun h ↦ hj (h ▸ Finset.mem_insert_self _ _)
          have hnadj : ¬ G.Adj v j := fun h ↦
            hj (Finset.mem_insert_of_mem ((SimpleGraph.mem_neighborFinset _ _ _).mpr h))
          rw [hQsp v j hne hnadj, mul_zero]
      have hR_eq_inf : Rmat = inflateClique C₀ (restrictClique hSC₀ (extractClique S Rmat)) := by
        rw [inflateClique_restrictClique]
        ext i j
        by_cases hi : i ∈ S <;> by_cases hj : j ∈ S
        · simp [hi, hj, extractClique_apply]
        · rw [inflateClique_apply_of_notMem_right _ _ hj, hR_supp i j (Or.inr hj)]
        · rw [inflateClique_apply_of_notMem_left _ hi, hR_supp i j (Or.inl hi)]
        · rw [inflateClique_apply_of_notMem_left _ hi, hR_supp i j (Or.inl hi)]
      let Q' : Matrix V V 𝕜 := Q - Rmat
      let Q_U : Matrix U U 𝕜 := Q'.submatrix Subtype.val Subtype.val
      have hQU_psd : Q_U.PosSemidef := by
        let P1 : Matrix Unit Unit 𝕜 := Matrix.of fun _ _ ↦ (r⁻¹ : 𝕜)
        have hP1_herm : P1.IsHermitian := by
          ext ⟨⟩ ⟨⟩
          simp [P1, RCLike.conj_ofReal]
        let Me : Matrix (Unit ⊕ U) (Unit ⊕ U) 𝕜 := Q.submatrix e e
        have hMe_psd : Me.PosSemidef := hQpsd.submatrix e
        have hMe_21 : Me.toBlocks₁₂ᴴ = Me.toBlocks₂₁ := by
          ext i j
          simpa [conjTranspose_apply, toBlocks₁₂, toBlocks₂₁] using
            congrFun (congrFun hMe_psd.isHermitian.eq (Sum.inr i)) (Sum.inl j)
        have hMe_from :
            fromBlocks Me.toBlocks₁₁ Me.toBlocks₁₂ Me.toBlocks₁₂ᴴ Me.toBlocks₂₂ = Me := by
          rw [hMe_21, fromBlocks_toBlocks]
        have hP1_inv : P1 * Me.toBlocks₁₁ * P1 = P1 := by
          ext ⟨⟩ ⟨⟩
          simp only [Matrix.mul_apply, Fintype.sum_unique, P1, Me, toBlocks₁₁, submatrix_apply,
            of_apply]
          have hev : e (Sum.inl ()) = v := rfl
          rw [hev, ← hr_coe, ← RCLike.ofReal_inv, ← RCLike.ofReal_mul, ← RCLike.ofReal_mul,
            inv_mul_cancel₀ hre.ne', one_mul]
        have hM_schur := (hMe_from ▸ hMe_psd).schur_complement₁₁ hP1_herm hP1_inv
        have hQU_eq : Q_U = Me.toBlocks₂₂ - Me.toBlocks₁₂ᴴ * P1 * Me.toBlocks₁₂ := by
          ext a b
          have ha : star (Q v a.1) = Q a.1 v := by
            have h := congrFun (congrFun hQpsd.isHermitian.eq a.1) v
            simpa only [conjTranspose_apply] using h
          simp only [Q_U, Q', hR_entry, Me, toBlocks₂₂, toBlocks₁₂, P1, Matrix.mul_apply,
            conjTranspose_apply, Fintype.sum_unique, submatrix_apply, of_apply, Matrix.sub_apply]
          change Q a.1 b.1 - (r⁻¹ : 𝕜) * Q a.1 v * Q v b.1 =
            Q a.1 b.1 - star (Q v a.1) * (r⁻¹ : 𝕜) * Q v b.1
          rw [ha]
          ring
        rw [hQU_eq]
        exact hM_schur
      have hQU_sp : HasGraphSparsity (G.induce U) Q_U := fun a b hab hnadj ↦ by
        have hQab : Q a.1 b.1 = 0 := hQsp a.1 b.1 (fun h ↦ hab (Subtype.ext h)) hnadj
        have hRab : Rmat a.1 b.1 = 0 := by
          by_contra hne0
          have haS : a.1 ∈ S := by
            by_contra haS
            exact hne0 (hR_supp a.1 b.1 (Or.inl haS))
          have hbS : b.1 ∈ S := by
            by_contra hbS
            exact hne0 (hR_supp a.1 b.1 (Or.inr hbS))
          have ha_adj : G.Adj v a.1 := by
            rcases Finset.mem_insert.mp haS with ha_eq | ha_mem
            · exact (a.2 ha_eq).elim
            · exact (SimpleGraph.mem_neighborFinset _ _ _).mp ha_mem
          have hb_adj : G.Adj v b.1 := by
            rcases Finset.mem_insert.mp hbS with hb_eq | hb_mem
            · exact (b.2 hb_eq).elim
            · exact (SimpleGraph.mem_neighborFinset _ _ _).mp hb_mem
          exact hnadj (hv ha_adj hb_adj fun h ↦ hab (Subtype.ext h))
        simp [Q_U, Q', hQab, hRab]
      obtain ⟨Qs₀, hQs₀_psd, hQs₀_sub, hQs₀_zero⟩ := hlifted Q_U hQU_psd hQU_sp
      let RC₀ : Matrix C₀ C₀ 𝕜 := restrictClique hSC₀ (extractClique S Rmat)
      have hRC₀_psd : RC₀.PosSemidef :=
        posSemidef_restrictClique hSC₀ (PosSemidef.extractClique S hR_psd)
      let Qs : ∀ C : Finset V, Matrix C C 𝕜 := fun C ↦
        if hC : C = C₀ then hC ▸ (Qs₀ C₀ + RC₀) else Qs₀ C
      refine ⟨Qs, fun C hC ↦ ?_, ?_⟩
      · by_cases hCC₀ : C = C₀
        · subst hCC₀
          simpa [Qs] using (hQs₀_psd C hC).add hRC₀_psd
        · simpa [Qs, hCC₀] using hQs₀_psd C hC
      · have hsum_eq :
            (∑ C ∈ G.maximalCliquesFinset, inflateClique C (Qs C)) =
              (∑ C ∈ G.maximalCliquesFinset, inflateClique C (Qs₀ C)) + inflateClique C₀ RC₀ := by
          have h1 : ∀ C ∈ G.maximalCliquesFinset,
              inflateClique C (Qs C) =
                inflateClique C (Qs₀ C) + if C = C₀ then inflateClique C₀ RC₀ else 0 := by
            intro C _
            by_cases hCC₀ : C = C₀
            · subst hCC₀; simp [Qs, inflateClique_add]
            · simp [Qs, hCC₀]
          rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_ite_eq']
          simp [hC₀_mem]
        rw [hsum_eq, ← hR_eq_inf]
        ext i j
        rw [Matrix.add_apply]
        by_cases hij : i = v ∨ j = v
        · rw [hQs₀_zero i j hij, zero_add]
          rcases hij with rfl | rfl
          · exact (hRv j).symm
          · exact (hRv' i).symm
        · push Not at hij
          have h := congrFun (congrFun hQs₀_sub ⟨i, hij.1⟩) ⟨j, hij.2⟩
          simp only [submatrix_apply, Q_U, Q'] at h
          rw [h, Matrix.sub_apply, sub_add_cancel]

/-- **Agler–Helton–McCullough–Rodman Sparse PSD Decomposition Theorem**: on a finite chordal
simple graph `G`, a matrix `Q : Matrix V V 𝕜` (`𝕜 = ℝ` or `ℂ`) is positive semidefinite and has
sparsity pattern `G` if and only if `Q` is a sum of inflated positive semidefinite matrices
supported on the maximal cliques `G.maximalCliquesFinset`. -/
theorem posSemidef_and_hasGraphSparsity_iff_exists_sum_inflateClique
    {V 𝕜 : Type*} [Fintype V] [RCLike 𝕜] {G : SimpleGraph V} (hG : G.IsChordal)
    (Q : Matrix V V 𝕜) :
    (Q.PosSemidef ∧ HasGraphSparsity G Q) ↔
      ∃ Qs : ∀ C : Finset V, Matrix C C 𝕜,
        (∀ C ∈ G.maximalCliquesFinset, (Qs C).PosSemidef) ∧
          Q = ∑ C ∈ G.maximalCliquesFinset, inflateClique C (Qs C) := by
  refine ⟨fun ⟨hQpsd, hQsp⟩ ↦ agler_aux (Fintype.card V) rfl hG hQpsd hQsp,
    fun ⟨Qs, hQs_psd, hQeq⟩ ↦ ?_⟩
  subst hQeq
  refine ⟨posSemidef_sum_finset _ _ fun C hC ↦
    (posSemidef_inflateClique_iff C (Qs C)).mpr (hQs_psd C hC), fun i j hne hnadj ↦ ?_⟩
  rw [Matrix.sum_apply]
  exact Finset.sum_eq_zero fun C hC ↦
    hasGraphSparsity_inflateClique (SimpleGraph.isClique_of_mem_maximalCliquesFinset hC)
      (Qs C) i j hne hnadj

private lemma grone_aux :
    ∀ n : ℕ, ∀ {V 𝕜 : Type*} [Fintype V] [RCLike 𝕜] {G : SimpleGraph V},
      Fintype.card V = n → G.IsChordal → ∀ {Q : Matrix V V 𝕜},
      HasGraphSparsity G Q → (∀ C ∈ G.maximalCliquesFinset, (extractClique C Q).PosSemidef) →
      IsPsdCompletable G Q := by
  intro n
  induction n with
  | zero =>
    intro V 𝕜 _ _ G hcard _ Q _ _
    have hEmpty : IsEmpty V := Fintype.card_eq_zero_iff.mp hcard
    refine ⟨0, PosSemidef.zero, ?_⟩
    ext i
    exact hEmpty.elim i
  | succ m ih =>
    intro V 𝕜 _ _ G hcard hG Q hQsp hQcl
    classical
    have hNonempty : Nonempty V := Fintype.card_pos_iff.mp (by omega)
    obtain ⟨v, hv⟩ := hG.exists_isSimplicial
    let U : Set V := {v}ᶜ
    let N : Set V := {u | G.Adj v u}
    let B : Set V := {u | u ≠ v ∧ ¬ G.Adj v u}
    let e₂ : N ⊕ B ≃ U :=
      { toFun := Sum.elim (fun u ↦ ⟨u.1, u.2.ne.symm⟩) (fun u ↦ ⟨u.1, u.2.1⟩)
        invFun := fun u ↦ if h : G.Adj v u.1 then Sum.inl ⟨u.1, h⟩ else Sum.inr ⟨u.1, u.2, h⟩
        left_inv := fun
          | Sum.inl u => by simp [show G.Adj v u.1 from u.2]
          | Sum.inr u => by simp [u.2.2]
        right_inv := fun u ↦ by by_cases h : G.Adj v u.1 <;> simp [h] }
    let e : (Unit ⊕ N) ⊕ B ≃ V :=
      { toFun := Sum.elim (Sum.elim (fun _ ↦ v) Subtype.val) Subtype.val
        invFun := fun w ↦
          if hw : w = v then Sum.inl (Sum.inl ())
          else if hN : G.Adj v w then Sum.inl (Sum.inr ⟨w, hN⟩)
          else Sum.inr ⟨w, hw, hN⟩
        left_inv := fun
          | Sum.inl (Sum.inl ()) => by simp
          | Sum.inl (Sum.inr u) => by simp [u.2.ne.symm, show G.Adj v u.1 from u.2]
          | Sum.inr u => by simp [u.2.1, u.2.2]
        right_inv := fun w ↦ by
          by_cases hw : w = v
          · simp [hw]
          · by_cases hN : G.Adj v w <;> simp [hw, hN] }
    have hcardU : Fintype.card U = m := by
      let eU : Unit ⊕ U ≃ V :=
        { toFun := Sum.elim (fun _ ↦ v) Subtype.val
          invFun := fun w ↦ if hw : w = v then Sum.inl () else Sum.inr ⟨w, hw⟩
          left_inv := fun | Sum.inl () => by simp | Sum.inr u => by simp [show u.1 ≠ v from u.2]
          right_inv := fun w ↦ by by_cases hw : w = v <;> simp [hw] }
      have h := Fintype.card_congr eU
      simp only [Fintype.card_sum, Fintype.card_unit] at h
      omega
    let S : Finset V := insert v (G.neighborFinset v)
    have hS_cl : G.IsClique (S : Set V) := isClique_insert_neighborFinset_of_isSimplicial hv
    obtain ⟨C₀, hC₀_mem, hSC₀⟩ := SimpleGraph.exists_mem_maximalCliquesFinset_of_isClique hS_cl
    have hS_psd : (extractClique S Q).PosSemidef := by
      let incl : S → C₀ := fun x ↦ ⟨x.1, hSC₀ x.2⟩
      exact (hQcl C₀ hC₀_mem).submatrix incl
    let g₁ : Unit ⊕ N → S := Sum.elim (fun _ ↦ ⟨v, Finset.mem_insert_self _ _⟩)
      (fun u ↦ ⟨u.1, Finset.mem_insert_of_mem ((SimpleGraph.mem_neighborFinset _ _ _).mpr u.2)⟩)
    have hH₁_eq : Q.submatrix (Subtype.val ∘ g₁) (Subtype.val ∘ g₁) =
        (extractClique S Q).submatrix g₁ g₁ := rfl
    let H₁ : Matrix (Unit ⊕ N) (Unit ⊕ N) 𝕜 := Q.submatrix (Subtype.val ∘ g₁) (Subtype.val ∘ g₁)
    have hH₁_psd : H₁.PosSemidef := by
      change (Q.submatrix (Subtype.val ∘ g₁) (Subtype.val ∘ g₁)).PosSemidef
      rw [hH₁_eq]
      exact hS_psd.submatrix g₁
    let Q_U : Matrix U U 𝕜 := Q.submatrix Subtype.val Subtype.val
    have hQU_sp : HasGraphSparsity (G.induce U) Q_U :=
      fun a b hab hnadj ↦ hQsp a.1 b.1 (fun h ↦ hab (Subtype.ext h)) hnadj
    have hQU_cl : ∀ C' ∈ (G.induce U).maximalCliquesFinset,
        (extractClique C' Q_U).PosSemidef := by
      intro C' hC'
      have hC'_cl := isClique_map_subtypeVal (SimpleGraph.isClique_of_mem_maximalCliquesFinset hC')
      obtain ⟨C, hC_mem, hC'_sub⟩ := SimpleGraph.exists_mem_maximalCliquesFinset_of_isClique hC'_cl
      let incl : C' → C := fun x ↦ ⟨x.1.1, hC'_sub (Finset.mem_map.mpr ⟨x.1, x.2, rfl⟩)⟩
      exact (hQcl C hC_mem).submatrix incl
    obtain ⟨M_U, hMU_psd, hMU_proj⟩ := ih hcardU (hG.induce U) hQU_sp hQU_cl
    let H₂ : Matrix (N ⊕ B) (N ⊕ B) 𝕜 := M_U.submatrix e₂ e₂
    have hH₂_psd : H₂.PosSemidef := hMU_psd.submatrix e₂
    have hN_agree : H₂.toBlocks₁₁ = H₁.toBlocks₂₂ := by
      ext u₁ u₂
      have hadj : e₂ (Sum.inl u₁) = e₂ (Sum.inl u₂) ∨
          (G.induce U).Adj (e₂ (Sum.inl u₁)) (e₂ (Sum.inl u₂)) := by
        by_cases h : u₁.1 = u₂.1
        · left; exact Subtype.ext h
        · right; exact hv u₁.2 u₂.2 h
      have hp := congrFun (congrFun hMU_proj (e₂ (Sum.inl u₁))) (e₂ (Sum.inl u₂))
      rw [projGraph_apply] at hp
      simp only [hadj, ↓reduceIte] at hp
      change M_U (e₂ (Sum.inl u₁)) (e₂ (Sum.inl u₂)) = Q u₁.1 u₂.1
      rw [hp]
      rfl
    have hH₁_21 : H₁.toBlocks₁₂ᴴ = H₁.toBlocks₂₁ := by
      ext i j
      simpa [conjTranspose_apply, toBlocks₁₂, toBlocks₂₁] using
        congrFun (congrFun hH₁_psd.isHermitian.eq (Sum.inr i)) (Sum.inl j)
    have hH₁_from : fromBlocks H₁.toBlocks₁₁ H₁.toBlocks₁₂ H₁.toBlocks₁₂ᴴ H₁.toBlocks₂₂ = H₁ := by
      rw [hH₁_21, fromBlocks_toBlocks]
    have hH₂_21 : H₂.toBlocks₁₂ᴴ = H₂.toBlocks₂₁ := by
      ext i j
      simpa [conjTranspose_apply, toBlocks₁₂, toBlocks₂₁] using
        congrFun (congrFun hH₂_psd.isHermitian.eq (Sum.inr i)) (Sum.inl j)
    have hH₂_from : fromBlocks H₁.toBlocks₂₂ H₂.toBlocks₁₂ H₂.toBlocks₁₂ᴴ H₂.toBlocks₂₂ = H₂ := by
      rw [← hN_agree, hH₂_21, fromBlocks_toBlocks]
    obtain ⟨X, hZ⟩ := posSemidef_threeBlock_completion
      (hH₁_from ▸ hH₁_psd) (hH₂_from ▸ hH₂_psd)
    let Z : Matrix ((Unit ⊕ N) ⊕ B) ((Unit ⊕ N) ⊕ B) 𝕜 :=
      fromBlocks (fromBlocks H₁.toBlocks₁₁ H₁.toBlocks₁₂ H₁.toBlocks₁₂ᴴ H₁.toBlocks₂₂)
        (fromRows X H₂.toBlocks₁₂) (fromCols Xᴴ H₂.toBlocks₁₂ᴴ) H₂.toBlocks₂₂
    let M : Matrix V V 𝕜 := Z.submatrix e.symm e.symm
    have hZ_U : ∀ ui uj : U, Z (e.symm ui.1) (e.symm uj.1) = M_U ui uj := fun ui uj ↦ by
      have he_eq : ∀ u : U, e.symm u.1 =
          Sum.elim (fun x : N ↦ Sum.inl (Sum.inr x)) (fun x : B ↦ Sum.inr x) (e₂.symm u) := by
        intro u
        have hu : u.1 ≠ v := u.2
        by_cases hN : G.Adj v u.1
        · simp [e, e₂, hu, hN]
        · simp [e, e₂, hu, hN]
      rw [he_eq ui, he_eq uj]
      cases h1 : e₂.symm ui with
      | inl u₁ =>
        cases h2 : e₂.symm uj with
        | inl u₂ =>
          have h12 : H₁.toBlocks₂₂ u₁ u₂ = H₂.toBlocks₁₁ u₁ u₂ :=
            congrFun (congrFun hN_agree.symm u₁) u₂
          have hMu : H₂.toBlocks₁₁ u₁ u₂ = M_U ui uj := by
            change H₂ (Sum.inl u₁) (Sum.inl u₂) = M_U ui uj
            simp only [H₂, submatrix_apply, ← h1, ← h2, Equiv.apply_symm_apply]
          simpa [Z, h12] using hMu
        | inr b₂ =>
          have hMu : H₂.toBlocks₁₂ u₁ b₂ = M_U ui uj := by
            change H₂ (Sum.inl u₁) (Sum.inr b₂) = M_U ui uj
            simp only [H₂, submatrix_apply, ← h1, ← h2, Equiv.apply_symm_apply]
          simpa [Z] using hMu
      | inr b₁ =>
        cases h2 : e₂.symm uj with
        | inl u₂ =>
          have h21 : (H₂.toBlocks₁₂ᴴ) b₁ u₂ = H₂.toBlocks₂₁ b₁ u₂ :=
            congrFun (congrFun hH₂_21 b₁) u₂
          have hMu : H₂.toBlocks₂₁ b₁ u₂ = M_U ui uj := by
            change H₂ (Sum.inr b₁) (Sum.inl u₂) = M_U ui uj
            simp only [H₂, submatrix_apply, ← h1, ← h2, Equiv.apply_symm_apply]
          change (H₂.toBlocks₁₂ᴴ) b₁ u₂ = M_U ui uj
          exact h21.trans hMu
        | inr b₂ =>
          have hMu : H₂.toBlocks₂₂ b₁ b₂ = M_U ui uj := by
            change H₂ (Sum.inr b₁) (Sum.inr b₂) = M_U ui uj
            simp only [H₂, submatrix_apply, ← h1, ← h2, Equiv.apply_symm_apply]
          simpa [Z] using hMu
    refine ⟨M, hZ.submatrix e.symm, ?_⟩
    ext i j
    by_cases hij : i = j ∨ G.Adj i j
    · rw [projGraph_apply]
      simp only [hij, ↓reduceIte, M, submatrix_apply]
      by_cases hiv : i = v <;> by_cases hjv : j = v
      · rcases hiv with rfl; rcases hjv with rfl
        simp [e, Z, H₁, g₁, toBlocks₁₁]
      · rcases hiv with rfl
        have hadj : G.Adj i j := hij.elim (fun h ↦ (hjv h.symm).elim) id
        simp [e, Z, H₁, g₁, toBlocks₁₂, hjv, hadj]
      · rcases hjv with rfl
        have hadj : G.Adj j i := (hij.elim (fun h ↦ (hiv h).elim) id).symm
        have h21 : (H₁.toBlocks₁₂ᴴ) ⟨i, hadj⟩ () = H₁.toBlocks₂₁ ⟨i, hadj⟩ () :=
          congrFun (congrFun hH₁_21 ⟨i, hadj⟩) ()
        have hsymm : e.symm i = Sum.inl (Sum.inr ⟨i, hadj⟩) := by simp [e, hiv, hadj]
        have hsymm_j : e.symm j = Sum.inl (Sum.inl ()) := by simp [e]
        rw [hsymm, hsymm_j]
        simpa [Z, H₁, g₁, toBlocks₂₁] using h21
      · have hiU : i ∈ U := hiv
        have hjU : j ∈ U := hjv
        rw [hZ_U ⟨i, hiU⟩ ⟨j, hjU⟩]
        have hij' : (⟨i, hiU⟩ : U) = ⟨j, hjU⟩ ∨
            (G.induce U).Adj ⟨i, hiU⟩ ⟨j, hjU⟩ := by
          rcases hij with rfl | hadj
          · left; rfl
          · right; exact hadj
        have hm : M_U ⟨i, hiU⟩ ⟨j, hjU⟩ =
            projGraph (G.induce U) M_U ⟨i, hiU⟩ ⟨j, hjU⟩ := by
          rw [projGraph_apply]
          simp only [hij', ↓reduceIte]
        rw [hm, hMU_proj]
        rfl
    · push Not at hij
      rw [projGraph_apply_of_ne_of_not_adj _ hij.1 hij.2, hQsp i j hij.1 hij.2]

/-- **Grone–Johnson–Sá–Wolkowicz Chordal PSD Completion Theorem**: on a finite chordal simple
graph `G`, a matrix `Q : Matrix V V 𝕜` (`𝕜 = ℝ` or `ℂ`) is `G`-PSD completable
(`IsPsdCompletable G Q`) if and only if `Q` has sparsity pattern `G` and every maximal-clique
principal submatrix `extractClique C Q` (`C ∈ G.maximalCliquesFinset`) is positive semidefinite. -/
theorem isPsdCompletable_iff_forall_maximalCliques_posSemidef
    {V 𝕜 : Type*} [Fintype V] [RCLike 𝕜] {G : SimpleGraph V} (hG : G.IsChordal)
    (Q : Matrix V V 𝕜) :
    IsPsdCompletable G Q ↔
      HasGraphSparsity G Q ∧
        ∀ C ∈ G.maximalCliquesFinset, (extractClique C Q).PosSemidef := by
  refine ⟨fun hQ ↦ ⟨hQ.hasGraphSparsity, fun C hC ↦ ?_⟩,
    fun ⟨hQsp, hQcl⟩ ↦ grone_aux (Fintype.card V) rfl hG hQsp hQcl⟩
  obtain ⟨M, hM, rfl⟩ := hQ
  have hcl : G.IsClique (C : Set V) := SimpleGraph.isClique_of_mem_maximalCliquesFinset hC
  have heq : extractClique C (projGraph G M) = extractClique C M := by
    classical
    ext ⟨i, hi⟩ ⟨j, hj⟩
    simp only [extractClique_apply, projGraph_apply]
    by_cases hij : i = j
    · simp [hij]
    · simp [hij, hcl hi hj hij]
  rw [heq]
  exact PosSemidef.extractClique C hM

/-- **Dual-Cone Characterization of `G`-PSD Completability** on a finite chordal graph `G`:
a `G`-sparse Hermitian matrix `Q : Matrix V V ℂ` is `G`-PSD completable if and only if
`0 ≤ hermTraceInner Q Y` for every `G`-sparse positive semidefinite matrix `Y`. -/
theorem isPsdCompletable_iff_forall_hasGraphSparsity_posSemidef_hermTraceInner_nonneg
    {V : Type*} [Fintype V] {G : SimpleGraph V} (hG : G.IsChordal) {Q : Matrix V V ℂ}
    (hQsp : HasGraphSparsity G Q) (hQherm : Q.IsHermitian) :
    IsPsdCompletable G Q ↔
      ∀ Y : Matrix V V ℂ, HasGraphSparsity G Y → Y.PosSemidef → 0 ≤ hermTraceInner Q Y := by
  refine ⟨fun hQ Y hYsp hYpsd ↦ hQ.hermTraceInner_nonneg hYpsd hYsp, fun hdual ↦ ?_⟩
  rw [isPsdCompletable_iff_forall_maximalCliques_posSemidef hG]
  refine ⟨hQsp, fun C hC ↦ ?_⟩
  refine (IsHermitian.extractClique C hQherm).posSemidef_iff_forall_hermTraceInner_nonneg.mpr
    fun B hB ↦ ?_
  have hYsp : HasGraphSparsity G (inflateClique C B) :=
    hasGraphSparsity_inflateClique (SimpleGraph.isClique_of_mem_maximalCliquesFinset hC) B
  have hYpsd : (inflateClique C B).PosSemidef := (posSemidef_inflateClique_iff C B).mpr hB
  rw [← hermTraceInner_inflateClique_right C Q B]
  exact hdual (inflateClique C B) hYsp hYpsd

/-- **Dual-Cone Characterization of the `G`-Sparse PSD Cone**: a `G`-sparse Hermitian matrix
`Y : Matrix V V ℂ` is positive semidefinite if and only if `0 ≤ hermTraceInner Q Y` for every
`G`-PSD completable matrix `Q`. -/
theorem hasGraphSparsity_and_posSemidef_iff_forall_isPsdCompletable_hermTraceInner_nonneg
    {V : Type*} [Fintype V] (G : SimpleGraph V) {Y : Matrix V V ℂ}
    (hYsp : HasGraphSparsity G Y) (hYherm : Y.IsHermitian) :
    Y.PosSemidef ↔
      ∀ Q : Matrix V V ℂ, IsPsdCompletable G Q → 0 ≤ hermTraceInner Q Y := by
  refine ⟨fun hYpsd Q hQ ↦ hQ.hermTraceInner_nonneg hYpsd hYsp, fun hdual ↦ ?_⟩
  refine hYherm.posSemidef_iff_forall_hermTraceInner_nonneg.mpr fun M hM ↦ ?_
  have h0 := hdual (projGraph G M) (isPsdCompletable_projGraph hM)
  rwa [hermTraceInner_projGraph_left, hasGraphSparsity_iff_projGraph_eq.mp hYsp,
    hermTraceInner_comm] at h0

end ChordalAglerAndGrone

end PaperLib.Matrix

