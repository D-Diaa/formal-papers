module

public import Mathlib.RingTheory.PowerSeries.Inverse
public import TauCeti.RepresentationTheory.ClassicalGroups.DominantWeight
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Elementary
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Cauchy

import TauCeti.RingTheory.MvPolynomial.Homogeneous
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Complete
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Elementary
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.FullColumns
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Pieri
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Symmetric
import TauCeti.RingTheory.PowerSeries.Geometric

/-!
# Dominant-Coweight Cauchy Series and Unramified Rankin–Selberg Generating Identities

Formal power series Cauchy and conjugate dual Cauchy identities indexed by finite-degree dominant
polynomial coweights for $\mathrm{GL}_n \times \mathrm{GL}_m$ over arbitrary commutative rings:
* **Finite-degree dominant coweight slices and partition truncation**:
  `Automorphic.DominantCauchy.dominantCoweightsOfDeg`, exact membership characterization
  `Automorphic.DominantCauchy.mem_dominantCoweightsOfDeg_iff`, explicit equivalences
  `Automorphic.DominantCauchy.dominantCoweightsEquivBoundedPartitions` and
  `Automorphic.DominantCauchy.dominantCoweightsEquivColBoundedPartitions` with bounded-row
  partitions, zero-padded coweight embedding `Automorphic.DominantCauchy.padCoweight`, and
  dominant Schur evaluation `Automorphic.DominantCauchy.coweightSchurEval` with determinant-twist
  scaling `Automorphic.DominantCauchy.coweightSchurEval_add_const`;
* **Unramified Rankin–Selberg Euler factors and rectangular Cauchy identities**:
  `Automorphic.DominantCauchy.rankinSelbergInvEuler` and
  `Automorphic.DominantCauchy.rankinSelbergEuler`, unit/inverse structure in `PowerSeries R`,
  the rectangular $\mathrm{GL}_n \times \mathrm{GL}_m$ (`m ≤ n`) Cauchy identity
  `Automorphic.DominantCauchy.rectangularDominantCauchy_mul_invEuler`, equal-rank JPSS
  $\mathrm{GL}_n \times \mathrm{GL}_n$ Cauchy identity
  `Automorphic.DominantCauchy.dominantCauchy_mul_rankinSelbergInvEuler`, and mirabolic JPSS
  $\mathrm{GL}_{m+1} \times \mathrm{GL}_m$ Cauchy identity
  `Automorphic.DominantCauchy.mirabolicDominantCauchy_mul_rankinSelbergInvEuler`;
* **Conjugate dual Cauchy identity and finite termination**:
  `Automorphic.DominantCauchy.dualCauchyEuler`, degree-$d$ and formal power series dual Cauchy
  identities `Automorphic.DominantCauchy.sum_aeval_schurPoly_mul_conjugate` and
  `Automorphic.DominantCauchy.mk_sum_schurPoly_mul_conjugate_eq_dualCauchyEuler`, and polynomial
  vanishing above degree $n m$ (`Automorphic.DominantCauchy.dualCauchy_eq_zero_of_mul_lt`);
* **Determinant stripping, the classical $\mathrm{GL}_2 \times \mathrm{GL}_2$ Ramanujan–Rankin–
  Selberg identity, and one-row sharpness**:
  general $\mathrm{GL}_{n+1}$ boundary/interior coweight splitting
  `Automorphic.DominantCauchy.one_sub_central_mul_dominantCauchy_succ`, the classical
  $\mathrm{GL}_2 \times \mathrm{GL}_2$ one-row identity
  `Automorphic.DominantCauchy.ramanujan_rankin_selberg_gl2`, non-equality sharpness theorems
  `Automorphic.DominantCauchy.oneRow_cauchy_ne_rankinSelbergEuler` and
  `Automorphic.DominantCauchy.oneRow_cauchy_ne_euler_of_units`, and concrete $n = 1, 2, 3$
  evaluations over $\mathbb{Z}$ and $\mathbb{Q}$.

## Main declarations

- `Automorphic.DominantCauchy.dominantCoweightsOfDeg`,
  `Automorphic.DominantCauchy.dominantCoweightsEquivBoundedPartitions`,
  `Automorphic.DominantCauchy.padCoweight`, `Automorphic.DominantCauchy.coweightSchurEval`
- `Automorphic.DominantCauchy.rankinSelbergInvEuler`,
  `Automorphic.DominantCauchy.rankinSelbergEuler`,
  `Automorphic.DominantCauchy.dominantCauchy_mul_rankinSelbergInvEuler`,
  `Automorphic.DominantCauchy.mirabolicDominantCauchy_mul_rankinSelbergInvEuler`
- `Automorphic.DominantCauchy.dualCauchyEuler`,
  `Automorphic.DominantCauchy.mk_sum_schurPoly_mul_conjugate_eq_dualCauchyEuler`
- `Automorphic.DominantCauchy.ramanujan_rankin_selberg_gl2`,
  `Automorphic.DominantCauchy.oneRow_cauchy_ne_rankinSelbergEuler`,
  `Automorphic.DominantCauchy.oneRow_cauchy_ne_euler_of_units`
-/

@[expose] public section

open Finset MvPolynomial

namespace Automorphic.DominantCauchy

/-! ### 1. Finite-degree dominant coweights, bounded partitions, and Schur evaluation -/

section DominantCoweights

/-- Finite slice of dominant polynomial coweights $\lambda = (\lambda_0 \ge \dots \ge
\lambda_{n-1} \ge 0)$ for $\mathrm{GL}_n$ of total degree $\sum_{i=0}^{n-1} \lambda_i = d$. -/
def dominantCoweightsOfDeg (n d : ℕ) : Finset (Fin n → ℕ) :=
  (Fintype.piFinset fun _ : Fin n => Finset.range (d + 1)).filter
    fun c => Antitone c ∧ ∑ i, c i = d

/-- Exact membership criterion for `dominantCoweightsOfDeg`: a tuple `c : Fin n → ℕ` belongs to
the degree-`d` slice if and only if it is weakly decreasing and sums to `d`. -/
@[scoped simp]
theorem mem_dominantCoweightsOfDeg_iff {n d : ℕ} {c : Fin n → ℕ} :
    c ∈ dominantCoweightsOfDeg n d ↔ Antitone c ∧ ∑ i, c i = d := by
  rw [dominantCoweightsOfDeg, Finset.mem_filter, Fintype.mem_piFinset]
  refine ⟨fun h => h.2, fun ⟨hanti, hsum⟩ => ⟨fun i => ?_, hanti, hsum⟩⟩
  rw [Finset.mem_range]
  have hle : c i ≤ ∑ j, c j :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  omega

/-- At degree `0`, the only dominant polynomial coweight of $\mathrm{GL}_n$ is the zero tuple. -/
@[simp]
theorem dominantCoweightsOfDeg_zero_right (n : ℕ) :
    dominantCoweightsOfDeg n 0 = {0} := by
  ext c
  rw [mem_dominantCoweightsOfDeg_iff, Finset.mem_singleton]
  refine ⟨fun ⟨_, hsum⟩ => ?_, fun hc => ?_⟩
  · funext i
    exact (Finset.sum_eq_zero_iff.mp hsum) i (Finset.mem_univ i)
  · subst hc
    exact ⟨fun _ _ _ => le_rfl, Finset.sum_const_zero⟩

/-- In rank `0`, there are no dominant polynomial coweights of positive degree `d + 1`. -/
@[simp]
theorem dominantCoweightsOfDeg_zero_left_succ (d : ℕ) :
    dominantCoweightsOfDeg 0 (d + 1) = ∅ := by
  ext c
  simp [mem_dominantCoweightsOfDeg_iff]

/-- Dominant weight in `TauCeti.DominantWeight n` attached to a nonnegative tuple `c : Fin n → ℕ`
via decreasing Weyl-orbit rearrangement `TauCeti.dominantWeightOf`. -/
noncomputable def toDominantWeight {n : ℕ} (c : Fin n → ℕ) : TauCeti.DominantWeight n :=
  TauCeti.dominantWeightOf fun i => (c i : ℤ)

/-- Every nonnegative coweight tuple maps to a polynomial dominant weight in
`TauCeti.DominantWeight n`. -/
theorem toDominantWeight_isPolynomial {n : ℕ} (c : Fin n → ℕ) :
    (toDominantWeight c).IsPolynomial := by
  rw [TauCeti.DominantWeight.isPolynomial_def]
  intro i
  rw [toDominantWeight, TauCeti.coe_dominantWeightOf, Function.comp_apply]
  exact Int.natCast_nonneg _

/-- On an antitone coweight `c : Fin n → ℕ`, the Young diagram of `toDominantWeight c` coincides
with `YoungDiagram.ofRowLensFin c hc`. -/
theorem shape_toDominantWeight_of_antitone {n : ℕ} {c : Fin n → ℕ} (hc : Antitone c) :
    (toDominantWeight c).shape = YoungDiagram.ofRowLensFin c hc := by
  have hd : toDominantWeight c =
      ⟨fun i => (c i : ℤ), fun _ _ h => Int.ofNat_le.mpr (hc h)⟩ := by
    simpa [toDominantWeight] using
      TauCeti.dominantWeightOf_coe ⟨fun i => (c i : ℤ), fun _ _ h => Int.ofNat_le.mpr (hc h)⟩
  rw [hd]
  refine YoungDiagram.rowLen_injective (funext fun i => ?_)
  by_cases hi : i < n
  · have h1 := TauCeti.DominantWeight.rowLen_shape
      ⟨fun j : Fin n => (c j : ℤ), fun _ _ h => Int.ofNat_le.mpr (hc h)⟩ ⟨i, hi⟩
    have h2 := YoungDiagram.rowLen_ofRowLensFin c hc ⟨i, hi⟩
    simp only [Int.toNat_natCast] at h1
    exact h1.trans h2.symm
  · have hge : n ≤ i := Nat.le_of_not_lt hi
    rw [TauCeti.DominantWeight.rowLen_shape_eq_zero_of_le _ hge,
      YoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le c hc hge]

/-- Zero-padded coweight embedding from `Fin m → ℕ` to `Fin n → ℕ` (extending by `0` on
coordinates `i ≥ m`, or truncating when `n ≤ m`). -/
def padCoweight (n : ℕ) {m : ℕ} (c : Fin m → ℕ) : Fin n → ℕ :=
  fun i => if h : (i : ℕ) < m then c ⟨i, h⟩ else 0

/-- Padding a coweight to its own rank `n` is the identity. -/
@[simp]
theorem padCoweight_self {n : ℕ} (c : Fin n → ℕ) : padCoweight n c = c := by
  funext i
  simp [padCoweight, i.isLt]

/-- Padding `c : Fin m → ℕ` to rank `m + 1` appends a single trailing zero `Fin.snoc c 0`. -/
theorem padCoweight_succ_eq_snoc {m : ℕ} (c : Fin m → ℕ) :
    padCoweight (m + 1) c = Fin.snoc c 0 := by
  funext i
  induction i using Fin.lastCases with
  | last => simp [padCoweight]
  | cast j => simp [padCoweight, j.isLt]

private theorem antitone_padCoweight (n : ℕ) {m : ℕ} {c : Fin m → ℕ} (hc : Antitone c) :
    Antitone (padCoweight n c) := by
  intro i j hij
  simp only [padCoweight]
  by_cases hj : (j : ℕ) < m
  · have hi : (i : ℕ) < m := Nat.lt_of_le_of_lt hij hj
    rw [dite_eq_left hj, dite_eq_left hi]
    exact hc hij
  · rw [dite_eq_right hj]
    exact Nat.zero_le _

private theorem antitone_snoc_zero {m : ℕ} {c : Fin m → ℕ} (hc : Antitone c) :
    Antitone (Fin.snoc c 0) := by
  rw [← padCoweight_succ_eq_snoc]
  exact antitone_padCoweight (m + 1) hc

private theorem ofRowLensFin_padCoweight {n m : ℕ} (hmn : m ≤ n) {c : Fin m → ℕ}
    (hc : Antitone c) :
    YoungDiagram.ofRowLensFin (padCoweight n c) (antitone_padCoweight n hc) =
      YoungDiagram.ofRowLensFin c hc := by
  refine YoungDiagram.rowLen_injective (funext fun i => ?_)
  by_cases him : i < m
  · have hin : i < n := Nat.lt_of_lt_of_le him hmn
    have h1 := YoungDiagram.rowLen_ofRowLensFin (padCoweight n c)
      (antitone_padCoweight n hc) ⟨i, hin⟩
    have h2 := YoungDiagram.rowLen_ofRowLensFin c hc ⟨i, him⟩
    simp only [padCoweight, him, ↓reduceDIte] at h1
    exact h1.trans h2.symm
  · have hge : m ≤ i := Nat.le_of_not_lt him
    rw [YoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le c hc hge]
    by_cases hin : i < n
    · have h1 := YoungDiagram.rowLen_ofRowLensFin (padCoweight n c)
        (antitone_padCoweight n hc) ⟨i, hin⟩
      simp only [padCoweight, him, ↓reduceDIte] at h1
      exact h1
    · exact YoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le _ _ (Nat.le_of_not_lt hin)

/-- Evaluation $s_\lambda(\alpha)$ of the $\mathrm{GL}_n$ Schur polynomial attached to the
dominant coweight `c : Fin n → ℕ` at Satake parameters `α : Fin n → R`. -/
noncomputable def coweightSchurEval {R : Type*} [CommSemiring R] {n : ℕ}
    (c : Fin n → ℕ) (α : Fin n → R) : R :=
  MvPolynomial.eval α (TauCeti.diagramSchurPoly n R (toDominantWeight c).shape)

/-- Explicit bijection between `dominantCoweightsOfDeg n d` and integer partitions of `d` having
at most `n` parts. -/
def dominantCoweightsEquivBoundedPartitions (n d : ℕ) :
    {c : Fin n → ℕ // c ∈ dominantCoweightsOfDeg n d} ≃
      {μ : d.Partition // μ.parts.card ≤ n} where
  toFun c :=
    ⟨(YoungDiagram.ofRowLensFin c.1 (mem_dominantCoweightsOfDeg_iff.mp c.2).1).toPartition
        (by
          rw [YoungDiagram.card_ofRowLensFin]
          exact (mem_dominantCoweightsOfDeg_iff.mp c.2).2),
      by
        rw [← YoungDiagram.colLen_zero_ofPartition, YoungDiagram.ofPartition_toPartition]
        exact YoungDiagram.colLen_zero_ofRowLensFin_le c.1
          (mem_dominantCoweightsOfDeg_iff.mp c.2).1⟩
  invFun μ :=
    ⟨fun i => (YoungDiagram.ofPartition μ.1).rowLen i, by
      rw [mem_dominantCoweightsOfDeg_iff]
      refine ⟨fun _ _ h => (YoungDiagram.ofPartition μ.1).rowLen_anti _ _ h, ?_⟩
      have hcol : (YoungDiagram.ofPartition μ.1).colLen 0 ≤ n := by
        rw [YoungDiagram.colLen_zero_ofPartition]
        exact μ.2
      rw [Fin.sum_univ_eq_sum_range (fun i => (YoungDiagram.ofPartition μ.1).rowLen i) n,
        ← YoungDiagram.card_eq_sum_range_rowLen _ hcol, YoungDiagram.card_ofPartition]⟩
  left_inv c := by
    apply Subtype.ext
    funext i
    dsimp only
    rw [YoungDiagram.ofPartition_toPartition, YoungDiagram.rowLen_ofRowLensFin]
  right_inv μ := by
    apply Subtype.ext
    apply YoungDiagram.ofPartition_injective
    dsimp only
    rw [YoungDiagram.ofPartition_toPartition]
    have hcol : (YoungDiagram.ofPartition μ.1).colLen 0 ≤ n := by
      rw [YoungDiagram.colLen_zero_ofPartition]
      exact μ.2
    exact YoungDiagram.ofRowLensFin_rowLen _ hcol

/-- Companion equivalence between `dominantCoweightsOfDeg n d` and partitions of `d` whose Young
diagram has first column of height `(YoungDiagram.ofPartition μ).colLen 0 ≤ n`. -/
def dominantCoweightsEquivColBoundedPartitions (n d : ℕ) :
    {c : Fin n → ℕ // c ∈ dominantCoweightsOfDeg n d} ≃
      {μ : d.Partition // (YoungDiagram.ofPartition μ).colLen 0 ≤ n} :=
  (dominantCoweightsEquivBoundedPartitions n d).trans
    (Equiv.subtypeEquivRight fun μ => by rw [YoungDiagram.colLen_zero_ofPartition])

/-- Inverse of `dominantCoweightsEquivBoundedPartitions` reads the first `n` row lengths of
`YoungDiagram.ofPartition μ`. -/
@[scoped simp]
theorem dominantCoweightsEquivBoundedPartitions_symm_coe {n d : ℕ}
    (μ : {μ : d.Partition // μ.parts.card ≤ n}) (i : Fin n) :
    ((dominantCoweightsEquivBoundedPartitions n d).symm μ).1 i =
      (YoungDiagram.ofPartition μ.1).rowLen i := rfl

/-- Young diagram of the partition associated to `c ∈ dominantCoweightsOfDeg n d`. -/
@[scoped simp]
theorem ofPartition_dominantCoweightsEquivBoundedPartitions {n d : ℕ}
    (c : {c : Fin n → ℕ // c ∈ dominantCoweightsOfDeg n d}) :
    YoungDiagram.ofPartition (dominantCoweightsEquivBoundedPartitions n d c).1 =
      YoungDiagram.ofRowLensFin c.1 (mem_dominantCoweightsOfDeg_iff.mp c.2).1 :=
  YoungDiagram.ofPartition_toPartition
    ((YoungDiagram.card_ofRowLensFin c.1 (mem_dominantCoweightsOfDeg_iff.mp c.2).1).trans
      (mem_dominantCoweightsOfDeg_iff.mp c.2).2)

end DominantCoweights

section SchurTruncation

variable {R : Type*} [CommSemiring R]

/-- On an antitone coweight `c`, `coweightSchurEval c α` evaluates `diagramSchurPoly` on the
row-length diagram `YoungDiagram.ofRowLensFin c hc`. -/
theorem coweightSchurEval_of_antitone {n : ℕ} {c : Fin n → ℕ} (hc : Antitone c)
    (α : Fin n → R) :
    coweightSchurEval c α =
      MvPolynomial.eval α (TauCeti.diagramSchurPoly n R (YoungDiagram.ofRowLensFin c hc)) := by
  rw [coweightSchurEval, shape_toDominantWeight_of_antitone hc]

/-- The Schur polynomial of the zero dominant coweight evaluates identically to `1`. -/
@[simp]
theorem coweightSchurEval_zero {n : ℕ} (α : Fin n → R) :
    coweightSchurEval (0 : Fin n → ℕ) α = 1 := by
  have hanti : Antitone (0 : Fin n → ℕ) := fun _ _ _ => le_rfl
  rw [coweightSchurEval_of_antitone hanti]
  have hbot : YoungDiagram.ofRowLensFin (0 : Fin n → ℕ) hanti = ⊥ := by
    refine YoungDiagram.rowLen_injective (funext fun i => ?_)
    rw [YoungDiagram.rowLen_bot]
    by_cases hi : i < n
    · exact YoungDiagram.rowLen_ofRowLensFin 0 hanti ⟨i, hi⟩
    · exact YoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le 0 hanti (Nat.le_of_not_lt hi)
  rw [hbot, TauCeti.diagramSchurPoly_bot, map_one]

/-- Zero-padding a dominant coweight from rank `m` to rank `n ≥ m` preserves its underlying Young
diagram and hence evaluates the same shape on `Fin n → R`. -/
theorem coweightSchurEval_padCoweight {n m : ℕ} (hmn : m ≤ n) {c : Fin m → ℕ}
    (hc : Antitone c) (α : Fin n → R) :
    coweightSchurEval (padCoweight n c) α =
      MvPolynomial.eval α (TauCeti.diagramSchurPoly n R (YoungDiagram.ofRowLensFin c hc)) := by
  rw [coweightSchurEval_of_antitone (antitone_padCoweight n hc), ofRowLensFin_padCoweight hmn hc]

/-- Appending a single zero `Fin.snoc c 0` to an antitone coweight `c : Fin m → ℕ` evaluates
`diagramSchurPoly (m + 1)` on the unpadded diagram `YoungDiagram.ofRowLensFin c hc`. -/
theorem coweightSchurEval_snoc_zero {m : ℕ} {c : Fin m → ℕ} (hc : Antitone c)
    (α : Fin (m + 1) → R) :
    coweightSchurEval (Fin.snoc c 0) α =
      MvPolynomial.eval α
        (TauCeti.diagramSchurPoly (m + 1) R (YoungDiagram.ofRowLensFin c hc)) := by
  rw [← padCoweight_succ_eq_snoc]
  exact coweightSchurEval_padCoweight (Nat.le_succ m) hc α

/-- For any partition `μ` of `d` with at most `n` parts, `aeval α (schurPoly (Fin n) R μ)` equals
`coweightSchurEval` at the row-length dominant coweight of `μ`. -/
theorem aeval_schurPoly_eq_coweightSchurEval {n d : ℕ} {μ : d.Partition}
    (hμ : μ.parts.card ≤ n) (α : Fin n → R) :
    MvPolynomial.aeval α (TauCeti.schurPoly (Fin n) R μ) =
      coweightSchurEval (fun i : Fin n => (YoungDiagram.ofPartition μ).rowLen i) α := by
  have hanti : Antitone (fun i : Fin n => (YoungDiagram.ofPartition μ).rowLen i) :=
    fun _ _ h => (YoungDiagram.ofPartition μ).rowLen_anti _ _ h
  have hcol : (YoungDiagram.ofPartition μ).colLen 0 ≤ n := by
    rw [YoungDiagram.colLen_zero_ofPartition]
    exact hμ
  rw [MvPolynomial.aeval_eq_eval, TauCeti.schurPoly_eq_rename, TauCeti.rename_diagramSchurPoly,
    coweightSchurEval_of_antitone hanti, YoungDiagram.ofRowLensFin_rowLen _ hcol]

/-- **Rank-truncation vanishing**: when `μ.parts.card > min n m`, the product of Schur
evaluations `s_μ(α) s_μ(β)` on `Fin n` and `Fin m` vanishes over every commutative semiring. -/
theorem aeval_schurPoly_mul_eq_zero_of_min_lt {n m d : ℕ} (α : Fin n → R) (β : Fin m → R)
    {μ : d.Partition} (hμ : min n m < μ.parts.card) :
    MvPolynomial.aeval α (TauCeti.schurPoly (Fin n) R μ) *
      MvPolynomial.aeval β (TauCeti.schurPoly (Fin m) R μ) = 0 := by
  rcases min_lt_iff.mp hμ with hn | hm
  · have hz : TauCeti.schurPoly (Fin n) R μ = 0 :=
      TauCeti.schurPoly_eq_zero_of_card_lt μ (by simpa using hn)
    rw [hz, map_zero, zero_mul]
  · have hz : TauCeti.schurPoly (Fin m) R μ = 0 :=
      TauCeti.schurPoly_eq_zero_of_card_lt μ (by simpa using hm)
    rw [hz, map_zero, mul_zero]

/-- For `μ.parts.card ≤ m ≤ n`, the rectangular Schur product `s_μ(α) s_μ(β)` matches the
dominant-coweight evaluation with zero-padding `padCoweight n c` on `α`. -/
theorem aeval_schurPoly_mul_eq_coweightSchurEval_pad {n m d : ℕ} (hmn : m ≤ n)
    (α : Fin n → R) (β : Fin m → R) {μ : d.Partition} (hμ : μ.parts.card ≤ m) :
    MvPolynomial.aeval α (TauCeti.schurPoly (Fin n) R μ) *
        MvPolynomial.aeval β (TauCeti.schurPoly (Fin m) R μ) =
      coweightSchurEval
          (padCoweight n (fun i : Fin m => (YoungDiagram.ofPartition μ).rowLen i)) α *
        coweightSchurEval (fun i : Fin m => (YoungDiagram.ofPartition μ).rowLen i) β := by
  have hanti : Antitone (fun i : Fin m => (YoungDiagram.ofPartition μ).rowLen i) :=
    fun _ _ h => (YoungDiagram.ofPartition μ).rowLen_anti _ _ h
  have hcol : (YoungDiagram.ofPartition μ).colLen 0 ≤ m := by
    rw [YoungDiagram.colLen_zero_ofPartition]
    exact hμ
  rw [aeval_schurPoly_eq_coweightSchurEval hμ β,
    aeval_schurPoly_eq_coweightSchurEval (hμ.trans hmn) α,
    coweightSchurEval_padCoweight hmn hanti α, YoungDiagram.ofRowLensFin_rowLen _ hcol,
    ← aeval_schurPoly_eq_coweightSchurEval (hμ.trans hmn) α,
    MvPolynomial.aeval_eq_eval, TauCeti.schurPoly_eq_rename, TauCeti.rename_diagramSchurPoly]

/-- **Determinant-twist multiplicativity**: shifting every coordinate of an antitone coweight `c`
by `k` multiplies `coweightSchurEval` by the $k$-th power of the central determinant
$\prod_{i=0}^{n-1} \alpha_i$. -/
theorem coweightSchurEval_add_const {n : ℕ} {c : Fin n → ℕ} (hc : Antitone c) (k : ℕ)
    (α : Fin n → R) :
    coweightSchurEval (fun i => c i + k) α =
      (∏ i, α i) ^ k * coweightSchurEval c α := by
  have hc' : Antitone (fun i => c i + k) := fun _ _ h => Nat.add_le_add_right (hc h) k
  rw [coweightSchurEval_of_antitone hc', coweightSchurEval_of_antitone hc]
  have hpol := TauCeti.diagramSchurPoly_eq_prod_X_pow_mul_of_rowLen_eq_add R
    (YoungDiagram.colLen_zero_ofRowLensFin_le c hc)
    (YoungDiagram.colLen_zero_ofRowLensFin_le _ hc')
    (fun j hj => by
      have h1 := YoungDiagram.rowLen_ofRowLensFin (fun i => c i + k) hc' ⟨j, hj⟩
      have h2 := YoungDiagram.rowLen_ofRowLensFin c hc ⟨j, hj⟩
      exact h1.trans (congrArg (· + k) h2.symm))
  rw [hpol, map_mul, map_pow, map_prod]
  simp only [MvPolynomial.eval_X]

/-- **One-row dominant coweight evaluation**: for $n \ge 1$, the symmetric-power coweight
`padCoweight n ![d]` evaluates to the degree-`d` complete homogeneous symmetric polynomial
`hsymm (Fin n) R d` at `α`. -/
theorem coweightSchurEval_oneRow {n : ℕ} (hn : 1 ≤ n) (d : ℕ) (α : Fin n → R) :
    coweightSchurEval (padCoweight n ![d]) α =
      MvPolynomial.eval α (MvPolynomial.hsymm (Fin n) R d) := by
  have hanti1 : Antitone (![d] : Fin 1 → ℕ) := fun i j _ => by
    fin_cases i
    fin_cases j
    exact le_rfl
  rw [coweightSchurEval_padCoweight hn hanti1 α]
  have hcol : (YoungDiagram.ofRowLensFin ![d] hanti1).colLen 0 ≤ 1 :=
    YoungDiagram.colLen_zero_ofRowLensFin_le ![d] hanti1
  have hcard : (YoungDiagram.ofRowLensFin ![d] hanti1).card = d := by
    rw [YoungDiagram.card_ofRowLensFin]
    simp
  rw [TauCeti.diagramSchurPoly_eq_hsymm_of_colLen_le_one hcol, hcard]

/-- In rank `2`, the one-row Schur polynomial $s_{(d, 0)}(\alpha_0, \alpha_1)$ equals the
classical $\mathrm{Sym}^d$ Hecke eigenvalue sum $\sum_{i=0}^d \alpha_0^i \alpha_1^{d - i}$. -/
theorem coweightSchurEval_oneRow_fin_two (d : ℕ) (α : Fin 2 → R) :
    coweightSchurEval ![d, 0] α = ∑ i ∈ Finset.range (d + 1), α 0 ^ i * α 1 ^ (d - i) := by
  have hpad : padCoweight 2 ![d] = ![d, 0] := by
    rw [padCoweight_succ_eq_snoc]
    funext i
    fin_cases i
    · rfl
    · rfl
  rw [← hpad, coweightSchurEval_oneRow (by decide : 1 ≤ 2) d α, TauCeti.eval_hsymm_fin_two]

/-- **One-column dominant coweight evaluation**: for $k \le n$, the exterior-power coweight
`padCoweight n (fun _ : Fin k => 1)` evaluates to the $k$-th elementary symmetric polynomial
`esymm (Fin n) R k` at `α`. -/
theorem coweightSchurEval_oneCol {n k : ℕ} (hkn : k ≤ n) (α : Fin n → R) :
    coweightSchurEval (padCoweight n (fun _ : Fin k => 1)) α =
      MvPolynomial.eval α (MvPolynomial.esymm (Fin n) R k) := by
  have hanti1 : Antitone (fun _ : Fin k => 1) := fun _ _ _ => le_rfl
  rw [coweightSchurEval_padCoweight hkn hanti1 α]
  have hrow : (YoungDiagram.ofRowLensFin (fun _ : Fin k => 1) hanti1).rowLen 0 ≤ 1 := by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · rw [YoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le _ _ le_rfl]
      exact Nat.zero_le 1
    · exact le_of_eq (YoungDiagram.rowLen_ofRowLensFin (fun _ : Fin k => 1) hanti1 ⟨0, hk⟩)
  have hcard : (YoungDiagram.ofRowLensFin (fun _ : Fin k => 1) hanti1).card = k := by
    rw [YoungDiagram.card_ofRowLensFin, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, mul_one]
  rw [TauCeti.diagramSchurPoly_eq_esymm_of_rowLen_le_one hrow, hcard]

end SchurTruncation

/-! ### 2. Unramified Rankin–Selberg Euler factors and dominant-coweight Cauchy identities -/

section RankinSelbergCauchy

variable {R : Type*} [CommRing R]

/-- Inverse unramified local Rankin–Selberg Euler polynomial
$\prod_{i=0}^{n-1} \prod_{j=0}^{m-1} (1 - \alpha_i \beta_j X)$ in `PowerSeries R`. -/
noncomputable def rankinSelbergInvEuler {n m : ℕ} (α : Fin n → R) (β : Fin m → R) :
    PowerSeries R :=
  ∏ i : Fin n, ∏ j : Fin m, (1 - PowerSeries.C (α i * β j) * PowerSeries.X)

/-- Unramified local Rankin–Selberg Euler series
$\prod_{i=0}^{n-1} \prod_{j=0}^{m-1} \sum_{k \ge 0} (\alpha_i \beta_j)^k X^k$ in
`PowerSeries R`. -/
noncomputable def rankinSelbergEuler {n m : ℕ} (α : Fin n → R) (β : Fin m → R) :
    PowerSeries R :=
  ∏ i : Fin n, ∏ j : Fin m, PowerSeries.mk (fun k => (α i * β j) ^ k)

/-- Constant coefficient of `rankinSelbergInvEuler α β` is `1`. -/
@[scoped simp]
theorem constantCoeff_rankinSelbergInvEuler {n m : ℕ} (α : Fin n → R) (β : Fin m → R) :
    PowerSeries.constantCoeff (rankinSelbergInvEuler α β) = 1 := by
  rw [rankinSelbergInvEuler, map_prod]
  refine Finset.prod_eq_one fun i _ => ?_
  rw [map_prod]
  refine Finset.prod_eq_one fun j _ => ?_
  simp

/-- Constant coefficient of `rankinSelbergEuler α β` is `1`. -/
@[scoped simp]
theorem constantCoeff_rankinSelbergEuler {n m : ℕ} (α : Fin n → R) (β : Fin m → R) :
    PowerSeries.constantCoeff (rankinSelbergEuler α β) = 1 := by
  rw [rankinSelbergEuler, map_prod]
  refine Finset.prod_eq_one fun i _ => ?_
  rw [map_prod]
  refine Finset.prod_eq_one fun j _ => ?_
  simp

/-- `rankinSelbergEuler α β` is a left inverse to `rankinSelbergInvEuler α β` in
`PowerSeries R`. -/
@[scoped simp]
theorem rankinSelbergEuler_mul_invEuler {n m : ℕ} (α : Fin n → R) (β : Fin m → R) :
    rankinSelbergEuler α β * rankinSelbergInvEuler α β = 1 := by
  rw [rankinSelbergEuler, rankinSelbergInvEuler, ← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun i _ => ?_
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun j _ => ?_
  exact TauCeti.powerSeries_mk_pow_mul_one_sub_C_mul_X_eq_one (α i * β j)

/-- `rankinSelbergEuler α β` is a right inverse to `rankinSelbergInvEuler α β` in
`PowerSeries R`. -/
@[scoped simp]
theorem rankinSelbergInvEuler_mul_euler {n m : ℕ} (α : Fin n → R) (β : Fin m → R) :
    rankinSelbergInvEuler α β * rankinSelbergEuler α β = 1 := by
  rw [mul_comm, rankinSelbergEuler_mul_invEuler]

/-- The inverse local Rankin–Selberg Euler polynomial is a unit in `PowerSeries R` for all
parameters `α : Fin n → R` and `β : Fin m → R`. -/
theorem isUnit_rankinSelbergInvEuler {n m : ℕ} (α : Fin n → R) (β : Fin m → R) :
    IsUnit (rankinSelbergInvEuler α β) :=
  IsUnit.of_mul_eq_one (rankinSelbergEuler α β) (rankinSelbergInvEuler_mul_euler α β)

/-- `Ring.inverse` of `rankinSelbergInvEuler α β` in `PowerSeries R` equals the geometric
Euler product `rankinSelbergEuler α β`. -/
theorem ringInverse_rankinSelbergInvEuler {n m : ℕ} (α : Fin n → R) (β : Fin m → R) :
    Ring.inverse (rankinSelbergInvEuler α β) = rankinSelbergEuler α β := by
  let u : (PowerSeries R)ˣ :=
    Units.mkOfMulEqOne (rankinSelbergInvEuler α β) (rankinSelbergEuler α β)
      (rankinSelbergInvEuler_mul_euler α β)
  have hu : (u : PowerSeries R) = rankinSelbergInvEuler α β := rfl
  have hinv : (↑u⁻¹ : PowerSeries R) = rankinSelbergEuler α β := rfl
  rw [← hu, Ring.inverse_unit, hinv]

/-- `PowerSeries.invOfUnit` of `rankinSelbergInvEuler α β` (with constant-term unit `1`) equals
`rankinSelbergEuler α β`. -/
theorem invOfUnit_rankinSelbergInvEuler {n m : ℕ} (α : Fin n → R) (β : Fin m → R) :
    PowerSeries.invOfUnit (rankinSelbergInvEuler α β) 1 = rankinSelbergEuler α β :=
  (left_inv_eq_right_inv (rankinSelbergEuler_mul_invEuler α β)
    (PowerSeries.mul_invOfUnit _ _ (constantCoeff_rankinSelbergInvEuler α β))).symm

/-- `rankinSelbergEuler α β` factors as the product over all pairs `(i, j)` of
`Ring.inverse (1 - C (α i * β j) * X)` in `PowerSeries R`. -/
theorem rankinSelbergEuler_eq_prod_ringInverse {n m : ℕ} (α : Fin n → R) (β : Fin m → R) :
    rankinSelbergEuler α β =
      ∏ i : Fin n, ∏ j : Fin m,
        Ring.inverse (1 - PowerSeries.C (α i * β j) * PowerSeries.X) := by
  rw [rankinSelbergEuler]
  refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => ?_
  let u : (PowerSeries R)ˣ :=
    Units.mkOfMulEqOne (1 - PowerSeries.C (α i * β j) * PowerSeries.X)
      (PowerSeries.mk fun k => (α i * β j) ^ k)
      (by
        rw [mul_comm]
        exact TauCeti.powerSeries_mk_pow_mul_one_sub_C_mul_X_eq_one (α i * β j))
  have hu : (u : PowerSeries R) = 1 - PowerSeries.C (α i * β j) * PowerSeries.X := rfl
  have hinv : (↑u⁻¹ : PowerSeries R) = PowerSeries.mk (fun k => (α i * β j) ^ k) := rfl
  rw [← hu, Ring.inverse_unit, hinv]

/-- Degree-`d` truncation of the partition Cauchy sum to `dominantCoweightsOfDeg m d` for
`m ≤ n`. -/
theorem sum_dominantCoweights_pad_eq_sum_partition {n m : ℕ} (hmn : m ≤ n)
    (α : Fin n → R) (β : Fin m → R) (d : ℕ) :
    (∑ c ∈ dominantCoweightsOfDeg m d,
        coweightSchurEval (padCoweight n c) α * coweightSchurEval c β) =
      ∑ μ : d.Partition,
        MvPolynomial.aeval α (TauCeti.schurPoly (Fin n) R μ) *
          MvPolynomial.aeval β (TauCeti.schurPoly (Fin m) R μ) := by
  classical
  rw [← Fintype.sum_subtype_add_sum_subtype (fun μ : d.Partition => μ.parts.card ≤ m)]
  have htail : (∑ μ : {μ : d.Partition // ¬ μ.parts.card ≤ m},
      MvPolynomial.aeval α (TauCeti.schurPoly (Fin n) R μ.1) *
        MvPolynomial.aeval β (TauCeti.schurPoly (Fin m) R μ.1)) = 0 := by
    refine Finset.sum_eq_zero fun μ _ => ?_
    have hlt : min n m < μ.1.parts.card := (min_le_right n m).trans_lt (Nat.lt_of_not_le μ.2)
    exact aeval_schurPoly_mul_eq_zero_of_min_lt α β hlt
  rw [htail, add_zero, ← Finset.sum_coe_sort (dominantCoweightsOfDeg m d)]
  refine Fintype.sum_equiv (dominantCoweightsEquivBoundedPartitions m d) _ _ fun c => ?_
  have hrow : (fun i : Fin m =>
      (YoungDiagram.ofPartition (dominantCoweightsEquivBoundedPartitions m d c).1).rowLen i) =
      c.1 :=
    congrArg Subtype.val ((dominantCoweightsEquivBoundedPartitions m d).left_inv c)
  rw [aeval_schurPoly_mul_eq_coweightSchurEval_pad hmn α β
    (dominantCoweightsEquivBoundedPartitions m d c).2, hrow]

/-- **Rectangular $\mathrm{GL}_n \times \mathrm{GL}_m$ Dominant-Coweight Cauchy Identity**
(`m ≤ n`), equating the zero-padded dominant-coweight series to `rankinSelbergEuler α β`. -/
theorem rectangularDominantCauchy_eq_euler {n m : ℕ} (hmn : m ≤ n)
    (α : Fin n → R) (β : Fin m → R) :
    PowerSeries.mk (fun d => ∑ c ∈ dominantCoweightsOfDeg m d,
        coweightSchurEval (padCoweight n c) α * coweightSchurEval c β) =
      rankinSelbergEuler α β := by
  simp only [sum_dominantCoweights_pad_eq_sum_partition hmn α β]
  rw [TauCeti.mk_sum_aeval_schurPoly_mul_aeval_schurPoly, rankinSelbergEuler]

/-- **Rectangular $\mathrm{GL}_n \times \mathrm{GL}_m$ Dominant-Coweight Cauchy Identity**
(`m ≤ n`), in multiplicative Euler-polynomial form `(...) * rankinSelbergInvEuler α β = 1`. -/
theorem rectangularDominantCauchy_mul_invEuler {n m : ℕ} (hmn : m ≤ n)
    (α : Fin n → R) (β : Fin m → R) :
    PowerSeries.mk (fun d => ∑ c ∈ dominantCoweightsOfDeg m d,
        coweightSchurEval (padCoweight n c) α * coweightSchurEval c β) *
      rankinSelbergInvEuler α β = 1 := by
  rw [rectangularDominantCauchy_eq_euler hmn α β, rankinSelbergEuler_mul_invEuler]

/-- **Equal-Rank $\mathrm{GL}_n \times \mathrm{GL}_n$ Dominant-Coweight Cauchy Identity**:
the generating series of `coweightSchurEval c α * coweightSchurEval c β` over
`dominantCoweightsOfDeg n d` equals `rankinSelbergEuler α β`. -/
theorem dominantCauchy_eq_rankinSelbergEuler {n : ℕ} (α β : Fin n → R) :
    PowerSeries.mk (fun d => ∑ c ∈ dominantCoweightsOfDeg n d,
        coweightSchurEval c α * coweightSchurEval c β) =
      rankinSelbergEuler α β := by
  simpa only [padCoweight_self] using rectangularDominantCauchy_eq_euler le_rfl α β

/-- **Equal-Rank $\mathrm{GL}_n \times \mathrm{GL}_n$ Dominant-Coweight Cauchy Identity**
(multiplicative JPSS unramified Euler-polynomial form). -/
theorem dominantCauchy_mul_rankinSelbergInvEuler {n : ℕ} (α β : Fin n → R) :
    PowerSeries.mk (fun d => ∑ c ∈ dominantCoweightsOfDeg n d,
        coweightSchurEval c α * coweightSchurEval c β) *
      rankinSelbergInvEuler α β = 1 := by
  rw [dominantCauchy_eq_rankinSelbergEuler, rankinSelbergEuler_mul_invEuler]

/-- **Equal-Rank $\mathrm{GL}_n \times \mathrm{GL}_n$ Dominant-Coweight Cauchy Identity**
as the product of `Ring.inverse (1 - C (α i * β j) * X)` in `PowerSeries R`. -/
theorem dominantCauchy_eq_prod_ringInverse {n : ℕ} (α β : Fin n → R) :
    PowerSeries.mk (fun d => ∑ c ∈ dominantCoweightsOfDeg n d,
        coweightSchurEval c α * coweightSchurEval c β) =
      ∏ i : Fin n, ∏ j : Fin n,
        Ring.inverse (1 - PowerSeries.C (α i * β j) * PowerSeries.X) := by
  rw [dominantCauchy_eq_rankinSelbergEuler, rankinSelbergEuler_eq_prod_ringInverse]

/-- **Mirabolic $\mathrm{GL}_{m+1} \times \mathrm{GL}_m$ Dominant-Coweight Cauchy Identity**:
the generating series of `coweightSchurEval (Fin.snoc μ 0) α * coweightSchurEval μ β` over
`dominantCoweightsOfDeg m d` equals `rankinSelbergEuler α β`. -/
theorem mirabolicDominantCauchy_eq_rankinSelbergEuler {m : ℕ}
    (α : Fin (m + 1) → R) (β : Fin m → R) :
    PowerSeries.mk (fun d => ∑ μ ∈ dominantCoweightsOfDeg m d,
        coweightSchurEval (Fin.snoc μ 0) α * coweightSchurEval μ β) =
      rankinSelbergEuler α β := by
  simpa only [padCoweight_succ_eq_snoc] using
    rectangularDominantCauchy_eq_euler (Nat.le_succ m) α β

/-- **Mirabolic $\mathrm{GL}_{m+1} \times \mathrm{GL}_m$ Dominant-Coweight Cauchy Identity**
(multiplicative JPSS mirabolic Euler-polynomial form). -/
theorem mirabolicDominantCauchy_mul_rankinSelbergInvEuler {m : ℕ}
    (α : Fin (m + 1) → R) (β : Fin m → R) :
    PowerSeries.mk (fun d => ∑ μ ∈ dominantCoweightsOfDeg m d,
        coweightSchurEval (Fin.snoc μ 0) α * coweightSchurEval μ β) *
      rankinSelbergInvEuler α β = 1 := by
  rw [mirabolicDominantCauchy_eq_rankinSelbergEuler, rankinSelbergEuler_mul_invEuler]

end RankinSelbergCauchy

/-! ### 3. Conjugate dual Cauchy identity and finite termination -/

section DualCauchy

/-- Dual Cauchy Euler polynomial $\prod_{i=0}^{n-1} \prod_{j=0}^{m-1} (1 + \alpha_i \beta_j X)$
in `PowerSeries R`. -/
noncomputable def dualCauchyEuler {R : Type*} [CommRing R] {n m : ℕ}
    (α : Fin n → R) (β : Fin m → R) : PowerSeries R :=
  ∏ i : Fin n, ∏ j : Fin m, (1 + PowerSeries.C (α i * β j) * PowerSeries.X)

private theorem mk_aeval_esymm_eq_prod_one_add {σ R S : Type*} [Fintype σ]
    [CommSemiring R] [CommSemiring S] [Algebra R S] (ψ : σ → S) :
    PowerSeries.mk (fun d => MvPolynomial.aeval ψ (MvPolynomial.esymm σ R d)) =
      ∏ i : σ, (1 + PowerSeries.C (ψ i) * PowerSeries.X) := by
  have h := congrArg (PowerSeries.map (MvPolynomial.aeval ψ).toRingHom)
    (TauCeti.mk_esymm_eq_prod_one_add_X (σ := σ) R)
  simp only [map_prod, map_add, map_one, map_mul, PowerSeries.map_C, PowerSeries.map_X,
    AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_X] at h
  rw [← h]
  ext d
  rw [PowerSeries.coeff_mk, PowerSeries.coeff_map, RingHom.coe_coe, PowerSeries.coeff_mk]

private theorem aeval_esymm_prod_eq_sum_finsuppAntidiag {σ τ R S : Type*}
    [Fintype σ] [DecidableEq σ] [Fintype τ]
    [CommSemiring R] [CommSemiring S] [Algebra R S]
    (f : σ → S) (g : τ → S) (d : ℕ) :
    MvPolynomial.aeval (fun p : σ × τ => f p.1 * g p.2) (MvPolynomial.esymm (σ × τ) R d) =
      ∑ l ∈ Finset.finsuppAntidiag Finset.univ d,
        ∏ i, f i ^ l i * MvPolynomial.aeval g (MvPolynomial.esymm τ R (l i)) := by
  have hscale (i : σ) (k : ℕ) : f i ^ k * MvPolynomial.aeval g (MvPolynomial.esymm τ R k) =
      MvPolynomial.aeval (fun j => f i * g j) (MvPolynomial.esymm τ R k) := by
    simpa only [MvPolynomial.aeval_def] using
      ((MvPolynomial.isHomogeneous_esymm k).eval₂_const_mul (algebraMap R S) g (f i)).symm
  have h : PowerSeries.mk (fun k => MvPolynomial.aeval (fun p : σ × τ => f p.1 * g p.2)
      (MvPolynomial.esymm (σ × τ) R k)) =
      ∏ i, PowerSeries.mk fun k => f i ^ k * MvPolynomial.aeval g (MvPolynomial.esymm τ R k) := by
    simp only [hscale, mk_aeval_esymm_eq_prod_one_add, Fintype.prod_prod_type]
  simpa only [PowerSeries.coeff_mk, PowerSeries.coeff_prod] using
    congrArg (PowerSeries.coeff d) h

private theorem prod_esymm_eq_sum_card_smul {τ R : Type*} [Fintype τ] [CommSemiring R] :
    ∀ (k : ℕ) (c : Fin k → ℕ) (d : ℕ), ∑ i, c i = d →
      ∏ i, MvPolynomial.esymm τ R (c i) = ∑ μ : d.Partition,
        (Nat.card {T : TauCeti.BoundedSSYT k (YoungDiagram.ofPartition μ) //
            ⇑(TauCeti.BoundedSSYT.weight T) = c} : R) •
          TauCeti.schurPoly τ R μ.conjugate
  | 0, c, d, hc => by
    rw [Fin.sum_univ_zero] at hc
    subst hc
    have hbot : YoungDiagram.ofPartition (default : Nat.Partition 0) = ⊥ :=
      YoungDiagram.ext ((Finset.card_eq_zero.mp (YoungDiagram.card_ofPartition _)).trans
        YoungDiagram.cells_bot.symm)
    have hcard : Nat.card {T : TauCeti.BoundedSSYT 0
        (YoungDiagram.ofPartition (default : Nat.Partition 0)) //
          ⇑(TauCeti.BoundedSSYT.weight T) = c} = 1 := by
      rw [hbot, Nat.card_eq_one_iff_unique]
      exact ⟨⟨fun T T' => Subtype.ext (Subsingleton.elim _ _)⟩,
        ⟨⟨default, Subsingleton.elim _ _⟩⟩⟩
    rw [Fin.prod_univ_zero, Fintype.sum_unique, hcard, TauCeti.schurPoly_partition_zero,
      Nat.cast_one, one_smul]
  | k + 1, c, d, hc => by
    classical
    rw [Fin.sum_univ_castSucc] at hc
    subst hc
    have hpieri (ν : (∑ i : Fin k, c i.castSucc).Partition) :
        MvPolynomial.esymm τ R (c (Fin.last k)) * TauCeti.schurPoly τ R ν.conjugate =
          ∑ μ ∈ Finset.univ.filter
              (fun μ : (∑ i : Fin k, c i.castSucc + c (Fin.last k)).Partition =>
                (YoungDiagram.ofPartition μ).InterlacedBy (YoungDiagram.ofPartition ν)),
            TauCeti.schurPoly τ R μ.conjugate := by
      rw [TauCeti.esymm_mul_schurPoly, Finset.sum_filter, Finset.sum_filter]
      symm
      have einv : Function.Involutive
          (Nat.Partition.conjugate (n := ∑ i : Fin k, c i.castSucc + c (Fin.last k))) :=
        Nat.Partition.conjugate_conjugate
      refine Fintype.sum_bijective _ einv.bijective _ _ fun μ => ?_
      refine if_congr ?_ rfl rfl
      rw [YoungDiagram.isVerticalStrip_iff_interlacedBy_transpose,
        YoungDiagram.ofPartition_conjugate, YoungDiagram.ofPartition_conjugate,
        YoungDiagram.transpose_transpose, YoungDiagram.transpose_transpose]
    have hbranch (μ : (∑ i : Fin k, c i.castSucc + c (Fin.last k)).Partition) :
        Nat.card {T : TauCeti.BoundedSSYT (k + 1) (YoungDiagram.ofPartition μ) //
            ⇑(TauCeti.BoundedSSYT.weight T) = c} =
          ∑ ν ∈ Finset.univ.filter (fun ν : (∑ i : Fin k, c i.castSucc).Partition =>
              (YoungDiagram.ofPartition μ).InterlacedBy (YoungDiagram.ofPartition ν)),
            Nat.card {T : TauCeti.BoundedSSYT k (YoungDiagram.ofPartition ν) //
              ⇑(TauCeti.BoundedSSYT.weight T) = fun i => c i.castSucc} := by
      rw [TauCeti.BoundedSSYT.card_weight_eq_sum_interlacingShapes]
      symm
      refine Finset.sum_bij_ne_zero (fun ν _ _ => YoungDiagram.ofPartition ν)
        (fun ν hν hne => ?_)
        (fun ν₁ _ _ ν₂ _ _ h => YoungDiagram.ofPartition_injective h)
        (fun ν hν hne => ?_) fun _ _ _ => rfl
      · refine Finset.mem_filter.mpr ⟨YoungDiagram.mem_interlacingShapes.mpr
          ⟨(Finset.mem_filter.mp hν).2, not_lt.mp fun hlt => hne ?_⟩, ?_⟩
        · have := TauCeti.BoundedSSYT.isEmpty_of_lt_colLen hlt
          exact Nat.card_of_isEmpty
        · rw [YoungDiagram.card_ofPartition, YoungDiagram.card_ofPartition]
      · obtain ⟨hν, hcard⟩ := Finset.mem_filter.mp hν
        have hn : ν.card = ∑ i : Fin k, c i.castSucc := by
          rw [YoungDiagram.card_ofPartition] at hcard
          omega
        refine ⟨ν.toPartition hn, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_, ?_⟩
        · rw [YoungDiagram.ofPartition_toPartition]
          exact (YoungDiagram.mem_interlacingShapes.mp hν).1
        · rwa [YoungDiagram.ofPartition_toPartition]
        · exact YoungDiagram.ofPartition_toPartition hn
    rw [Fin.prod_univ_castSucc, prod_esymm_eq_sum_card_smul k _ _ rfl, mul_comm, Finset.mul_sum]
    simp_rw [mul_smul_comm, hpieri, Finset.smul_sum, Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [hbranch, Nat.cast_sum, sum_smul, Finset.sum_filter]

private theorem prod_esymm_eq_sum_coeff_schurPoly_smul_conjugate {σ τ R : Type*}
    [Fintype σ] [Fintype τ] [CommSemiring R] {d : ℕ} {l : σ →₀ ℕ} (hl : l.degree = d) :
    ∏ i, MvPolynomial.esymm τ R (l i) =
      ∑ μ : d.Partition, (TauCeti.schurPoly σ R μ).coeff l • TauCeti.schurPoly τ R μ.conjugate := by
  let e := Fintype.equivFin σ
  have hdeg : (Finsupp.equivMapDomain e l).degree = d := by
    rw [Finsupp.degree_eq_sum, ← hl, Finsupp.degree_eq_sum]
    exact Fintype.sum_equiv e.symm _ _ fun i => by simp
  have hsum : ∑ i, Finsupp.equivMapDomain e l i = d :=
    (Finsupp.degree_eq_sum _).symm.trans hdeg
  rw [Fintype.prod_equiv e _ (fun i => MvPolynomial.esymm τ R (Finsupp.equivMapDomain e l i))
      fun i => by simp,
    prod_esymm_eq_sum_card_smul (Fintype.card σ) _ d hsum]
  refine Finset.sum_congr rfl fun μ _ => ?_
  have hcard : Nat.card {T : TauCeti.BoundedSSYT (Fintype.card σ) (YoungDiagram.ofPartition μ) //
      ⇑(TauCeti.BoundedSSYT.weight T) = ⇑(Finsupp.equivMapDomain e l)} =
      TauCeti.diagramKostkaNumber (YoungDiagram.ofPartition μ)
        (Finsupp.mapDomain Fin.val (Finsupp.equivMapDomain e l)) := by
    rw [← TauCeti.BoundedSSYT.card_weight_eq]
    exact Nat.card_congr (Equiv.subtypeEquivRight fun T => DFunLike.coe_fn_eq)
  rw [hcard, TauCeti.coeff_schurPoly, Finsupp.equivMapDomain_eq_mapDomain,
    ← Finsupp.mapDomain_comp, Function.comp_def]

/-- **Conjugate Dual Cauchy Identity in degree `d`**: for any finite alphabets `σ, τ` and
families `f : σ → S`, `g : τ → S`,
$\sum_{\mu \vdash d} s_\mu(f)\,s_{\mu'}(g) = e_d(f_i g_j)$. -/
theorem sum_aeval_schurPoly_mul_conjugate {σ τ R S : Type*}
    [Fintype σ] [Fintype τ] [CommSemiring R] [CommSemiring S] [Algebra R S]
    (f : σ → S) (g : τ → S) (d : ℕ) :
    ∑ μ : d.Partition, MvPolynomial.aeval f (TauCeti.schurPoly σ R μ) *
        MvPolynomial.aeval g (TauCeti.schurPoly τ R μ.conjugate) =
      MvPolynomial.aeval (fun p : σ × τ => f p.1 * g p.2) (MvPolynomial.esymm (σ × τ) R d) := by
  classical
  rw [aeval_esymm_prod_eq_sum_finsuppAntidiag]
  have h (l : σ →₀ ℕ) (hl : l ∈ Finset.finsuppAntidiag Finset.univ d) :
      ∏ i, f i ^ l i * MvPolynomial.aeval g (MvPolynomial.esymm τ R (l i)) =
        ∑ μ : d.Partition, algebraMap R S ((TauCeti.schurPoly σ R μ).coeff l) *
          (∏ i, f i ^ l i) * MvPolynomial.aeval g (TauCeti.schurPoly τ R μ.conjugate) := by
    rw [Finset.prod_mul_distrib, ← map_prod,
      prod_esymm_eq_sum_coeff_schurPoly_smul_conjugate
        (by rw [Finsupp.degree_eq_sum, (Finset.mem_finsuppAntidiag.mp hl).1]),
      map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [map_smul, Algebra.smul_def]
    ring
  simp only [Finset.sum_congr rfl h,
    (TauCeti.isHomogeneous_schurPoly _).aeval_eq_sum_finsuppAntidiag, Finset.sum_mul]
  exact Finset.sum_comm

/-- **Conjugate Dual Cauchy Identity in `PowerSeries R`**:
$\sum_{d \ge 0} \bigl(\sum_{\mu \vdash d} s_\mu(\alpha) s_{\mu'}(\beta)\bigr) X^d
= \prod_{i=0}^{n-1} \prod_{j=0}^{m-1} (1 + \alpha_i \beta_j X)$. -/
theorem mk_sum_schurPoly_mul_conjugate_eq_dualCauchyEuler {R : Type*} [CommRing R]
    {n m : ℕ} (α : Fin n → R) (β : Fin m → R) :
    PowerSeries.mk (fun d => ∑ μ : d.Partition,
        MvPolynomial.aeval α (TauCeti.schurPoly (Fin n) R μ) *
          MvPolynomial.aeval β (TauCeti.schurPoly (Fin m) R μ.conjugate)) =
      dualCauchyEuler α β := by
  simp only [sum_aeval_schurPoly_mul_conjugate]
  rw [mk_aeval_esymm_eq_prod_one_add, Fintype.prod_prod_type, dualCauchyEuler]

/-- **Dominant-coweight formulation of the Dual Cauchy Identity**: in degree `d`, the coefficient
of $X^d$ in `dualCauchyEuler α β` sums `coweightSchurEval c α * aeval β (schurPoly (Fin m) R μ')`
over `c ∈ dominantCoweightsOfDeg n d`. -/
theorem sum_dominantCoweights_dualCauchy_eq_coeff {R : Type*} [CommRing R]
    {n m : ℕ} (α : Fin n → R) (β : Fin m → R) (d : ℕ) :
    (∑ c : {c : Fin n → ℕ // c ∈ dominantCoweightsOfDeg n d},
        coweightSchurEval c.1 α *
          MvPolynomial.aeval β
            (TauCeti.schurPoly (Fin m) R
              (dominantCoweightsEquivBoundedPartitions n d c).1.conjugate)) =
      (dualCauchyEuler α β).coeff d := by
  classical
  rw [← mk_sum_schurPoly_mul_conjugate_eq_dualCauchyEuler α β, PowerSeries.coeff_mk,
    ← Fintype.sum_subtype_add_sum_subtype (fun μ : d.Partition => μ.parts.card ≤ n)]
  have htail : (∑ μ : {μ : d.Partition // ¬ μ.parts.card ≤ n},
      MvPolynomial.aeval α (TauCeti.schurPoly (Fin n) R μ.1) *
        MvPolynomial.aeval β (TauCeti.schurPoly (Fin m) R μ.1.conjugate)) = 0 := by
    refine Finset.sum_eq_zero fun μ _ => ?_
    have hz : TauCeti.schurPoly (Fin n) R μ.1 = 0 :=
      TauCeti.schurPoly_eq_zero_of_card_lt μ.1 (by simpa using Nat.lt_of_not_le μ.2)
    rw [hz, map_zero, zero_mul]
  rw [htail, add_zero]
  refine Fintype.sum_equiv (dominantCoweightsEquivBoundedPartitions n d) _ _ fun c => ?_
  have hrow : (fun i : Fin n =>
      (YoungDiagram.ofPartition (dominantCoweightsEquivBoundedPartitions n d c).1).rowLen i) =
      c.1 :=
    congrArg Subtype.val ((dominantCoweightsEquivBoundedPartitions n d).left_inv c)
  rw [aeval_schurPoly_eq_coweightSchurEval (dominantCoweightsEquivBoundedPartitions n d c).2 α,
    hrow]

/-- **Finite polynomial termination of the Dual Cauchy sum**: for $d > n m$,
$\sum_{\mu \vdash d} s_\mu(\alpha) s_{\mu'}(\beta) = 0$. -/
theorem dualCauchy_eq_zero_of_mul_lt {R : Type*} [CommSemiring R] {n m d : ℕ}
    (hd : n * m < d) (α : Fin n → R) (β : Fin m → R) :
    (∑ μ : d.Partition, MvPolynomial.aeval α (TauCeti.schurPoly (Fin n) R μ) *
        MvPolynomial.aeval β (TauCeti.schurPoly (Fin m) R μ.conjugate)) = 0 := by
  rw [sum_aeval_schurPoly_mul_conjugate]
  have he : MvPolynomial.esymm (Fin n × Fin m) R d = 0 := by
    rw [MvPolynomial.esymm, Finset.powersetCard_eq_empty.mpr (by simpa using hd),
      Finset.sum_empty]
  rw [he, map_zero]

/-- Above degree $n m$, every coefficient of `dualCauchyEuler α β` vanishes. -/
theorem coeff_dualCauchyEuler_eq_zero_of_mul_lt {R : Type*} [CommRing R] {n m d : ℕ}
    (hd : n * m < d) (α : Fin n → R) (β : Fin m → R) :
    (dualCauchyEuler α β).coeff d = 0 := by
  rw [← mk_sum_schurPoly_mul_conjugate_eq_dualCauchyEuler α β, PowerSeries.coeff_mk,
    dualCauchy_eq_zero_of_mul_lt hd α β]

end DualCauchy

/-! ### 4. Determinant stripping, $\mathrm{GL}_2 \times \mathrm{GL}_2$ Ramanujan–Rankin–Selberg,
and sharpness -/

section RamanujanRankinSelberg

private theorem sum_filter_last_eq_zero_dominantCoweights {M : Type*} [AddCommMonoid M]
    (n d : ℕ) (f : (Fin (n + 1) → ℕ) → M) :
    (∑ c ∈ (dominantCoweightsOfDeg (n + 1) d).filter (fun c => c (Fin.last n) = 0), f c) =
      ∑ μ ∈ dominantCoweightsOfDeg n d, f (Fin.snoc μ 0) := by
  symm
  refine Finset.sum_bij (fun μ _ => Fin.snoc μ 0) (fun μ hμ => ?_)
    (fun μ₁ _ μ₂ _ h => ?_) (fun c hc => ?_) (fun _ _ => rfl)
  · obtain ⟨hanti, hsum⟩ := mem_dominantCoweightsOfDeg_iff.mp hμ
    rw [Finset.mem_filter, mem_dominantCoweightsOfDeg_iff]
    refine ⟨⟨antitone_snoc_zero hanti, ?_⟩, Fin.snoc_last _ _⟩
    rw [Fin.sum_univ_castSucc]
    simp [hsum]
  · funext i
    simpa using congrFun h i.castSucc
  · obtain ⟨hc_mem, hlast⟩ := Finset.mem_filter.mp hc
    obtain ⟨hanti, hsum⟩ := mem_dominantCoweightsOfDeg_iff.mp hc_mem
    refine ⟨Fin.init c, ?_, ?_⟩
    · rw [mem_dominantCoweightsOfDeg_iff]
      refine ⟨fun i j hij => hanti (Fin.castSucc_le_castSucc_iff.mpr hij), ?_⟩
      rw [Fin.sum_univ_castSucc, hlast, add_zero] at hsum
      exact hsum
    · conv_rhs => rw [← Fin.snoc_init_self c, hlast]

/-- For degree `d < n + 1`, every dominant coweight of $\mathrm{GL}_{n+1}$ has vanishing last
entry `c (Fin.last n) = 0` and arises by `Fin.snoc μ 0` from `dominantCoweightsOfDeg n d`. -/
theorem sum_dominantCoweightsOfDeg_succ_lt {M : Type*} [AddCommMonoid M]
    {n d : ℕ} (hd : d < n + 1) (f : (Fin (n + 1) → ℕ) → M) :
    ∑ c ∈ dominantCoweightsOfDeg (n + 1) d, f c =
      ∑ μ ∈ dominantCoweightsOfDeg n d, f (Fin.snoc μ 0) := by
  rw [← sum_filter_last_eq_zero_dominantCoweights n d f]
  refine congrArg (Finset.sum · f) (Finset.ext fun c => ?_)
  rw [Finset.mem_filter]
  refine ⟨fun hc => ⟨hc, ?_⟩, fun h => h.1⟩
  obtain ⟨hanti, hsum⟩ := mem_dominantCoweightsOfDeg_iff.mp hc
  by_contra hne
  have hpos : ∀ i : Fin (n + 1), 1 ≤ c i := fun i =>
    (Nat.one_le_iff_ne_zero.mpr hne).trans (hanti (Fin.le_last i))
  have hge : n + 1 ≤ ∑ i : Fin (n + 1), c i := by
    simpa using Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hpos i)
  omega

/-- **Determinant-stripping decomposition of `dominantCoweightsOfDeg (n + 1) (d + (n + 1))`**:
splits into boundary coweights `Fin.snoc μ 0` (`λ_n = 0`) and interior determinant-shifted
coweights `fun i => c' i + 1` (`λ_n ≥ 1`). -/
theorem sum_dominantCoweightsOfDeg_succ_add {M : Type*} [AddCommMonoid M]
    (n d : ℕ) (f : (Fin (n + 1) → ℕ) → M) :
    ∑ c ∈ dominantCoweightsOfDeg (n + 1) (d + (n + 1)), f c =
      (∑ μ ∈ dominantCoweightsOfDeg n (d + (n + 1)), f (Fin.snoc μ 0)) +
        ∑ c' ∈ dominantCoweightsOfDeg (n + 1) d, f (fun i => c' i + 1) := by
  rw [← Finset.sum_filter_add_sum_filter_not (dominantCoweightsOfDeg (n + 1) (d + (n + 1)))
    (fun c => c (Fin.last n) = 0), sum_filter_last_eq_zero_dominantCoweights]
  congr 1
  symm
  refine Finset.sum_bij (fun c' _ => fun i => c' i + 1) (fun c' hc' => ?_)
    (fun c₁ _ c₂ _ h => ?_) (fun c hc => ?_) (fun _ _ => rfl)
  · obtain ⟨hanti, hsum⟩ := mem_dominantCoweightsOfDeg_iff.mp hc'
    rw [Finset.mem_filter, mem_dominantCoweightsOfDeg_iff]
    refine ⟨⟨fun _ _ hij => Nat.add_le_add_right (hanti hij) 1, ?_⟩, Nat.succ_ne_zero _⟩
    rw [Finset.sum_add_distrib, hsum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, mul_one]
  · funext i
    have hi : c₁ i + 1 = c₂ i + 1 := congrFun h i
    omega
  · obtain ⟨hc_mem, hne⟩ := Finset.mem_filter.mp hc
    obtain ⟨hanti, hsum⟩ := mem_dominantCoweightsOfDeg_iff.mp hc_mem
    have hpos : ∀ i : Fin (n + 1), 1 ≤ c i := fun i =>
      (Nat.one_le_iff_ne_zero.mpr hne).trans (hanti (Fin.le_last i))
    refine ⟨fun i => c i - 1, ?_, ?_⟩
    · rw [mem_dominantCoweightsOfDeg_iff]
      refine ⟨fun i j hij => Nat.sub_le_sub_right (hanti hij) 1, ?_⟩
      have hadd : ∑ i : Fin (n + 1), ((c i - 1) + 1) = d + (n + 1) := by
        rw [← hsum]
        exact Finset.sum_congr rfl fun i _ => Nat.sub_add_cancel (hpos i)
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        smul_eq_mul, mul_one] at hadd
      omega
    · funext i
      exact Nat.sub_add_cancel (hpos i)

variable {R : Type*} [CommRing R]

/-- **General $\mathrm{GL}_{n+1}$ central-character stripping identity**: multiplying the full
$\mathrm{GL}_{n+1} \times \mathrm{GL}_{n+1}$ Cauchy series by
$1 - (\prod_i \alpha_i)(\prod_j \beta_j) X^{n+1}$ isolates the boundary sum over coweights
`Fin.snoc μ 0` with vanishing last entry. -/
theorem one_sub_central_mul_dominantCauchy_succ {n : ℕ} (α β : Fin (n + 1) → R) :
    (1 - PowerSeries.C ((∏ i, α i) * (∏ j, β j)) * PowerSeries.X ^ (n + 1)) *
        PowerSeries.mk (fun d => ∑ c ∈ dominantCoweightsOfDeg (n + 1) d,
          coweightSchurEval c α * coweightSchurEval c β) =
      PowerSeries.mk (fun d => ∑ μ ∈ dominantCoweightsOfDeg n d,
        coweightSchurEval (Fin.snoc μ 0) α * coweightSchurEval (Fin.snoc μ 0) β) := by
  ext m
  rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_mk, PowerSeries.coeff_mk, mul_assoc,
    PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul']
  by_cases hm : n + 1 ≤ m
  · rw [ite_eq_left hm]
    obtain ⟨d, rfl⟩ : ∃ d, m = d + (n + 1) := ⟨m - (n + 1), by omega⟩
    rw [Nat.add_sub_cancel, PowerSeries.coeff_mk, sum_dominantCoweightsOfDeg_succ_add]
    have hshift : (∑ c' ∈ dominantCoweightsOfDeg (n + 1) d,
        coweightSchurEval (fun i => c' i + 1) α * coweightSchurEval (fun i => c' i + 1) β) =
        ((∏ i, α i) * (∏ j, β j)) * ∑ c' ∈ dominantCoweightsOfDeg (n + 1) d,
          coweightSchurEval c' α * coweightSchurEval c' β := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun c' hc' => ?_
      have hanti := (mem_dominantCoweightsOfDeg_iff.mp hc').1
      rw [coweightSchurEval_add_const hanti 1 α, coweightSchurEval_add_const hanti 1 β,
        pow_one, pow_one]
      ring
    rw [hshift]
    ring
  · rw [ite_eq_right hm, mul_zero, sub_zero]
    exact sum_dominantCoweightsOfDeg_succ_lt (Nat.lt_of_not_le hm) _

private theorem sum_dominantCoweights_one_snoc (d : ℕ) (α β : Fin 2 → R) :
    (∑ μ ∈ dominantCoweightsOfDeg 1 d,
        coweightSchurEval (Fin.snoc μ 0) α * coweightSchurEval (Fin.snoc μ 0) β) =
      coweightSchurEval ![d, 0] α * coweightSchurEval ![d, 0] β := by
  have h1 : dominantCoweightsOfDeg 1 d = {![d]} := by
    ext μ
    rw [mem_dominantCoweightsOfDeg_iff, Finset.mem_singleton]
    refine ⟨fun ⟨_, hsum⟩ => ?_, fun h => ?_⟩
    · funext i
      fin_cases i
      simpa [Fin.sum_univ_one] using hsum
    · subst h
      exact ⟨fun i j _ => by
        fin_cases i
        fin_cases j
        exact le_rfl, by simp⟩
  have hsnoc : Fin.snoc (![d] : Fin 1 → ℕ) 0 = ![d, 0] := by
    funext i
    fin_cases i
    · rfl
    · rfl
  rw [h1, Finset.sum_singleton, hsnoc]

/-- **Two-step $\mathrm{GL}_2 \times \mathrm{GL}_2$ determinant-shift recurrence**: in degree
`d + 2`, the full $\mathrm{GL}_2$ Cauchy sum equals the one-row product
$s_{(d+2, 0)}(\alpha) s_{(d+2, 0)}(\beta)$ plus $(\alpha_0 \alpha_1 \beta_0 \beta_1)$ times the
degree-`d` Cauchy sum. -/
theorem gl2_dominantCauchy_coeff_succ_succ (d : ℕ) (α β : Fin 2 → R) :
    (∑ c ∈ dominantCoweightsOfDeg 2 (d + 2),
        coweightSchurEval c α * coweightSchurEval c β) =
      coweightSchurEval ![d + 2, 0] α * coweightSchurEval ![d + 2, 0] β +
        (α 0 * α 1 * β 0 * β 1) *
          ∑ c ∈ dominantCoweightsOfDeg 2 d, coweightSchurEval c α * coweightSchurEval c β := by
  have h := congrArg (PowerSeries.coeff (d + 2))
    (one_sub_central_mul_dominantCauchy_succ (n := 1) α β)
  rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_mk, PowerSeries.coeff_mk, mul_assoc,
    PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul',
    ite_eq_left (by omega : 2 ≤ d + 2), Nat.add_sub_cancel, PowerSeries.coeff_mk,
    Fin.prod_univ_two, Fin.prod_univ_two, sum_dominantCoweights_one_snoc] at h
  change (∑ c ∈ dominantCoweightsOfDeg 2 (d + 2), coweightSchurEval c α * coweightSchurEval c β) -
      (α 0 * α 1) * (β 0 * β 1) *
        (∑ c ∈ dominantCoweightsOfDeg 2 d, coweightSchurEval c α * coweightSchurEval c β) =
      coweightSchurEval ![d + 2, 0] α * coweightSchurEval ![d + 2, 0] β at h
  linear_combination h

/-- Multiplying the full $\mathrm{GL}_2 \times \mathrm{GL}_2$ Cauchy series by
$1 - \alpha_0 \alpha_1 \beta_0 \beta_1 X^2$ yields the one-row generating series
$\sum_{d \ge 0} s_{(d, 0)}(\alpha) s_{(d, 0)}(\beta) X^d$. -/
theorem one_sub_central_mul_gl2_dominantCauchy (α β : Fin 2 → R) :
    (1 - PowerSeries.C (α 0 * α 1 * β 0 * β 1) * PowerSeries.X ^ 2) *
        PowerSeries.mk (fun d => ∑ c ∈ dominantCoweightsOfDeg 2 d,
          coweightSchurEval c α * coweightSchurEval c β) =
      PowerSeries.mk (fun d => coweightSchurEval ![d, 0] α * coweightSchurEval ![d, 0] β) := by
  have h := one_sub_central_mul_dominantCauchy_succ (n := 1) α β
  rw [Fin.prod_univ_two, Fin.prod_univ_two, mul_assoc (α 0) (α 1),
    ← mul_assoc (α 0) (α 1), ← mul_assoc] at h
  refine h.trans ?_
  ext d
  rw [PowerSeries.coeff_mk, PowerSeries.coeff_mk, sum_dominantCoweights_one_snoc]

/-- **Classical $\mathrm{GL}_2 \times \mathrm{GL}_2$ Ramanujan–Rankin–Selberg Identity**:
summing exclusively over one-row dominant coweights `(d, 0)` and multiplying by the degree-$4$
inverse Euler polynomial `rankinSelbergInvEuler α β` produces the central-character numerator
$1 - \alpha_0 \alpha_1 \beta_0 \beta_1 X^2$. -/
theorem ramanujan_rankin_selberg_gl2 (α β : Fin 2 → R) :
    PowerSeries.mk (fun d => coweightSchurEval ![d, 0] α * coweightSchurEval ![d, 0] β) *
      rankinSelbergInvEuler α β =
        1 - PowerSeries.C (α 0 * α 1 * β 0 * β 1) * PowerSeries.X ^ 2 := by
  rw [← one_sub_central_mul_gl2_dominantCauchy α β, mul_assoc,
    dominantCauchy_mul_rankinSelbergInvEuler α β, mul_one]

/-- Exact degree-$2$ discrepancy between the $\mathrm{GL}_2 \times \mathrm{GL}_2$ Rankin–Selberg
Euler series and the naive one-row series: the difference equals $\alpha_0 \alpha_1 \beta_0
\beta_1$. -/
theorem gl2_degree_two_discrepancy (α β : Fin 2 → R) :
    (rankinSelbergEuler α β).coeff 2 -
        coweightSchurEval ![2, 0] α * coweightSchurEval ![2, 0] β =
      α 0 * α 1 * β 0 * β 1 := by
  rw [← dominantCauchy_eq_rankinSelbergEuler α β, PowerSeries.coeff_mk]
  have hrec := gl2_dominantCauchy_coeff_succ_succ 0 α β
  rw [dominantCoweightsOfDeg_zero_right, Finset.sum_singleton, coweightSchurEval_zero,
    coweightSchurEval_zero, mul_one, mul_one] at hrec
  linear_combination hrec

/-- **Sharpness Theorem (multiplicative form)**: whenever $\alpha_0 \alpha_1 \beta_0 \beta_1 \ne
0$, multiplying the naive one-row generating series by `rankinSelbergInvEuler α β` does not
equal `1`. -/
theorem oneRow_cauchy_mul_invEuler_ne_one {α β : Fin 2 → R}
    (hω : α 0 * α 1 * β 0 * β 1 ≠ 0) :
    PowerSeries.mk (fun d => coweightSchurEval ![d, 0] α * coweightSchurEval ![d, 0] β) *
      rankinSelbergInvEuler α β ≠ 1 := by
  intro heq
  rw [ramanujan_rankin_selberg_gl2] at heq
  have hc := congrArg (PowerSeries.coeff 2) heq
  simp only [map_sub, PowerSeries.coeff_one,
    show (2 : ℕ) ≠ 0 by decide, ↓reduceIte, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_X_pow, mul_one, zero_sub, neg_eq_zero] at hc
  exact hω hc

/-- **Sharpness Theorem (Euler-series form)**: whenever $\alpha_0 \alpha_1 \beta_0 \beta_1 \ne 0$,
the naive one-row generating series is strictly not equal to `rankinSelbergEuler α β`. -/
theorem oneRow_cauchy_ne_rankinSelbergEuler {α β : Fin 2 → R}
    (hω : α 0 * α 1 * β 0 * β 1 ≠ 0) :
    PowerSeries.mk (fun d => coweightSchurEval ![d, 0] α * coweightSchurEval ![d, 0] β) ≠
      rankinSelbergEuler α β := by
  intro heq
  apply oneRow_cauchy_mul_invEuler_ne_one hω
  rw [heq, rankinSelbergEuler_mul_invEuler]

/-- **Sharpness Theorem (`Ring.inverse` form)**: whenever $\alpha_0 \alpha_1 \beta_0 \beta_1 \ne
0$, the naive one-row generating series is strictly not equal to
`Ring.inverse (rankinSelbergInvEuler α β)`. -/
theorem oneRow_cauchy_ne_ringInverse_invEuler {α β : Fin 2 → R}
    (hω : α 0 * α 1 * β 0 * β 1 ≠ 0) :
    PowerSeries.mk (fun d => coweightSchurEval ![d, 0] α * coweightSchurEval ![d, 0] β) ≠
      Ring.inverse (rankinSelbergInvEuler α β) := by
  rw [ringInverse_rankinSelbergInvEuler]
  exact oneRow_cauchy_ne_rankinSelbergEuler hω

/-- **Invertible Satake Sharpness**: for arbitrary unit Satake parameters `α, β : Fin 2 → Rˣ` over
any nontrivial commutative ring `R`, the naive one-row generating series never equals
`Ring.inverse (rankinSelbergInvEuler (fun i => (α i : R)) (fun j => (β j : R)))`. -/
theorem oneRow_cauchy_ne_euler_of_units [Nontrivial R] (α β : Fin 2 → Rˣ) :
    PowerSeries.mk (fun d =>
        coweightSchurEval ![d, 0] (fun i => (α i : R)) *
          coweightSchurEval ![d, 0] (fun j => (β j : R))) ≠
      Ring.inverse (rankinSelbergInvEuler (fun i => (α i : R)) (fun j => (β j : R))) := by
  refine oneRow_cauchy_ne_ringInverse_invEuler ?_
  have hu : (((α 0 * α 1 * β 0 * β 1 : Rˣ) : R)) ≠ 0 := Units.ne_zero _
  simpa only [Units.val_mul] using hu

end RamanujanRankinSelberg

/-! ### 5. Explicit rank-$1$, rank-$2$, and rank-$3$ evaluations over $\mathbb{Z}$ and
$\mathbb{Q}$ -/

section ConcreteEvaluations

private theorem antitone_vec_two {a b : ℕ} (hab : b ≤ a) : Antitone ![a, b] := by
  intro i j hij
  fin_cases i
  · fin_cases j
    · exact le_rfl
    · exact hab
  · fin_cases j
    · exact absurd hij (by decide)
    · exact le_rfl

private theorem antitone_vec_three {a b c : ℕ} (hab : b ≤ a) (hbc : c ≤ b) :
    Antitone ![a, b, c] := by
  intro i j hij
  fin_cases i
  · fin_cases j
    · exact le_rfl
    · exact hab
    · exact hbc.trans hab
  · fin_cases j
    · exact absurd hij (by decide)
    · exact le_rfl
    · exact hbc
  · fin_cases j
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact le_rfl

private theorem eq_vec_two {v : Fin 2 → ℕ} {a b : ℕ} (h0 : v 0 = a) (h1 : v 1 = b) :
    v = ![a, b] := by
  funext i
  fin_cases i
  · exact h0
  · exact h1

private theorem eq_vec_three {v : Fin 3 → ℕ} {a b c : ℕ}
    (h0 : v 0 = a) (h1 : v 1 = b) (h2 : v 2 = c) : v = ![a, b, c] := by
  funext i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

/-- In rank `1`, the degree-`d` dominant coweight slice is the singleton `{![d]}`. -/
theorem dominantCoweightsOfDeg_one (d : ℕ) :
    dominantCoweightsOfDeg 1 d = {![d]} := by
  ext c
  rw [mem_dominantCoweightsOfDeg_iff, Finset.mem_singleton]
  refine ⟨fun ⟨_, hsum⟩ => ?_, fun hc => ?_⟩
  · funext i
    fin_cases i
    simpa [Fin.sum_univ_one] using hsum
  · subst hc
    exact ⟨fun i j _ => by
      fin_cases i
      fin_cases j
      exact le_rfl, by simp⟩

/-- In rank `2` and degree `2`, the dominant coweights are `![2, 0]` and `![1, 1]`. -/
theorem dominantCoweightsOfDeg_two_two :
    dominantCoweightsOfDeg 2 2 = {![2, 0], ![1, 1]} := by
  ext c
  rw [mem_dominantCoweightsOfDeg_iff, Finset.mem_insert, Finset.mem_singleton]
  refine ⟨fun ⟨hanti, hsum⟩ => ?_, fun hc => ?_⟩
  · rw [Fin.sum_univ_two] at hsum
    have h01 : c 1 ≤ c 0 := hanti (by decide : (0 : Fin 2) ≤ 1)
    rcases (by omega : (c 0 = 2 ∧ c 1 = 0) ∨ (c 0 = 1 ∧ c 1 = 1)) with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · exact Or.inl (eq_vec_two h0 h1)
    · exact Or.inr (eq_vec_two h0 h1)
  · rcases hc with rfl | rfl
    · exact ⟨antitone_vec_two (by decide), by simp [Fin.sum_univ_two]⟩
    · exact ⟨antitone_vec_two (by decide), by simp [Fin.sum_univ_two]⟩

/-- In rank `3` and degree `3`, the dominant coweights are `![3, 0, 0]`, `![2, 1, 0]`, and
`![1, 1, 1]`. -/
theorem dominantCoweightsOfDeg_three_three :
    dominantCoweightsOfDeg 3 3 = {![3, 0, 0], ![2, 1, 0], ![1, 1, 1]} := by
  ext c
  rw [mem_dominantCoweightsOfDeg_iff, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton]
  refine ⟨fun ⟨hanti, hsum⟩ => ?_, fun hc => ?_⟩
  · rw [Fin.sum_univ_three] at hsum
    have h01 : c 1 ≤ c 0 := hanti (by decide : (0 : Fin 3) ≤ 1)
    have h12 : c 2 ≤ c 1 := hanti (by decide : (1 : Fin 3) ≤ 2)
    have hcases : (c 0 = 3 ∧ c 1 = 0 ∧ c 2 = 0) ∨
        (c 0 = 2 ∧ c 1 = 1 ∧ c 2 = 0) ∨
        (c 0 = 1 ∧ c 1 = 1 ∧ c 2 = 1) := by omega
    rcases hcases with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩
    · exact Or.inl (eq_vec_three h0 h1 h2)
    · exact Or.inr (Or.inl (eq_vec_three h0 h1 h2))
    · exact Or.inr (Or.inr (eq_vec_three h0 h1 h2))
  · rcases hc with rfl | rfl | rfl
    · exact ⟨antitone_vec_three (by decide) (by decide), by simp [Fin.sum_univ_three]⟩
    · exact ⟨antitone_vec_three (by decide) (by decide), by simp [Fin.sum_univ_three]⟩
    · exact ⟨antitone_vec_three (by decide) (by decide), by simp [Fin.sum_univ_three]⟩

/-- Explicit counts of bounded partitions of `2` and `3` obtained via
`dominantCoweightsEquivBoundedPartitions` and `dominantCoweightsEquivColBoundedPartitions`. -/
theorem card_boundedPartitions_two_and_three :
    Fintype.card {μ : (2 : ℕ).Partition // μ.parts.card ≤ 2} = 2 ∧
      Fintype.card {μ : (3 : ℕ).Partition // (YoungDiagram.ofPartition μ).colLen 0 ≤ 3} = 3 := by
  refine ⟨?_, ?_⟩
  · rw [← Fintype.card_congr (dominantCoweightsEquivBoundedPartitions 2 2), Fintype.card_coe,
      dominantCoweightsOfDeg_two_two]
    decide
  · rw [← Fintype.card_congr (dominantCoweightsEquivColBoundedPartitions 3 3), Fintype.card_coe,
      dominantCoweightsOfDeg_three_three]
    decide

/-- Concrete rank-$2$ and rank-$3$ realizations of `toDominantWeight` and `padCoweight`
recording determinant-twist exponents `1` and `0`. -/
theorem toDominantWeight_explicit_examples :
    (toDominantWeight ![2, 1]).detShift = 1 ∧
      (toDominantWeight ![3, 2, 0]).detShift = 0 ∧
      padCoweight 3 ![2, 1] = ![2, 1, 0] := by
  have hd2 : toDominantWeight ![2, 1] =
      ⟨fun i : Fin 2 => ((![2, 1] : Fin 2 → ℕ) i : ℤ),
        fun _ _ h => Int.ofNat_le.mpr (antitone_vec_two (by decide) h)⟩ := by
    simpa [toDominantWeight] using
      TauCeti.dominantWeightOf_coe
        ⟨fun i : Fin 2 => ((![2, 1] : Fin 2 → ℕ) i : ℤ),
          fun _ _ h => Int.ofNat_le.mpr (antitone_vec_two (by decide) h)⟩
  have hd3 : toDominantWeight ![3, 2, 0] =
      ⟨fun i : Fin 3 => ((![3, 2, 0] : Fin 3 → ℕ) i : ℤ),
        fun _ _ h => Int.ofNat_le.mpr (antitone_vec_three (by decide) (by decide) h)⟩ := by
    simpa [toDominantWeight] using
      TauCeti.dominantWeightOf_coe
        ⟨fun i : Fin 3 => ((![3, 2, 0] : Fin 3 → ℕ) i : ℤ),
          fun _ _ h => Int.ofNat_le.mpr (antitone_vec_three (by decide) (by decide) h)⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [hd2, TauCeti.DominantWeight.detShift_succ]
    rfl
  · rw [hd3, TauCeti.DominantWeight.detShift_succ]
    rfl
  · rw [padCoweight_succ_eq_snoc]
    exact eq_vec_three rfl rfl rfl

/-- Explicit rank-$1$ evaluations over $\mathbb{Z}$ and $\mathbb{Q}$ for `coweightSchurEval`,
`rankinSelbergInvEuler`, and `rankinSelbergEuler`. -/
theorem eval_gl1_int_and_rat :
    coweightSchurEval ![3] (![2] : Fin 1 → ℤ) = 8 ∧
      rankinSelbergInvEuler (![2] : Fin 1 → ℤ) (![3] : Fin 1 → ℤ) =
        1 - PowerSeries.C (6 : ℤ) * PowerSeries.X ∧
      (rankinSelbergEuler (![1 / 2] : Fin 1 → ℚ) (![2 / 3] : Fin 1 → ℚ)).coeff 2 = 1 / 9 := by
  refine ⟨?_, ?_, ?_⟩
  · have hshift : (![3] : Fin 1 → ℕ) = fun i => (0 : Fin 1 → ℕ) i + 3 := by
      funext i
      fin_cases i
      rfl
    rw [hshift, coweightSchurEval_add_const (fun _ _ _ => le_rfl) 3 (![2] : Fin 1 → ℤ),
      coweightSchurEval_zero, Fin.prod_univ_one]
    norm_num
  · simp [rankinSelbergInvEuler]
  · simp [rankinSelbergEuler]
    norm_num

/-- Explicit $\mathrm{GL}_2 \times \mathrm{GL}_2$ evaluation over $\mathbb{Z}$ at
$\alpha = (2, 3)$ and $\beta = (1, 5)$: the degree-$2$ Rankin–Selberg Euler coefficient is
$619$, whereas the one-row term is $589$, differing by $\alpha_0 \alpha_1 \beta_0 \beta_1 = 30$. -/
theorem eval_gl2_int_discrepancy :
    coweightSchurEval ![2, 0] (![2, 3] : Fin 2 → ℤ) *
        coweightSchurEval ![2, 0] (![1, 5] : Fin 2 → ℤ) = 589 ∧
      (rankinSelbergEuler (![2, 3] : Fin 2 → ℤ) (![1, 5] : Fin 2 → ℤ)).coeff 2 = 619 := by
  have hone : coweightSchurEval ![2, 0] (![2, 3] : Fin 2 → ℤ) *
      coweightSchurEval ![2, 0] (![1, 5] : Fin 2 → ℤ) = 589 := by
    rw [coweightSchurEval_oneRow_fin_two, coweightSchurEval_oneRow_fin_two]
    simp [Finset.sum_range_succ]
  refine ⟨hone, ?_⟩
  have hdisc := gl2_degree_two_discrepancy (![2, 3] : Fin 2 → ℤ) (![1, 5] : Fin 2 → ℤ)
  rw [hone] at hdisc
  have hprod : (![2, 3] : Fin 2 → ℤ) 0 * (![2, 3] : Fin 2 → ℤ) 1 *
      (![1, 5] : Fin 2 → ℤ) 0 * (![1, 5] : Fin 2 → ℤ) 1 = 30 := by norm_num
  rw [hprod] at hdisc
  linarith

/-- Explicit $\mathrm{GL}_2 \times \mathrm{GL}_2$ evaluation over $\mathbb{Q}$ at unit-determinant
Satake parameters $\alpha = (1/2, 2)$ and $\beta = (1/3, 3)$: the one-row degree-$2$ coefficient
is $637/12$ while the full Rankin–Selberg Euler coefficient is $649/12$. -/
theorem eval_gl2_rat_unit_satake :
    coweightSchurEval ![2, 0] (![1 / 2, 2] : Fin 2 → ℚ) *
        coweightSchurEval ![2, 0] (![1 / 3, 3] : Fin 2 → ℚ) = 637 / 12 ∧
      (rankinSelbergEuler (![1 / 2, 2] : Fin 2 → ℚ) (![1 / 3, 3] : Fin 2 → ℚ)).coeff 2 =
        649 / 12 := by
  have hone : coweightSchurEval ![2, 0] (![1 / 2, 2] : Fin 2 → ℚ) *
      coweightSchurEval ![2, 0] (![1 / 3, 3] : Fin 2 → ℚ) = 637 / 12 := by
    rw [coweightSchurEval_oneRow_fin_two, coweightSchurEval_oneRow_fin_two]
    simp [Finset.sum_range_succ]
    norm_num
  refine ⟨hone, ?_⟩
  have hdisc := gl2_degree_two_discrepancy (![1 / 2, 2] : Fin 2 → ℚ) (![1 / 3, 3] : Fin 2 → ℚ)
  rw [hone] at hdisc
  have hprod : (![1 / 2, 2] : Fin 2 → ℚ) 0 * (![1 / 2, 2] : Fin 2 → ℚ) 1 *
      (![1 / 3, 3] : Fin 2 → ℚ) 0 * (![1 / 3, 3] : Fin 2 → ℚ) 1 = 1 := by norm_num
  rw [hprod] at hdisc
  linarith

/-- Explicit $\mathrm{GL}_3 \times \mathrm{GL}_3$ principal evaluation over $\mathbb{Z}$ at
$\alpha = \beta = (1, 1, 1)$: $s_{(2, 0, 0)}(1, 1, 1) = 6$, $s_{(1, 1, 0)}(1, 1, 1) = 3$, and the
degree-$2$ Rankin–Selberg Euler coefficient is $6^2 + 3^2 = 45 = \binom{10}{2}$. -/
theorem eval_gl3_int_principal :
    coweightSchurEval ![2, 0, 0] (![1, 1, 1] : Fin 3 → ℤ) = 6 ∧
      coweightSchurEval ![1, 1, 0] (![1, 1, 1] : Fin 3 → ℤ) = 3 ∧
      (rankinSelbergEuler (![1, 1, 1] : Fin 3 → ℤ) (![1, 1, 1] : Fin 3 → ℤ)).coeff 2 = 45 := by
  have h200 : coweightSchurEval ![2, 0, 0] (![1, 1, 1] : Fin 3 → ℤ) = 6 := by
    have hp : padCoweight 3 ![2] = ![2, 0, 0] := eq_vec_three rfl rfl rfl
    rw [← hp, coweightSchurEval_oneRow (by decide : 1 ≤ 3) 2 (![1, 1, 1] : Fin 3 → ℤ),
      TauCeti.hsymm_eq_sum_piAntidiag, map_sum]
    have hcard : (Finset.piAntidiag (Finset.univ : Finset (Fin 3)) 2).card = 6 := by decide
    have h1 : ∀ γ ∈ Finset.piAntidiag (Finset.univ : Finset (Fin 3)) 2,
        MvPolynomial.eval (![1, 1, 1] : Fin 3 → ℤ)
          (∏ i : Fin 3, (MvPolynomial.X i : MvPolynomial (Fin 3) ℤ) ^ γ i) = 1 := by
      intro γ _
      rw [map_prod]
      refine Finset.prod_eq_one fun i _ => ?_
      rw [map_pow, MvPolynomial.eval_X]
      fin_cases i
      · exact one_pow _
      · exact one_pow _
      · exact one_pow _
    rw [Finset.sum_congr rfl h1, Finset.sum_const, hcard]
    rfl
  have h110 : coweightSchurEval ![1, 1, 0] (![1, 1, 1] : Fin 3 → ℤ) = 3 := by
    have hp : padCoweight 3 (fun _ : Fin 2 => 1) = ![1, 1, 0] := eq_vec_three rfl rfl rfl
    rw [← hp, coweightSchurEval_oneCol (by decide : 2 ≤ 3) (![1, 1, 1] : Fin 3 → ℤ),
      MvPolynomial.esymm, map_sum]
    have hcard : (Finset.powersetCard 2 (Finset.univ : Finset (Fin 3))).card = 3 := by decide
    have h1 : ∀ s ∈ Finset.powersetCard 2 (Finset.univ : Finset (Fin 3)),
        MvPolynomial.eval (![1, 1, 1] : Fin 3 → ℤ)
          (∏ i ∈ s, (MvPolynomial.X i : MvPolynomial (Fin 3) ℤ)) = 1 := by
      intro s _
      rw [map_prod]
      refine Finset.prod_eq_one fun i _ => ?_
      rw [MvPolynomial.eval_X]
      fin_cases i
      · rfl
      · rfl
      · rfl
    rw [Finset.sum_congr rfl h1, Finset.sum_const, hcard]
    rfl
  refine ⟨h200, h110, ?_⟩
  rw [← dominantCauchy_eq_rankinSelbergEuler]
  rw [PowerSeries.coeff_mk, sum_dominantCoweightsOfDeg_succ_lt (by decide : 2 < 3),
    dominantCoweightsOfDeg_two_two,
    Finset.sum_insert (by decide : (![2, 0] : Fin 2 → ℕ) ∉ ({![1, 1]} : Finset (Fin 2 → ℕ))),
    Finset.sum_singleton]
  have hs1 : Fin.snoc (![2, 0] : Fin 2 → ℕ) 0 = ![2, 0, 0] := eq_vec_three rfl rfl rfl
  have hs2 : Fin.snoc (![1, 1] : Fin 2 → ℕ) 0 = ![1, 1, 0] := eq_vec_three rfl rfl rfl
  rw [hs1, hs2, h200, h110]
  norm_num

/-- Explicit mirabolic $\mathrm{GL}_3 \times \mathrm{GL}_2$ evaluation over $\mathbb{Q}$ at
$\alpha = (1, 1/2, 1/4)$ and $\beta = (1, 2)$ in degree $1$. -/
theorem eval_mirabolic_gl3_gl2_rat :
    (rankinSelbergEuler (![1, 1 / 2, 1 / 4] : Fin 3 → ℚ) (![1, 2] : Fin 2 → ℚ)).coeff 1 =
        21 / 4 ∧
      (∑ μ ∈ dominantCoweightsOfDeg 2 1,
        coweightSchurEval (Fin.snoc μ 0) (![1, 1 / 2, 1 / 4] : Fin 3 → ℚ) *
          coweightSchurEval μ (![1, 2] : Fin 2 → ℚ)) = 21 / 4 := by
  have hdom21 : dominantCoweightsOfDeg 2 1 = {![1, 0]} := by
    ext μ
    rw [mem_dominantCoweightsOfDeg_iff, Finset.mem_singleton]
    refine ⟨fun ⟨hanti, hsum⟩ => ?_, fun h => ?_⟩
    · rw [Fin.sum_univ_two] at hsum
      have h01 : μ 1 ≤ μ 0 := hanti (by decide : (0 : Fin 2) ≤ 1)
      exact eq_vec_two (by omega) (by omega)
    · subst h
      exact ⟨antitone_vec_two (by decide), by simp [Fin.sum_univ_two]⟩
  have hsum_val : (∑ μ ∈ dominantCoweightsOfDeg 2 1,
      coweightSchurEval (Fin.snoc μ 0) (![1, 1 / 2, 1 / 4] : Fin 3 → ℚ) *
        coweightSchurEval μ (![1, 2] : Fin 2 → ℚ)) = 21 / 4 := by
    rw [hdom21, Finset.sum_singleton]
    have hs : Fin.snoc (![1, 0] : Fin 2 → ℕ) 0 = padCoweight 3 (fun _ : Fin 1 => 1) := by
      funext i
      fin_cases i
      · rfl
      · rfl
      · rfl
    rw [hs, coweightSchurEval_oneCol (by decide : 1 ≤ 3), coweightSchurEval_oneRow_fin_two,
      MvPolynomial.esymm_one, map_sum]
    simp [Fin.sum_univ_three, Finset.sum_range_succ]
    norm_num
  refine ⟨?_, hsum_val⟩
  rw [← mirabolicDominantCauchy_eq_rankinSelbergEuler, PowerSeries.coeff_mk, hsum_val]

/-- Explicit evaluations of `dualCauchyEuler` over $\mathbb{Z}$ (rank $2 \times 2$ top degree $4$
and vanishing degree $5$) and over $\mathbb{Q}$ (rank $1 \times 2$). -/
theorem eval_dualCauchy_int_and_rat :
    (dualCauchyEuler (![2, 3] : Fin 2 → ℤ) (![1, 5] : Fin 2 → ℤ)).coeff 4 = 900 ∧
      (dualCauchyEuler (![2, 3] : Fin 2 → ℤ) (![1, 5] : Fin 2 → ℤ)).coeff 5 = 0 ∧
      dualCauchyEuler (![1 / 2] : Fin 1 → ℚ) (![2, 4] : Fin 2 → ℚ) =
        (1 + PowerSeries.C (1 : ℚ) * PowerSeries.X) *
          (1 + PowerSeries.C (2 : ℚ) * PowerSeries.X) := by
  refine ⟨?_, coeff_dualCauchyEuler_eq_zero_of_mul_lt (by decide : 2 * 2 < 5) _ _, ?_⟩
  · rw [← mk_sum_schurPoly_mul_conjugate_eq_dualCauchyEuler, PowerSeries.coeff_mk,
      sum_aeval_schurPoly_mul_conjugate, MvPolynomial.aeval_eq_eval, MvPolynomial.esymm]
    have huniv : Finset.powersetCard 4 (Finset.univ : Finset (Fin 2 × Fin 2)) = {Finset.univ} := by
      ext s
      rw [Finset.mem_powersetCard, Finset.mem_singleton]
      refine ⟨fun ⟨hsub, hcard⟩ => Finset.eq_of_subset_of_card_le hsub (by simp [hcard]),
        fun hs => ?_⟩
      subst hs
      exact ⟨Finset.subset_univ _, by decide⟩
    rw [huniv, Finset.sum_singleton, map_prod, Fintype.prod_prod_type]
    simp [Fin.prod_univ_two]
  · simp only [dualCauchyEuler, Fin.prod_univ_one, Fin.prod_univ_two]
    norm_num

end ConcreteEvaluations

end Automorphic.DominantCauchy
