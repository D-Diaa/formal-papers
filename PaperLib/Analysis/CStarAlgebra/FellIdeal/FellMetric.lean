module

public import Mathlib.Topology.MetricSpace.Closeds
public import PaperLib.Analysis.CStarAlgebra.FellIdeal.AFAlgebra

import PaperLib.Topology.FellMetric

/-!
# Aguilar's Metric on Closed Two-Sided Ideals, Fell Metrization, and Hausdorff Correspondence

This module establishes the metrization of the Fell topology on the closed two-sided ideal space
`PaperLib.CStarAlgebra.ClosedTwoSidedIdeal A` of an AF $C^*$-algebra (Aguilar 2019, Theorem 3.22),
the commutative Hausdorff–Fell correspondence for $C(X, \mathbb{C})$ over compact metric spaces
$X$ (Beer 1993, Corollary 5.1.11), and concrete quantitative witnesses on $C([0, 1], \mathbb{C})$
and $C(\mathbb{N} \cup \{\infty\}, \mathrm{M}_2(\mathbb{C}))$:

1. **Aguilar's ultrametric $d_{\varphi, \mathcal{I}}$ (`PaperLib.CStarAlgebra.aguilarIdealDist`)**:
   given a sequence `seq : ℕ+ → StarSubalgebra ℂ A`, defines
   `aguilarIdealDist seq I J = 2 ^ (-m)` where `m ≥ 1` is the least index with
   `I ∩ seq m ≠ J ∩ seq m` (and `0` if none exists or `I = J`), proving nonnegativity, symmetry,
   boundedness by `1 / 2`, positive definiteness and exact power-level characterizations under
   `PaperLib.CStarAlgebra.IsAFInductiveSeq seq`, and the ultrametric triangle inequality.
2. **Projection hull-complement compactness and Fell metrization**:
   for every $*$-projection `p : A` in a unital $C^*$-algebra `A`, the primitive ideal locus
   `primOpen (ClosedTwoSidedIdeal.closedIdealSpan {p}).toTwoSidedIdeal` is compact in
   `PrimIdealSpace A` (proved via Murphy 1990, Theorem 5.4.7 and quotient norms of star
   projections). Consequently, for any AF inductive sequence `seq`, each finite-stage equality
   locus `{J | J ∩ seq n = I ∩ seq n}` is Fell-clopen, so the non-instance metric space
   `PaperLib.CStarAlgebra.aguilarMetricSpace seq hseq` induces the exact Fell topology
   (`PaperLib.CStarAlgebra.aguilarMetricSpace_toTopologicalSpace_eq`), yielding compactness of the
   metric space and Hausdorffness of the Fell topology on every AF $C^*$-algebra.
3. **Commutative Hausdorff correspondence**:
   for every compact metric space `X : Type u`, identifies
   `PaperLib.CStarAlgebra.ClosedTwoSidedIdeal C(X, ℂ)` with `TopologicalSpace.Closeds X`
   (`PaperLib.ContinuousMap.closedTwoSidedIdealHomeomorphCloseds`) and proper closed ideals with
   `TopologicalSpace.NonemptyCompacts X`
   (`PaperLib.ContinuousMap.properClosedTwoSidedIdealHomeomorphNonemptyCompacts`), characterizing
   Fell convergence via `PaperLib.ContinuousMap.hausdorffIdealEDist` and (when ideals are proper)
   `PaperLib.ContinuousMap.hausdorffIdealDist`.
4. **Concrete witnesses**:
   evaluates `PaperLib.ContinuousMap.hausdorffIdealEDist` between `⊤` and `⊥` on
   `C(unitInterval, ℂ)` as `⊤`, `PaperLib.ContinuousMap.hausdorffIdealDist` between `{0}` and
   `{1}` kernel ideals on `unitInterval` as `1`, and `PaperLib.CStarAlgebra.aguilarIdealDist` for
   `PaperLib.CStarAlgebra.onePointMatrixAFSeq` between the `0`- and `1`-evaluation kernels in
   `C(OnePoint ℕ, CStarMatrix (Fin 2) (Fin 2) ℂ)` as `1 / 4`.
All results are proved within standard Lean axioms.

## Main definitions

- `PaperLib.CStarAlgebra.aguilarIdealDist`: Aguilar's ultrametric distance on
  `PaperLib.CStarAlgebra.ClosedTwoSidedIdeal A` relative to `seq : ℕ+ → StarSubalgebra ℂ A`.
- `PaperLib.CStarAlgebra.aguilarMetricSpace`: non-instance `MetricSpace` structure on
  `PaperLib.CStarAlgebra.ClosedTwoSidedIdeal A` attached to an AF inductive sequence.
- `PaperLib.ContinuousMap.closedTwoSidedIdealHomeomorphCloseds`: Fell-to-Hausdorff homeomorphism
  onto `TopologicalSpace.Closeds X` for compact metric spaces `X`.
- `PaperLib.ContinuousMap.properClosedTwoSidedIdealHomeomorphNonemptyCompacts`: homeomorphism
  from proper closed two-sided ideals onto `TopologicalSpace.NonemptyCompacts X`.
- `PaperLib.ContinuousMap.hausdorffIdealEDist`, `PaperLib.ContinuousMap.hausdorffIdealDist`:
  extended and real-valued Hausdorff distances between zero sets of ideals in $C(X, \mathbb{C})$.

## Main results

- `PaperLib.CStarAlgebra.aguilarIdealDist_def`,
  `PaperLib.CStarAlgebra.aguilarIdealDist_self`,
  `PaperLib.CStarAlgebra.aguilarIdealDist_nonneg`,
  `PaperLib.CStarAlgebra.aguilarIdealDist_comm`,
  `PaperLib.CStarAlgebra.aguilarIdealDist_of_ne`,
  `PaperLib.CStarAlgebra.aguilarIdealDist_eq_zero_iff`,
  `PaperLib.CStarAlgebra.aguilarIdealDist_pos`,
  `PaperLib.CStarAlgebra.aguilarIdealDist_le_half`,
  `PaperLib.CStarAlgebra.aguilarIdealDist_lt_pow_iff`,
  `PaperLib.CStarAlgebra.aguilarIdealDist_le_pow_iff`,
  `PaperLib.CStarAlgebra.aguilarIdealDist_triangle_max`,
  `PaperLib.CStarAlgebra.aguilarIdealDist_triangle`: metric, dyadic-ball, and ultrametric
  properties of `PaperLib.CStarAlgebra.aguilarIdealDist`.
- `PaperLib.CStarAlgebra.isCompact_primOpen_closedIdealSpan_of_isStarProjection`,
  `PaperLib.CStarAlgebra.aguilarMetricSpace_toTopologicalSpace_eq`,
  `PaperLib.CStarAlgebra.isOpen_fell_iff_aguilarIdealDist`,
  `PaperLib.CStarAlgebra.tendsto_fell_iff_tendsto_aguilarIdealDist`,
  `PaperLib.CStarAlgebra.compactSpace_aguilarMetricSpace`,
  `PaperLib.CStarAlgebra.t2Space_fell_of_isAFAlgebra`: projection hull-complement compactness and
  Aguilar's Fell metrization theorem for AF $C^*$-algebras.
- `PaperLib.ContinuousMap.closedTwoSidedIdealHomeomorphCloseds_def`,
  `PaperLib.ContinuousMap.mem_closedTwoSidedIdealHomeomorphCloseds`,
  `PaperLib.ContinuousMap.closedTwoSidedIdealHomeomorphCloseds_closedIdealOfClosed`,
  `PaperLib.ContinuousMap.closedTwoSidedIdealHomeomorphCloseds_symm_apply`,
  `PaperLib.ContinuousMap.closedTwoSidedIdealHomeomorphCloseds_bot`,
  `PaperLib.ContinuousMap.closedTwoSidedIdealHomeomorphCloseds_top`,
  `PaperLib.ContinuousMap.properClosedTwoSidedIdealHomeomorphNonemptyCompacts_def`,
  `PaperLib.ContinuousMap.coe_properClosedTwoSidedIdealHomeomorphNonemptyCompacts`,
  `PaperLib.ContinuousMap.val_properClosedTwoSidedIdealHomeomorphNonemptyCompacts_symm`:
  homeomorphism API for closed and nonempty compact zero-set correspondences.
- `PaperLib.ContinuousMap.hausdorffIdealEDist_def`,
  `PaperLib.ContinuousMap.hausdorffIdealEDist_self`,
  `PaperLib.ContinuousMap.hausdorffIdealEDist_comm`,
  `PaperLib.ContinuousMap.hausdorffIdealEDist_triangle`,
  `PaperLib.ContinuousMap.hausdorffIdealEDist_eq_zero_iff`,
  `PaperLib.ContinuousMap.hausdorffIdealDist_def`,
  `PaperLib.ContinuousMap.hausdorffIdealDist_self`,
  `PaperLib.ContinuousMap.hausdorffIdealDist_nonneg`,
  `PaperLib.ContinuousMap.hausdorffIdealDist_comm`,
  `PaperLib.ContinuousMap.hausdorffIdealDist_eq_dist_of_ne_top`,
  `PaperLib.ContinuousMap.hausdorffIdealDist_eq_zero_iff_of_ne_top`,
  `PaperLib.ContinuousMap.hausdorffIdealDist_triangle_of_ne_top`,
  `PaperLib.ContinuousMap.tendsto_fell_iff_hausdorffIdealEDist`,
  `PaperLib.ContinuousMap.tendsto_fell_iff_hausdorffIdealDist_of_ne_top`: Hausdorff metric
  identities and Fell-convergence equivalences on $C(X, \mathbb{C})$.
- `PaperLib.ContinuousMap.hausdorffIdealEDist_top_bot_unitInterval`,
  `PaperLib.ContinuousMap.hausdorffIdealDist_singletons_unitInterval`,
  `PaperLib.CStarAlgebra.aguilarIdealDist_onePointMatrixAFSeq_eval_zero_one`: concrete
  quantitative witnesses on `C(unitInterval, ℂ)` and
  `C(OnePoint ℕ, CStarMatrix (Fin 2) (Fin 2) ℂ)`.

## References

- K. Aguilar (2019), Theorem 3.22 (Fell metrization for AF $C^*$-algebras via stage-agreement
  ultrametrics).
- G. Beer, *Topologies on Closed and Closed Convex Sets*, Springer Netherlands, 1993
  (`DOI: 10.1007/978-94-015-8149-3`), Corollary 5.1.11.
- O. Bratteli, *Inductive limits of finite dimensional $C^*$-algebras*, Transactions of the
  American Mathematical Society **171** (1972), 195–234 (`DOI: 10.2307/1996380`).
- K. R. Davidson, *$C^*$-Algebras by Example*, Fields Institute Monographs, vol. 6,
  American Mathematical Society, Providence, RI, 1996 (`DOI: 10.1090/fim/006`), Chapter III.
- J. M. G. Fell, *The structure of algebras of operator fields*, Acta Mathematica **106** (1961),
  no. 3–4, 233–280 (`DOI: 10.1007/bf02545788`).
- J. M. G. Fell, *A Hausdorff topology for the closed subsets of a locally compact non-Hausdorff
  space*, Proceedings of the American Mathematical Society **13** (1962), no. 3, 472–476
  (`DOI: 10.1090/s0002-9939-1962-0139135-6`).
- G. J. Murphy, *$C^*$-Algebras and Operator Theory*, Academic Press, Boston, 1990
  (`DOI: 10.1016/c2009-0-22289-6`), Theorem 5.4.7.
-/

public section

open Filter Topology
open scoped CStarAlgebra ComplexOrder ENNReal OnePoint

namespace PaperLib

namespace CStarAlgebra

open _root_.CStarAlgebra

/-! ### Section 1: Aguilar's Ultrametric on `ClosedTwoSidedIdeal A` -/

section AguilarMetric

variable {A : Type*} [CStarAlgebra A]

private lemma find_eq_of_iff {p q : ℕ → Prop} [DecidablePred p] [DecidablePred q]
    (hp : ∃ n, p n) (hq : ∃ n, q n) (h : ∀ n, p n ↔ q n) :
    Nat.find hp = Nat.find hq :=
  le_antisymm
    (Nat.find_min' hp ((h _).mpr (Nat.find_spec hq)))
    (Nat.find_min' hq ((h _).mp (Nat.find_spec hp)))

/-- Aguilar's ultrametric distance `d_{φ, I}` between closed two-sided ideals `I` and `J` of a
unital complex $C^*$-algebra `A` relative to a sequence `seq : ℕ+ → StarSubalgebra ℂ A`, equal to
`2 ^ (-m)` at the first index `m ≥ 1` where `I ∩ seq m ≠ J ∩ seq m` (and `0` if `I = J` or no
such index exists). -/
noncomputable def aguilarIdealDist (seq : ℕ+ → StarSubalgebra ℂ A)
    (I J : ClosedTwoSidedIdeal A) : ℝ := by
  classical
  exact if I = J then 0 else
    if hex : ∃ m : ℕ, ∃ hm : 1 ≤ m,
        (I : Set A) ∩ (seq ⟨m, hm⟩ : Set A) ≠ (J : Set A) ∩ (seq ⟨m, hm⟩ : Set A) then
      (2 : ℝ) ^ (-(Nat.find hex : ℤ))
    else 0

/-- Definitional unfolding of `PaperLib.CStarAlgebra.aguilarIdealDist`. -/
theorem aguilarIdealDist_def (seq : ℕ+ → StarSubalgebra ℂ A) (I J : ClosedTwoSidedIdeal A) :
    aguilarIdealDist seq I J = by
      classical
      exact if I = J then 0 else
        if hex : ∃ m : ℕ, ∃ hm : 1 ≤ m,
            (I : Set A) ∩ (seq ⟨m, hm⟩ : Set A) ≠ (J : Set A) ∩ (seq ⟨m, hm⟩ : Set A) then
          (2 : ℝ) ^ (-(Nat.find hex : ℤ))
        else 0 := by
  rfl

private lemma aguilarIdealDist_eq_zpow_of_ne (seq : ℕ+ → StarSubalgebra ℂ A)
    {I J : ClosedTwoSidedIdeal A} (hIJ : I ≠ J)
    (hex : ∃ m : ℕ, ∃ hm : 1 ≤ m,
      (I : Set A) ∩ (seq ⟨m, hm⟩ : Set A) ≠ (J : Set A) ∩ (seq ⟨m, hm⟩ : Set A)) :
    aguilarIdealDist seq I J = by
      classical
      exact (2 : ℝ) ^ (-(Nat.find hex : ℤ)) := by
  classical
  rw [aguilarIdealDist_def]
  split_ifs with h1
  · exact absurd h1 hIJ
  · exact congrArg (fun k : ℕ ↦ (2 : ℝ) ^ (-(k : ℤ))) (find_eq_of_iff _ hex fun _ ↦ Iff.rfl)

/-- Distance from a closed two-sided ideal to itself under `aguilarIdealDist` is zero. -/
@[simp, grind =]
theorem aguilarIdealDist_self (seq : ℕ+ → StarSubalgebra ℂ A) (I : ClosedTwoSidedIdeal A) :
    aguilarIdealDist seq I I = 0 := by
  classical
  rw [aguilarIdealDist_def]
  simp

/-- `aguilarIdealDist` is nonnegative. -/
theorem aguilarIdealDist_nonneg (seq : ℕ+ → StarSubalgebra ℂ A)
    (I J : ClosedTwoSidedIdeal A) : 0 ≤ aguilarIdealDist seq I J := by
  classical
  rw [aguilarIdealDist_def]
  split_ifs
  · exact le_rfl
  · positivity
  · exact le_rfl

/-- `aguilarIdealDist` is symmetric in its two ideal arguments. -/
theorem aguilarIdealDist_comm (seq : ℕ+ → StarSubalgebra ℂ A)
    (I J : ClosedTwoSidedIdeal A) :
    aguilarIdealDist seq I J = aguilarIdealDist seq J I := by
  classical
  by_cases hIJ : I = J
  · subst hIJ; rfl
  · by_cases hex : ∃ m : ℕ, ∃ hm : 1 ≤ m,
        (I : Set A) ∩ (seq ⟨m, hm⟩ : Set A) ≠ (J : Set A) ∩ (seq ⟨m, hm⟩ : Set A)
    · have hex' : ∃ m : ℕ, ∃ hm : 1 ≤ m,
          (J : Set A) ∩ (seq ⟨m, hm⟩ : Set A) ≠ (I : Set A) ∩ (seq ⟨m, hm⟩ : Set A) :=
        let ⟨m, hm, hne⟩ := hex
        ⟨m, hm, hne.symm⟩
      rw [aguilarIdealDist_eq_zpow_of_ne seq hIJ hex,
        aguilarIdealDist_eq_zpow_of_ne seq (Ne.symm hIJ) hex']
      exact congrArg (fun k : ℕ ↦ (2 : ℝ) ^ (-(k : ℤ)))
        (find_eq_of_iff hex hex' fun _ ↦ exists_congr fun _ ↦ ne_comm)
    · have hex' : ¬ ∃ m : ℕ, ∃ hm : 1 ≤ m,
          (J : Set A) ∩ (seq ⟨m, hm⟩ : Set A) ≠ (I : Set A) ∩ (seq ⟨m, hm⟩ : Set A) := by
        rintro ⟨m, hm, hne⟩
        exact hex ⟨m, hm, hne.symm⟩
      rw [aguilarIdealDist_def, aguilarIdealDist_def]
      split_ifs <;> rfl

/-- Explicit power formula for `aguilarIdealDist` on distinct ideals relative to an AF inductive
sequence `seq`. -/
theorem aguilarIdealDist_of_ne {seq : ℕ+ → StarSubalgebra ℂ A} (hseq : IsAFInductiveSeq seq)
    {I J : ClosedTwoSidedIdeal A} (hIJ : I ≠ J) : by
      classical
      exact let hex : ∃ m : ℕ, ∃ hm : 1 ≤ m,
          (I : Set A) ∩ (seq ⟨m, hm⟩ : Set A) ≠ (J : Set A) ∩ (seq ⟨m, hm⟩ : Set A) :=
        let ⟨n, hn⟩ := ClosedTwoSidedIdeal.exists_inter_ne_of_ne hseq hIJ
        ⟨n.1, n.2, hn⟩
      aguilarIdealDist seq I J = (2 : ℝ) ^ (-(Nat.find hex : ℤ)) := by
  classical
  intro hex
  exact aguilarIdealDist_eq_zpow_of_ne seq hIJ hex

/-- Relative to an AF inductive sequence `seq`, `aguilarIdealDist seq I J = 0` iff `I = J`. -/
theorem aguilarIdealDist_eq_zero_iff {seq : ℕ+ → StarSubalgebra ℂ A}
    (hseq : IsAFInductiveSeq seq) {I J : ClosedTwoSidedIdeal A} :
    aguilarIdealDist seq I J = 0 ↔ I = J := by
  refine ⟨fun h ↦ by_contra fun hIJ ↦ ?_, fun h ↦ h ▸ aguilarIdealDist_self seq I⟩
  rw [aguilarIdealDist_of_ne hseq hIJ] at h
  exact (zpow_pos (by norm_num : (0 : ℝ) < 2) _).ne' h

/-- Relative to an AF inductive sequence `seq`, distinct closed two-sided ideals have strictly
positive `aguilarIdealDist`. -/
theorem aguilarIdealDist_pos {seq : ℕ+ → StarSubalgebra ℂ A} (hseq : IsAFInductiveSeq seq)
    {I J : ClosedTwoSidedIdeal A} (hIJ : I ≠ J) :
    0 < aguilarIdealDist seq I J :=
  lt_of_le_of_ne (aguilarIdealDist_nonneg seq I J)
    (Ne.symm ((aguilarIdealDist_eq_zero_iff hseq).not.mpr hIJ))

/-- `aguilarIdealDist` is uniformly bounded above by `1 / 2`. -/
theorem aguilarIdealDist_le_half (seq : ℕ+ → StarSubalgebra ℂ A)
    (I J : ClosedTwoSidedIdeal A) : aguilarIdealDist seq I J ≤ 1 / 2 := by
  classical
  rw [aguilarIdealDist_def]
  split_ifs with hIJ hex
  · norm_num
  · obtain ⟨hm, _⟩ := Nat.find_spec hex
    have hle : -(Nat.find hex : ℤ) ≤ -1 := by omega
    calc (2 : ℝ) ^ (-(Nat.find hex : ℤ))
        ≤ (2 : ℝ) ^ (-1 : ℤ) := zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hle
      _ = 1 / 2 := by norm_num
  · norm_num

/-- Strict dyadic-ball characterization for `aguilarIdealDist`: relative to an AF inductive
sequence `seq`, `aguilarIdealDist seq I J < 2 ^ (-n)` iff `I ∩ seq n = J ∩ seq n`. -/
theorem aguilarIdealDist_lt_pow_iff {seq : ℕ+ → StarSubalgebra ℂ A}
    (hseq : IsAFInductiveSeq seq) (I J : ClosedTwoSidedIdeal A) (n : ℕ+) :
    aguilarIdealDist seq I J < (2 : ℝ) ^ (-((n : ℕ) : ℤ)) ↔
      (I : Set A) ∩ (seq n : Set A) = (J : Set A) ∩ (seq n : Set A) := by
  classical
  constructor
  · intro hlt
    by_cases hIJ : I = J
    · subst hIJ; rfl
    · obtain ⟨k, hk⟩ := ClosedTwoSidedIdeal.exists_inter_ne_of_ne hseq hIJ
      have hex : ∃ m : ℕ, ∃ hm : 1 ≤ m,
          (I : Set A) ∩ (seq ⟨m, hm⟩ : Set A) ≠ (J : Set A) ∩ (seq ⟨m, hm⟩ : Set A) :=
        ⟨k.1, k.2, hk⟩
      rw [aguilarIdealDist_eq_zpow_of_ne seq hIJ hex] at hlt
      have hexp : -(Nat.find hex : ℤ) < -((n : ℕ) : ℤ) :=
        (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp hlt
      have hn_lt : (n : ℕ) < Nat.find hex := by omega
      have hmin := Nat.find_min hex hn_lt
      push Not at hmin
      exact hmin n.2
  · intro heq
    by_cases hIJ : I = J
    · subst hIJ
      rw [aguilarIdealDist_self]
      exact zpow_pos (by norm_num : (0 : ℝ) < 2) _
    · obtain ⟨k, hk⟩ := ClosedTwoSidedIdeal.exists_inter_ne_of_ne hseq hIJ
      have hex : ∃ m : ℕ, ∃ hm : 1 ≤ m,
          (I : Set A) ∩ (seq ⟨m, hm⟩ : Set A) ≠ (J : Set A) ∩ (seq ⟨m, hm⟩ : Set A) :=
        ⟨k.1, k.2, hk⟩
      rw [aguilarIdealDist_eq_zpow_of_ne seq hIJ hex]
      obtain ⟨hm, hne⟩ := Nat.find_spec hex
      have hn_lt_find : (n : ℕ) < Nat.find hex := by
        by_contra hle
        have hmn : (⟨Nat.find hex, hm⟩ : ℕ+) ≤ n := Nat.le_of_not_lt hle
        have hsub : (seq ⟨Nat.find hex, hm⟩ : Set A) ⊆ (seq n : Set A) := hseq.2.1 hmn
        apply hne
        calc (I : Set A) ∩ (seq ⟨Nat.find hex, hm⟩ : Set A)
            = ((I : Set A) ∩ (seq n : Set A)) ∩ (seq ⟨Nat.find hex, hm⟩ : Set A) := by
              rw [Set.inter_assoc, Set.inter_eq_right.mpr hsub]
          _ = ((J : Set A) ∩ (seq n : Set A)) ∩ (seq ⟨Nat.find hex, hm⟩ : Set A) := by
              rw [heq]
          _ = (J : Set A) ∩ (seq ⟨Nat.find hex, hm⟩ : Set A) := by
              rw [Set.inter_assoc, Set.inter_eq_right.mpr hsub]
      have hexp : -(Nat.find hex : ℤ) < -((n : ℕ) : ℤ) := by omega
      exact zpow_lt_zpow_right₀ (by norm_num : (1 : ℝ) < 2) hexp

/-- Closed dyadic-ball characterization for `aguilarIdealDist`:
`aguilarIdealDist seq I J ≤ 2 ^ (-n)` iff `I` and `J` have identical intersections with `seq k`
for all `k < n`. -/
theorem aguilarIdealDist_le_pow_iff (seq : ℕ+ → StarSubalgebra ℂ A)
    (I J : ClosedTwoSidedIdeal A) (n : ℕ+) :
    aguilarIdealDist seq I J ≤ (2 : ℝ) ^ (-((n : ℕ) : ℤ)) ↔
      ∀ k : ℕ+, k < n → (I : Set A) ∩ (seq k : Set A) = (J : Set A) ∩ (seq k : Set A) := by
  classical
  constructor
  · intro hle k hkn
    by_contra hne
    have hIJ : I ≠ J := fun h ↦ hne (by subst h; rfl)
    have hex : ∃ m : ℕ, ∃ hm : 1 ≤ m,
        (I : Set A) ∩ (seq ⟨m, hm⟩ : Set A) ≠ (J : Set A) ∩ (seq ⟨m, hm⟩ : Set A) :=
      ⟨(k : ℕ), k.2, hne⟩
    have hfind_le : Nat.find hex ≤ (k : ℕ) := Nat.find_min' hex ⟨k.2, hne⟩
    rw [aguilarIdealDist_eq_zpow_of_ne seq hIJ hex] at hle
    have hkn' : (k : ℕ) < (n : ℕ) := hkn
    have hexp : -((n : ℕ) : ℤ) < -((k : ℕ) : ℤ) := by omega
    have hpow_le : (2 : ℝ) ^ (-((k : ℕ) : ℤ)) ≤ (2 : ℝ) ^ (-(Nat.find hex : ℤ)) :=
      zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
    have hpow_lt : (2 : ℝ) ^ (-((n : ℕ) : ℤ)) < (2 : ℝ) ^ (-((k : ℕ) : ℤ)) :=
      zpow_lt_zpow_right₀ (by norm_num : (1 : ℝ) < 2) hexp
    linarith
  · intro hall
    rw [aguilarIdealDist_def]
    split_ifs with hIJ hex
    · exact (zpow_pos (by norm_num : (0 : ℝ) < 2) _).le
    · obtain ⟨hm, hne⟩ := Nat.find_spec hex
      have hn_le : (n : ℕ) ≤ Nat.find hex := by
        by_contra hlt
        have hlt' : Nat.find hex < (n : ℕ) := Nat.lt_of_not_ge hlt
        have hk : (⟨Nat.find hex, hm⟩ : ℕ+) < n := hlt'
        exact hne (hall ⟨Nat.find hex, hm⟩ hk)
      have hexp : -(Nat.find hex : ℤ) ≤ -((n : ℕ) : ℤ) := by omega
      exact zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hexp
    · exact (zpow_pos (by norm_num : (0 : ℝ) < 2) _).le

/-- **Ultrametric triangle inequality** for `aguilarIdealDist`. -/
theorem aguilarIdealDist_triangle_max (seq : ℕ+ → StarSubalgebra ℂ A)
    (I J K : ClosedTwoSidedIdeal A) :
    aguilarIdealDist seq I K ≤ max (aguilarIdealDist seq I J) (aguilarIdealDist seq J K) := by
  classical
  by_cases hIK : I = K
  · subst hIK
    rw [aguilarIdealDist_self]
    exact le_max_of_le_left (aguilarIdealDist_nonneg seq I J)
  · by_cases hexIK : ∃ m : ℕ, ∃ hm : 1 ≤ m,
        (I : Set A) ∩ (seq ⟨m, hm⟩ : Set A) ≠ (K : Set A) ∩ (seq ⟨m, hm⟩ : Set A)
    · rw [aguilarIdealDist_eq_zpow_of_ne seq hIK hexIK]
      obtain ⟨hm, hneIK⟩ := Nat.find_spec hexIK
      set m := Nat.find hexIK
      by_cases hIJ_eq :
          (I : Set A) ∩ (seq ⟨m, hm⟩ : Set A) = (J : Set A) ∩ (seq ⟨m, hm⟩ : Set A)
      · have hJK_ne :
            (J : Set A) ∩ (seq ⟨m, hm⟩ : Set A) ≠ (K : Set A) ∩ (seq ⟨m, hm⟩ : Set A) :=
          fun hJK_eq ↦ hneIK (hIJ_eq.trans hJK_eq)
        have hJK : J ≠ K := fun h ↦ hJK_ne (by subst h; rfl)
        have hexJK : ∃ r : ℕ, ∃ hr : 1 ≤ r,
            (J : Set A) ∩ (seq ⟨r, hr⟩ : Set A) ≠ (K : Set A) ∩ (seq ⟨r, hr⟩ : Set A) :=
          ⟨m, hm, hJK_ne⟩
        have hfind_le : Nat.find hexJK ≤ m := Nat.find_min' hexJK ⟨hm, hJK_ne⟩
        have hle : (2 : ℝ) ^ (-(m : ℤ)) ≤ aguilarIdealDist seq J K := by
          rw [aguilarIdealDist_eq_zpow_of_ne seq hJK hexJK]
          exact zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
        exact hle.trans (le_max_right _ _)
      · have hIJ : I ≠ J := fun h ↦ hIJ_eq (by subst h; rfl)
        have hexIJ : ∃ r : ℕ, ∃ hr : 1 ≤ r,
            (I : Set A) ∩ (seq ⟨r, hr⟩ : Set A) ≠ (J : Set A) ∩ (seq ⟨r, hr⟩ : Set A) :=
          ⟨m, hm, hIJ_eq⟩
        have hfind_le : Nat.find hexIJ ≤ m := Nat.find_min' hexIJ ⟨hm, hIJ_eq⟩
        have hle : (2 : ℝ) ^ (-(m : ℤ)) ≤ aguilarIdealDist seq I J := by
          rw [aguilarIdealDist_eq_zpow_of_ne seq hIJ hexIJ]
          exact zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
        exact hle.trans (le_max_left _ _)
    · have hzero : aguilarIdealDist seq I K = 0 := by
        rw [aguilarIdealDist_def]
        split_ifs
        rfl
      rw [hzero]
      exact le_max_of_le_left (aguilarIdealDist_nonneg seq I J)

/-- Triangle inequality for `aguilarIdealDist`. -/
theorem aguilarIdealDist_triangle (seq : ℕ+ → StarSubalgebra ℂ A)
    (I J K : ClosedTwoSidedIdeal A) :
    aguilarIdealDist seq I K ≤ aguilarIdealDist seq I J + aguilarIdealDist seq J K :=
  (aguilarIdealDist_triangle_max seq I J K).trans
    (max_le (le_add_of_nonneg_right (aguilarIdealDist_nonneg seq J K))
      (le_add_of_nonneg_left (aguilarIdealDist_nonneg seq I J)))

end AguilarMetric

/-! ### Section 2: Projection Hull-Complement Compactness and Fell Metrization -/

section FellMetrization

universe u

/-- For any $*$-projection `p` in a unital complex $C^*$-algebra `A : Type u`, the primitive-ideal
open set `primOpen (closedIdealSpan {p}).toTwoSidedIdeal = {P | p ∉ P.ideal}` is compact in
`PrimIdealSpace A`. -/
theorem isCompact_primOpen_closedIdealSpan_of_isStarProjection {A : Type u} [CStarAlgebra A]
    {p : A} (hp : IsStarProjection p) :
    IsCompact (primOpen (ClosedTwoSidedIdeal.closedIdealSpan {p}).toTwoSidedIdeal) := by
  classical
  rw [isCompact_iff_finite_subcover]
  intro ι V hV_open hV_cov
  choose I hI_eq using fun i ↦ isOpen_primIdealSpace_iff.mp (hV_open i)
  let S : Set A := ⋃ t : Finset ι, ((⨆ i ∈ t, I i : TwoSidedIdeal A) : Set A)
  have hS_zero : (0 : A) ∈ S :=
    Set.mem_iUnion.mpr ⟨∅, (⨆ i ∈ (∅ : Finset ι), I i).zero_mem⟩
  have hS_add : ∀ {x y : A}, x ∈ S → y ∈ S → x + y ∈ S := by
    rintro x y hx hy
    rcases Set.mem_iUnion.mp hx with ⟨t₁, hx₁⟩
    rcases Set.mem_iUnion.mp hy with ⟨t₂, hy₂⟩
    have hle₁ : (⨆ i ∈ t₁, I i : TwoSidedIdeal A) ≤ ⨆ i ∈ t₁ ∪ t₂, I i :=
      iSup₂_le fun i hi ↦ le_biSup I (Finset.mem_union_left t₂ hi)
    have hle₂ : (⨆ i ∈ t₂, I i : TwoSidedIdeal A) ≤ ⨆ i ∈ t₁ ∪ t₂, I i :=
      iSup₂_le fun i hi ↦ le_biSup I (Finset.mem_union_right t₁ hi)
    exact Set.mem_iUnion.mpr ⟨t₁ ∪ t₂, TwoSidedIdeal.add_mem _ (hle₁ hx₁) (hle₂ hy₂)⟩
  have hS_neg : ∀ {x : A}, x ∈ S → -x ∈ S := by
    rintro x hx
    rcases Set.mem_iUnion.mp hx with ⟨t, hxt⟩
    exact Set.mem_iUnion.mpr ⟨t, TwoSidedIdeal.neg_mem _ hxt⟩
  have hS_left : ∀ {a x : A}, x ∈ S → a * x ∈ S := by
    rintro a x hx
    rcases Set.mem_iUnion.mp hx with ⟨t, hxt⟩
    exact Set.mem_iUnion.mpr ⟨t, TwoSidedIdeal.mul_mem_left _ a x hxt⟩
  have hS_right : ∀ {x b : A}, x ∈ S → x * b ∈ S := by
    rintro x b hx
    rcases Set.mem_iUnion.mp hx with ⟨t, hxt⟩
    exact Set.mem_iUnion.mpr ⟨t, TwoSidedIdeal.mul_mem_right _ x b hxt⟩
  let M : TwoSidedIdeal A :=
    TwoSidedIdeal.mk' S hS_zero hS_add hS_neg hS_left hS_right
  have hM_coe : (M : Set A) = S := TwoSidedIdeal.coe_mk' _ _ _ _ _ _
  have hI_le_M (i : ι) : I i ≤ M := fun x hx ↦ by
    rw [← SetLike.mem_coe, hM_coe]
    refine Set.mem_iUnion.mpr ⟨{i}, ?_⟩
    exact (le_biSup I (Finset.mem_singleton_self i) :
      I i ≤ ⨆ j ∈ ({i} : Finset ι), I j) hx
  let K : ClosedTwoSidedIdeal A :=
    ⟨M.topologicalClosure, TwoSidedIdeal.isClosed_topologicalClosure M⟩
  have hp_mem_K : p ∈ K := by
    rw [ClosedTwoSidedIdeal.mem_iff_forall_primIdeal]
    intro P hKP
    by_contra hpP
    have hnot_span : ¬ (ClosedTwoSidedIdeal.closedIdealSpan {p}).toTwoSidedIdeal ≤ P.ideal := by
      intro hle
      have hle' : ClosedTwoSidedIdeal.closedIdealSpan {p} ≤ ⟨P.ideal, P.isPrimitive.isClosed⟩ :=
        hle
      exact hpP (ClosedTwoSidedIdeal.closedIdealSpan_le_iff.mp hle' rfl)
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hV_cov hnot_span)
    rw [hI_eq i, mem_primOpen_iff] at hi
    exact hi ((hI_le_M i).trans ((TwoSidedIdeal.le_topologicalClosure M).trans hKP))
  have hp_closure : p ∈ closure (M : Set A) :=
    TwoSidedIdeal.mem_topologicalClosure.mp (ClosedTwoSidedIdeal.mem_toTwoSidedIdeal.mpr hp_mem_K)
  obtain ⟨a, haM, hpa⟩ := Metric.mem_closure_iff.mp hp_closure 1 zero_lt_one
  rw [hM_coe] at haM
  obtain ⟨t, hat⟩ := Set.mem_iUnion.mp haM
  let Jt : TwoSidedIdeal A := (⨆ i ∈ t, I i : TwoSidedIdeal A).topologicalClosure
  have hJt_closed : IsClosed (Jt : Set A) := TwoSidedIdeal.isClosed_topologicalClosure _
  let π : A →⋆ₙₐ[ℂ] (A ⧸ Jt) := TwoSidedIdeal.Quotient.mkStarAlgHom Jt
  have hq_proj : IsStarProjection (π p) := hp.map π
  have hq_sq : ‖π p‖ ^ 2 = ‖π p‖ := by
    rw [sq, ← CStarRing.norm_star_mul_self, hq_proj.isSelfAdjoint.star_eq,
      hq_proj.isIdempotentElem.eq]
  have ha_mem_Jt : a ∈ Jt := TwoSidedIdeal.le_topologicalClosure _ hat
  have hπ_eq : π p = TwoSidedIdeal.Quotient.mk Jt (p - a) := by
    rw [TwoSidedIdeal.Quotient.mkStarAlgHom_apply, map_sub,
      TwoSidedIdeal.Quotient.eq_zero_iff_mem.mpr ha_mem_Jt, sub_zero]
  have hq_norm_lt : ‖π p‖ < 1 := by
    rw [hπ_eq]
    calc ‖TwoSidedIdeal.Quotient.mk Jt (p - a)‖
        ≤ ‖p - a‖ := TwoSidedIdeal.Quotient.norm_mk_le Jt (p - a)
      _ = dist p a := (dist_eq_norm p a).symm
      _ < 1 := hpa
  have hq_zero : π p = 0 := by
    have hnorm0 : ‖π p‖ = 0 := by
      have hmul : ‖π p‖ * (1 - ‖π p‖) = 0 := by linarith
      rcases mul_eq_zero.mp hmul with h0 | h1
      · exact h0
      · linarith
    exact norm_eq_zero.mp hnorm0
  have hp_mem_Jt : p ∈ Jt := by
    rw [← TwoSidedIdeal.Quotient.eq_zero_iff_mem, ← TwoSidedIdeal.Quotient.mkStarAlgHom_apply Jt]
    exact hq_zero
  refine ⟨t, fun P hP ↦ ?_⟩
  rw [mem_primOpen_iff] at hP
  have hpP : p ∉ P.ideal := fun hmem ↦
    hP (ClosedTwoSidedIdeal.closedIdealSpan_le_iff.mpr (Set.singleton_subset_iff.mpr hmem) :
      ClosedTwoSidedIdeal.closedIdealSpan {p} ≤ ⟨P.ideal, P.isPrimitive.isClosed⟩)
  by_contra hnot
  simp only [Set.mem_iUnion, exists_prop, not_exists, not_and] at hnot
  have hJt_le : Jt ≤ P.ideal := by
    refine (TwoSidedIdeal.topologicalClosure_le_iff _ P.ideal P.isPrimitive.isClosed).mpr
      (iSup₂_le fun i hit ↦ ?_)
    have hnotV : P ∉ V i := fun hPV ↦ hnot i hit hPV
    rw [hI_eq i, mem_primOpen_iff, not_not] at hnotV
    exact hnotV
  exact hpP (hJt_le hp_mem_Jt)

private lemma isOpen_fell_mem_proj {A : Type u} [CStarAlgebra A] {p : A}
    (hp : IsStarProjection p) :
    IsOpen {J : ClosedTwoSidedIdeal A | p ∈ J} ∧
      IsOpen {J : ClosedTwoSidedIdeal A | p ∉ J} := by
  let K : Set (PrimIdealSpace A) :=
    primOpen (ClosedTwoSidedIdeal.closedIdealSpan {p}).toTwoSidedIdeal
  have hK_open : IsOpen K := isOpen_primOpen _
  have hK_compact : IsCompact K := isCompact_primOpen_closedIdealSpan_of_isStarProjection hp
  have hiff (J : ClosedTwoSidedIdeal A) :
      p ∈ J ↔ J.fell ∈ TopologicalSpace.ChabautyCloseds.chabautyMiss K := by
    rw [TopologicalSpace.ChabautyCloseds.mem_chabautyMiss, Set.disjoint_left,
      ClosedTwoSidedIdeal.mem_iff_forall_primIdeal J]
    refine ⟨fun h P hPJ hPK ↦ ?_, fun h P hJP ↦ ?_⟩
    · rw [SetLike.mem_coe, ClosedTwoSidedIdeal.mem_fell] at hPJ
      rw [mem_primOpen_iff] at hPK
      exact hPK (ClosedTwoSidedIdeal.closedIdealSpan_le_iff.mpr
        (Set.singleton_subset_iff.mpr (h P hPJ)) :
        ClosedTwoSidedIdeal.closedIdealSpan {p} ≤ ⟨P.ideal, P.isPrimitive.isClosed⟩)
    · by_contra hpP
      have hPK : P ∈ K := by
        rw [mem_primOpen_iff]
        intro hle
        exact hpP (ClosedTwoSidedIdeal.closedIdealSpan_le_iff.mp hle rfl :
          p ∈ (⟨P.ideal, P.isPrimitive.isClosed⟩ : ClosedTwoSidedIdeal A))
      exact h ((ClosedTwoSidedIdeal.mem_fell).mpr hJP) hPK
  have hpre_mem :
      {J : ClosedTwoSidedIdeal A | p ∈ J} =
        ClosedTwoSidedIdeal.fell ⁻¹' TopologicalSpace.ChabautyCloseds.chabautyMiss K := by
    ext J; exact hiff J
  have hpre_notMem :
      {J : ClosedTwoSidedIdeal A | p ∉ J} =
        ClosedTwoSidedIdeal.fell ⁻¹' TopologicalSpace.ChabautyCloseds.chabautyHit K := by
    ext J
    rw [Set.mem_preimage, ← TopologicalSpace.ChabautyCloseds.compl_chabautyMiss K,
      Set.mem_compl_iff]
    exact (hiff J).not
  refine ⟨?_, ?_⟩
  · rw [hpre_mem]
    exact (TopologicalSpace.ChabautyCloseds.isOpen_chabautyMiss hK_compact).preimage
      ClosedTwoSidedIdeal.continuous_fell
  · rw [hpre_notMem]
    exact (TopologicalSpace.ChabautyCloseds.isOpen_chabautyHit hK_open).preimage
      ClosedTwoSidedIdeal.continuous_fell

private lemma isOpen_fell_inter_eq {A : Type u} [CStarAlgebra A]
    {seq : ℕ+ → StarSubalgebra ℂ A} (hseq : IsAFInductiveSeq seq)
    (I : ClosedTwoSidedIdeal A) (n : ℕ+) :
    IsOpen {J : ClosedTwoSidedIdeal A |
      (J : Set A) ∩ (seq n : Set A) = (I : Set A) ∩ (seq n : Set A)} := by
  have _ : FiniteDimensional ℂ (seq n) := hseq.1 n
  have _ : IsClosed ((seq n : StarSubalgebra ℂ A) : Set A) := hseq.isClosed n
  obtain ⟨r, S, hS⟩ := exists_isSimpleSummandDecomp (seq n)
  obtain ⟨e, -, -, he_proj, -, -, -, he_iff, -⟩ := hS.exists_unit_decomp
  have hset :
      {J : ClosedTwoSidedIdeal A |
        (J : Set A) ∩ (seq n : Set A) = (I : Set A) ∩ (seq n : Set A)} =
        ⋂ k : Fin r, {J : ClosedTwoSidedIdeal A | ((e k : A) ∈ J ↔ (e k : A) ∈ I)} := by
    ext J
    simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    have hinter :
        ((J : Set A) ∩ (seq n : Set A) = (I : Set A) ∩ (seq n : Set A)) ↔
          ClosedTwoSidedIdeal.comapStarSubalgebra (seq n) J =
            ClosedTwoSidedIdeal.comapStarSubalgebra (seq n) I := by
      constructor
      · intro h
        refine SetLike.ext fun x ↦ ?_
        rw [ClosedTwoSidedIdeal.mem_comapStarSubalgebra,
          ClosedTwoSidedIdeal.mem_comapStarSubalgebra]
        have hxJ : (x : A) ∈ (J : Set A) ∩ (seq n : Set A) ↔ (x : A) ∈ J :=
          ⟨fun h' ↦ h'.1, fun h' ↦ ⟨h', x.2⟩⟩
        have hxI : (x : A) ∈ (I : Set A) ∩ (seq n : Set A) ↔ (x : A) ∈ I :=
          ⟨fun h' ↦ h'.1, fun h' ↦ ⟨h', x.2⟩⟩
        rw [← hxJ, ← hxI, h]
      · intro h
        ext a
        simp only [Set.mem_inter_iff, SetLike.mem_coe]
        refine ⟨fun ⟨haJ, haS⟩ ↦ ?_, fun ⟨haI, haS⟩ ↦ ?_⟩
        · have hmem : (⟨a, haS⟩ : seq n) ∈ ClosedTwoSidedIdeal.comapStarSubalgebra (seq n) I :=
            h ▸ (ClosedTwoSidedIdeal.mem_comapStarSubalgebra (seq n)).mpr haJ
          exact ⟨(ClosedTwoSidedIdeal.mem_comapStarSubalgebra (seq n)).mp hmem, haS⟩
        · have hmem : (⟨a, haS⟩ : seq n) ∈ ClosedTwoSidedIdeal.comapStarSubalgebra (seq n) J :=
            h.symm ▸ (ClosedTwoSidedIdeal.mem_comapStarSubalgebra (seq n)).mpr haI
          exact ⟨(ClosedTwoSidedIdeal.mem_comapStarSubalgebra (seq n)).mp hmem, haS⟩
    rw [hinter, hS.ideal_ext_iff]
    refine forall_congr' fun k ↦ ?_
    rw [he_iff k (ClosedTwoSidedIdeal.comapStarSubalgebra (seq n) J),
      he_iff k (ClosedTwoSidedIdeal.comapStarSubalgebra (seq n) I),
      ClosedTwoSidedIdeal.mem_comapStarSubalgebra,
      ClosedTwoSidedIdeal.mem_comapStarSubalgebra]
  rw [hset]
  refine isOpen_iInter_of_finite fun k ↦ ?_
  have hp : IsStarProjection ((e k : seq n) : A) := (he_proj k).map (seq n).subtype
  by_cases hkI : ((e k : seq n) : A) ∈ I
  · have hEq :
        {J : ClosedTwoSidedIdeal A | (((e k : seq n) : A) ∈ J ↔ ((e k : seq n) : A) ∈ I)} =
          {J : ClosedTwoSidedIdeal A | ((e k : seq n) : A) ∈ J} := by
      ext J; simp [hkI]
    rw [hEq]
    exact (isOpen_fell_mem_proj hp).1
  · have hEq :
        {J : ClosedTwoSidedIdeal A | (((e k : seq n) : A) ∈ J ↔ ((e k : seq n) : A) ∈ I)} =
          {J : ClosedTwoSidedIdeal A | ((e k : seq n) : A) ∉ J} := by
      ext J; simp [hkI]
    rw [hEq]
    exact (isOpen_fell_mem_proj hp).2

/-- Aguilar's `MetricSpace` structure on `ClosedTwoSidedIdeal A` attached to an AF inductive
sequence `seq`. Kept as a `noncomputable def` rather than a typeclass `instance` to avoid any
`TopologicalSpace` diamond with `ClosedTwoSidedIdeal.instTopologicalSpace`. -/
@[expose, instance_reducible]
noncomputable def aguilarMetricSpace {A : Type u} [CStarAlgebra A]
    (seq : ℕ+ → StarSubalgebra ℂ A) (hseq : IsAFInductiveSeq seq) :
    MetricSpace (ClosedTwoSidedIdeal A) where
  dist := aguilarIdealDist seq
  dist_self := aguilarIdealDist_self seq
  dist_comm := aguilarIdealDist_comm seq
  dist_triangle := aguilarIdealDist_triangle seq
  eq_of_dist_eq_zero := (aguilarIdealDist_eq_zero_iff hseq).mp

private lemma isOpen_metricSpace_iff {α : Type*} (m : MetricSpace α) (s : Set α) :
    @IsOpen α m.toUniformSpace.toTopologicalSpace s ↔
      ∀ x ∈ s, ∃ ε > 0, ∀ y, m.dist y x < ε → y ∈ s :=
  @Metric.isOpen_iff α m.toPseudoMetricSpace s

private lemma tendsto_metricSpace_iff {α ι : Type*} (m : MetricSpace α)
    {l : Filter ι} {u : ι → α} {x : α} :
    @Tendsto ι α u l (@nhds α m.toUniformSpace.toTopologicalSpace x) ↔
      Tendsto (fun i ↦ m.dist (u i) x) l (𝓝 0) := by
  let _ := m
  exact tendsto_iff_dist_tendsto_zero

private lemma t2Space_of_metricSpace {α : Type*} (m : MetricSpace α) :
    @T2Space α m.toUniformSpace.toTopologicalSpace :=
  inferInstance

private lemma isCompact_compl_of_isOpen {α : Type*} [TopologicalSpace α] [CompactSpace α]
    {U : Set α} (hU : IsOpen U) : IsCompact Uᶜ :=
  hU.isClosed_compl.isCompact

private lemma eq_topologicalSpace_of_compact_t2 {α : Type*}
    (τ₁ τ₂ : TopologicalSpace α) (hcomp : @CompactSpace α τ₁) (ht2 : @T2Space α τ₂)
    (hid : @Continuous α α τ₁ τ₂ id) : τ₂ = τ₁ := by
  refine TopologicalSpace.ext (funext fun U ↦ propext ⟨?_, ?_⟩)
  · intro hU
    exact @Continuous.isOpen_preimage α α τ₁ τ₂ id hid U hU
  · intro hU
    have hcomp₁ : @IsCompact α τ₁ Uᶜ := @isCompact_compl_of_isOpen α τ₁ hcomp U hU
    have hcomp₂ : @IsCompact α τ₂ (id '' Uᶜ) := @IsCompact.image α α τ₁ τ₂ Uᶜ id hcomp₁ hid
    rw [Set.image_id] at hcomp₂
    have hclosed₂ : @IsClosed α τ₂ Uᶜ := @IsCompact.isClosed α τ₂ ht2 Uᶜ hcomp₂
    exact (@isClosed_compl_iff α τ₂ U).mp hclosed₂

/-- **Aguilar's Fell metrization theorem (Aguilar 2019, Theorem 3.22):** for every AF inductive
sequence `seq` in a unital $C^*$-algebra `A`, the metric topology induced by `aguilarMetricSpace`
coincides with the Fell topology `ClosedTwoSidedIdeal.instTopologicalSpace`. -/
theorem aguilarMetricSpace_toTopologicalSpace_eq {A : Type u} [CStarAlgebra A]
    (seq : ℕ+ → StarSubalgebra ℂ A) (hseq : IsAFInductiveSeq seq) :
    (aguilarMetricSpace seq hseq).toUniformSpace.toTopologicalSpace =
      ClosedTwoSidedIdeal.instTopologicalSpace := by
  let m := aguilarMetricSpace seq hseq
  let τMet := m.toUniformSpace.toTopologicalSpace
  let τFell := ClosedTwoSidedIdeal.instTopologicalSpace (A := A)
  have hid_cont : @Continuous _ _ τFell τMet id := by
    rw [@continuous_def _ _ τFell τMet]
    intro U hU
    rw [@isOpen_iff_forall_mem_open _ τFell]
    intro I hIU
    obtain ⟨ε, hε, hball⟩ := (isOpen_metricSpace_iff m U).mp hU I hIU
    have htend : Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    obtain ⟨N, hN⟩ := (htend.eventually (Iio_mem_nhds hε)).exists
    let n : ℕ+ := ⟨N + 1, Nat.succ_pos N⟩
    have hpow_lt : (2 : ℝ) ^ (-((n : ℕ) : ℤ)) < ε := by
      have h1 : (2 : ℝ) ^ (-((n : ℕ) : ℤ)) = (1 / 2 : ℝ) ^ (N + 1) := by
        rw [zpow_neg, zpow_natCast, one_div, inv_pow]; rfl
      have h2 : (1 / 2 : ℝ) ^ (N + 1) ≤ (1 / 2 : ℝ) ^ N :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ N)
      linarith
    refine ⟨{J : ClosedTwoSidedIdeal A |
      (J : Set A) ∩ (seq n : Set A) = (I : Set A) ∩ (seq n : Set A)}, fun J hJ ↦ hball J ?_,
      isOpen_fell_inter_eq hseq I n, rfl⟩
    have hlt : aguilarIdealDist seq J I < (2 : ℝ) ^ (-((n : ℕ) : ℤ)) :=
      (aguilarIdealDist_lt_pow_iff hseq J I n).mpr hJ
    exact hlt.trans hpow_lt
  exact eq_topologicalSpace_of_compact_t2 τFell τMet
    ClosedTwoSidedIdeal.instCompactSpace (t2Space_of_metricSpace m) hid_cont

/-- Openness in the Fell topology on `ClosedTwoSidedIdeal A` characterized by open
`aguilarIdealDist`-balls for any AF inductive sequence `seq`. -/
theorem isOpen_fell_iff_aguilarIdealDist {A : Type u} [CStarAlgebra A]
    {seq : ℕ+ → StarSubalgebra ℂ A} (hseq : IsAFInductiveSeq seq)
    (U : Set (ClosedTwoSidedIdeal A)) :
    IsOpen U ↔ ∀ I ∈ U, ∃ ε > 0, ∀ J, aguilarIdealDist seq I J < ε → J ∈ U := by
  let m := aguilarMetricSpace seq hseq
  rw [← aguilarMetricSpace_toTopologicalSpace_eq seq hseq]
  refine (isOpen_metricSpace_iff m U).trans ?_
  refine forall₂_congr fun I _ ↦ exists_congr fun ε ↦ and_congr_right fun _ ↦
    forall_congr' fun J ↦ ?_
  rw [show m.dist J I = aguilarIdealDist seq J I from rfl, aguilarIdealDist_comm]

/-- Convergence in the Fell topology on `ClosedTwoSidedIdeal A` characterized by convergence to `0`
in `aguilarIdealDist` for any AF inductive sequence `seq`. -/
theorem tendsto_fell_iff_tendsto_aguilarIdealDist {A : Type u} [CStarAlgebra A]
    {seq : ℕ+ → StarSubalgebra ℂ A} (hseq : IsAFInductiveSeq seq)
    {ι : Type*} {l : Filter ι} {u : ι → ClosedTwoSidedIdeal A}
    {I : ClosedTwoSidedIdeal A} :
    Tendsto u l (𝓝 I) ↔ Tendsto (fun i ↦ aguilarIdealDist seq (u i) I) l (𝓝 0) := by
  let m := aguilarMetricSpace seq hseq
  rw [← aguilarMetricSpace_toTopologicalSpace_eq seq hseq]
  exact tendsto_metricSpace_iff m

/-- `ClosedTwoSidedIdeal A` equipped with `aguilarMetricSpace seq hseq` is compact. -/
theorem compactSpace_aguilarMetricSpace {A : Type u} [CStarAlgebra A]
    (seq : ℕ+ → StarSubalgebra ℂ A) (hseq : IsAFInductiveSeq seq) :
    @CompactSpace (ClosedTwoSidedIdeal A)
      (aguilarMetricSpace seq hseq).toUniformSpace.toTopologicalSpace := by
  rw [aguilarMetricSpace_toTopologicalSpace_eq seq hseq]
  infer_instance

/-- For every AF $C^*$-algebra `A`, `ClosedTwoSidedIdeal A` with the Fell topology is Hausdorff
(`T2Space`). -/
theorem t2Space_fell_of_isAFAlgebra {A : Type u} [CStarAlgebra A] (hA : IsAFAlgebra A) :
    T2Space (ClosedTwoSidedIdeal A) := by
  obtain ⟨seq, hseq⟩ := hA
  rw [← aguilarMetricSpace_toTopologicalSpace_eq seq hseq]
  exact t2Space_of_metricSpace (aguilarMetricSpace seq hseq)

end FellMetrization

end CStarAlgebra

/-! ### Section 3: Commutative Hausdorff–Fell Correspondence on `C(X, ℂ)` -/

namespace ContinuousMap

open _root_.PaperLib.CStarAlgebra TopologicalSpace
open _root_.CStarAlgebra

section CommutativeHausdorff

universe u
variable (X : Type u) [MetricSpace X] [CompactSpace X]

/-- Over a compact metric space `X`, `ClosedTwoSidedIdeal C(X, ℂ)` with the Fell topology is
homeomorphic to `TopologicalSpace.Closeds X` with the Hausdorff metric topology. -/
noncomputable def closedTwoSidedIdealHomeomorphCloseds :
    ClosedTwoSidedIdeal C(X, ℂ) ≃ₜ TopologicalSpace.Closeds X :=
  (closedTwoSidedIdealHomeomorphChabauty X).trans ChabautyCloseds.toClosedsHomeomorph

/-- Definitional unfolding of `PaperLib.ContinuousMap.closedTwoSidedIdealHomeomorphCloseds`. -/
theorem closedTwoSidedIdealHomeomorphCloseds_def :
    (closedTwoSidedIdealHomeomorphCloseds X :
      ClosedTwoSidedIdeal C(X, ℂ) → TopologicalSpace.Closeds X) =
      fun I ↦ (closedTwoSidedIdealHomeomorphChabauty X I).toCloseds := by
  rfl

variable {X} in
/-- Membership characterization for `PaperLib.ContinuousMap.closedTwoSidedIdealHomeomorphCloseds`.
-/
@[simp, grind =]
theorem mem_closedTwoSidedIdealHomeomorphCloseds {I : ClosedTwoSidedIdeal C(X, ℂ)} {x : X} :
    x ∈ closedTwoSidedIdealHomeomorphCloseds X I ↔ ∀ f ∈ I, f x = 0 := by
  change x ∈ (closedTwoSidedIdealHomeomorphChabauty X I).toCloseds ↔ ∀ f ∈ I, f x = 0
  exact mem_closedTwoSidedIdealHomeomorphChabauty

/-- Evaluating `closedTwoSidedIdealHomeomorphCloseds X` on `closedIdealOfClosed A` returns `A`. -/
@[simp, grind =]
theorem closedTwoSidedIdealHomeomorphCloseds_closedIdealOfClosed
    (A : TopologicalSpace.Closeds X) :
    closedTwoSidedIdealHomeomorphCloseds X (closedIdealOfClosed A) = A := by
  change ChabautyCloseds.toClosedsHomeomorph
    (closedTwoSidedIdealHomeomorphChabauty X (closedIdealOfClosed A)) = A
  rw [closedTwoSidedIdealHomeomorphChabauty_closedIdealOfClosed,
    ChabautyCloseds.toClosedsHomeomorph_apply, ChabautyCloseds.toCloseds_mk]

/-- Inverse evaluation of `PaperLib.ContinuousMap.closedTwoSidedIdealHomeomorphCloseds`. -/
@[simp, grind =]
theorem closedTwoSidedIdealHomeomorphCloseds_symm_apply (A : TopologicalSpace.Closeds X) :
    (closedTwoSidedIdealHomeomorphCloseds X).symm A = closedIdealOfClosed A := by
  change (closedTwoSidedIdealHomeomorphChabauty X).symm
    (ChabautyCloseds.toClosedsHomeomorph.symm A) = closedIdealOfClosed A
  rw [ChabautyCloseds.toClosedsHomeomorph_symm_apply,
    closedTwoSidedIdealHomeomorphChabauty_symm_mk]

/-- `closedTwoSidedIdealHomeomorphCloseds X` sends `⊥` to `⊤`. -/
@[simp]
theorem closedTwoSidedIdealHomeomorphCloseds_bot :
    closedTwoSidedIdealHomeomorphCloseds X (⊥ : ClosedTwoSidedIdeal C(X, ℂ)) = ⊤ := by
  change ChabautyCloseds.toClosedsHomeomorph (closedTwoSidedIdealHomeomorphChabauty X ⊥) = ⊤
  rw [closedTwoSidedIdealHomeomorphChabauty_bot, ChabautyCloseds.toClosedsHomeomorph_apply]
  rfl

/-- `closedTwoSidedIdealHomeomorphCloseds X` sends `⊤` to `⊥`. -/
@[simp]
theorem closedTwoSidedIdealHomeomorphCloseds_top :
    closedTwoSidedIdealHomeomorphCloseds X (⊤ : ClosedTwoSidedIdeal C(X, ℂ)) = ⊥ := by
  change ChabautyCloseds.toClosedsHomeomorph (closedTwoSidedIdealHomeomorphChabauty X ⊤) = ⊥
  rw [closedTwoSidedIdealHomeomorphChabauty_top, ChabautyCloseds.toClosedsHomeomorph_apply]
  rfl

/-- Over a compact metric space `X`, the subspace `{I : ClosedTwoSidedIdeal C(X, ℂ) // I ≠ ⊤}`
of proper closed two-sided ideals is homeomorphic to `TopologicalSpace.NonemptyCompacts X`
equipped with the finite Hausdorff metric `Metric.hausdorffDist`. -/
noncomputable def properClosedTwoSidedIdealHomeomorphNonemptyCompacts :
    {I : ClosedTwoSidedIdeal C(X, ℂ) // I ≠ ⊤} ≃ₜ TopologicalSpace.NonemptyCompacts X :=
  let hiff (I : ClosedTwoSidedIdeal C(X, ℂ)) :
      ((closedTwoSidedIdealHomeomorphChabauty X I : ChabautyCloseds X) : Set X).Nonempty ↔
        I ≠ ⊤ := by
    rw [ChabautyCloseds.coe_nonempty, ne_eq, ne_eq]
    refine not_congr ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · exact (closedTwoSidedIdealHomeomorphChabauty X).injective
        (h.trans (closedTwoSidedIdealHomeomorphChabauty_top X).symm)
    · rw [h, closedTwoSidedIdealHomeomorphChabauty_top]
  let hto : ∀ I : {I : ClosedTwoSidedIdeal C(X, ℂ) // I ≠ ⊤},
      ((closedTwoSidedIdealHomeomorphChabauty X I.1 : ChabautyCloseds X) : Set X).Nonempty :=
    fun I ↦ (hiff I.1).mpr I.2
  let hinv : ∀ F : {F : ChabautyCloseds X // (F : Set X).Nonempty},
      (closedTwoSidedIdealHomeomorphChabauty X).symm F.1 ≠ ⊤ := fun F h ↦ by
    have hbot : F.1 = ⊥ := by
      calc F.1 = closedTwoSidedIdealHomeomorphChabauty X
              ((closedTwoSidedIdealHomeomorphChabauty X).symm F.1) :=
            ((closedTwoSidedIdealHomeomorphChabauty X).apply_symm_apply F.1).symm
        _ = closedTwoSidedIdealHomeomorphChabauty X ⊤ := by rw [h]
        _ = ⊥ := closedTwoSidedIdealHomeomorphChabauty_top X
    exact (ChabautyCloseds.coe_nonempty.mp F.2) hbot
  let g : {I : ClosedTwoSidedIdeal C(X, ℂ) // I ≠ ⊤} ≃ₜ
      {F : ChabautyCloseds X // (F : Set X).Nonempty} :=
    { toFun := fun I ↦ ⟨closedTwoSidedIdealHomeomorphChabauty X I.1, hto I⟩
      invFun := fun F ↦ ⟨(closedTwoSidedIdealHomeomorphChabauty X).symm F.1, hinv F⟩
      left_inv := fun I ↦
        Subtype.ext ((closedTwoSidedIdealHomeomorphChabauty X).symm_apply_apply I.1)
      right_inv := fun F ↦
        Subtype.ext ((closedTwoSidedIdealHomeomorphChabauty X).apply_symm_apply F.1)
      continuous_toFun :=
        ((closedTwoSidedIdealHomeomorphChabauty X).continuous.comp
          continuous_subtype_val).subtype_mk hto
      continuous_invFun :=
        ((closedTwoSidedIdealHomeomorphChabauty X).symm.continuous.comp
          continuous_subtype_val).subtype_mk hinv }
  g.trans ChabautyCloseds.nonemptyHomeomorph

/-- Definitional carrier characterization of
`PaperLib.ContinuousMap.properClosedTwoSidedIdealHomeomorphNonemptyCompacts`. -/
theorem properClosedTwoSidedIdealHomeomorphNonemptyCompacts_def
    (I : {I : ClosedTwoSidedIdeal C(X, ℂ) // I ≠ ⊤}) :
    (properClosedTwoSidedIdealHomeomorphNonemptyCompacts X I : Set X) =
      (closedTwoSidedIdealHomeomorphCloseds X I.1 : Set X) := by
  rfl

/-- Carrier set of `properClosedTwoSidedIdealHomeomorphNonemptyCompacts X I`. -/
@[simp, grind =]
theorem coe_properClosedTwoSidedIdealHomeomorphNonemptyCompacts
    (I : {I : ClosedTwoSidedIdeal C(X, ℂ) // I ≠ ⊤}) :
    (properClosedTwoSidedIdealHomeomorphNonemptyCompacts X I : Set X) =
      (closedTwoSidedIdealHomeomorphCloseds X I.1 : Set X) := by
  rfl

/-- Underlying ideal of `(properClosedTwoSidedIdealHomeomorphNonemptyCompacts X).symm K`. -/
@[simp, grind =]
theorem val_properClosedTwoSidedIdealHomeomorphNonemptyCompacts_symm
    (K : TopologicalSpace.NonemptyCompacts X) :
    ((properClosedTwoSidedIdealHomeomorphNonemptyCompacts X).symm K :
      ClosedTwoSidedIdeal C(X, ℂ)) = closedIdealOfClosed K.toCloseds := by
  change (closedTwoSidedIdealHomeomorphChabauty X).symm
    (ChabautyCloseds.toCompactsHomeomorph.symm K.toCompacts) = closedIdealOfClosed K.toCloseds
  rw [ChabautyCloseds.toCompactsHomeomorph_symm_apply,
    closedTwoSidedIdealHomeomorphChabauty_symm_mk]
  rfl

variable {X}

/-- Extended Hausdorff distance `Metric.hausdorffEDist` between the zero sets of two closed
two-sided ideals of $C(X, \mathbb{C})$ over a compact metric space `X`. -/
noncomputable def hausdorffIdealEDist (I J : ClosedTwoSidedIdeal C(X, ℂ)) : ℝ≥0∞ :=
  Metric.hausdorffEDist (closedTwoSidedIdealHomeomorphCloseds X I : Set X)
    (closedTwoSidedIdealHomeomorphCloseds X J : Set X)

/-- Definitional unfolding of `PaperLib.ContinuousMap.hausdorffIdealEDist`. -/
theorem hausdorffIdealEDist_def (I J : ClosedTwoSidedIdeal C(X, ℂ)) :
    hausdorffIdealEDist I J =
      Metric.hausdorffEDist (closedTwoSidedIdealHomeomorphCloseds X I : Set X)
        (closedTwoSidedIdealHomeomorphCloseds X J : Set X) := by
  rfl

/-- `hausdorffIdealEDist` vanishes on identical ideals. -/
@[simp, grind =]
theorem hausdorffIdealEDist_self (I : ClosedTwoSidedIdeal C(X, ℂ)) :
    hausdorffIdealEDist I I = 0 :=
  Metric.hausdorffEDist_self

/-- `hausdorffIdealEDist` is symmetric. -/
theorem hausdorffIdealEDist_comm (I J : ClosedTwoSidedIdeal C(X, ℂ)) :
    hausdorffIdealEDist I J = hausdorffIdealEDist J I :=
  Metric.hausdorffEDist_comm

/-- Triangle inequality for `hausdorffIdealEDist`. -/
theorem hausdorffIdealEDist_triangle (I J K : ClosedTwoSidedIdeal C(X, ℂ)) :
    hausdorffIdealEDist I K ≤ hausdorffIdealEDist I J + hausdorffIdealEDist J K :=
  Metric.hausdorffEDist_triangle

/-- `hausdorffIdealEDist I J = 0` iff `I = J`. -/
theorem hausdorffIdealEDist_eq_zero_iff {I J : ClosedTwoSidedIdeal C(X, ℂ)} :
    hausdorffIdealEDist I J = 0 ↔ I = J := by
  rw [hausdorffIdealEDist_def, ← Closeds.edist_eq, edist_eq_zero,
    (closedTwoSidedIdealHomeomorphCloseds X).injective.eq_iff]

/-- Real-valued Hausdorff distance `Metric.hausdorffDist` between the zero sets of two closed
two-sided ideals of $C(X, \mathbb{C})$ over a compact metric space `X`. Note that Mathlib totalizes
`Metric.hausdorffDist` to `0` when either zero set is empty (i.e., when `I = ⊤` or `J = ⊤`). -/
noncomputable def hausdorffIdealDist (I J : ClosedTwoSidedIdeal C(X, ℂ)) : ℝ :=
  Metric.hausdorffDist (closedTwoSidedIdealHomeomorphCloseds X I : Set X)
    (closedTwoSidedIdealHomeomorphCloseds X J : Set X)

/-- Definitional unfolding of `PaperLib.ContinuousMap.hausdorffIdealDist`. -/
theorem hausdorffIdealDist_def (I J : ClosedTwoSidedIdeal C(X, ℂ)) :
    hausdorffIdealDist I J =
      Metric.hausdorffDist (closedTwoSidedIdealHomeomorphCloseds X I : Set X)
        (closedTwoSidedIdealHomeomorphCloseds X J : Set X) := by
  rfl

/-- `hausdorffIdealDist` vanishes on identical ideals. -/
@[simp, grind =]
theorem hausdorffIdealDist_self (I : ClosedTwoSidedIdeal C(X, ℂ)) :
    hausdorffIdealDist I I = 0 :=
  Metric.hausdorffDist_self_zero

/-- `hausdorffIdealDist` is nonnegative. -/
theorem hausdorffIdealDist_nonneg (I J : ClosedTwoSidedIdeal C(X, ℂ)) :
    0 ≤ hausdorffIdealDist I J :=
  Metric.hausdorffDist_nonneg

/-- `hausdorffIdealDist` is symmetric. -/
theorem hausdorffIdealDist_comm (I J : ClosedTwoSidedIdeal C(X, ℂ)) :
    hausdorffIdealDist I J = hausdorffIdealDist J I :=
  Metric.hausdorffDist_comm

/-- For proper ideals `I ≠ ⊤` and `J ≠ ⊤`, `hausdorffIdealDist I J` coincides with the metric
distance `dist` on `TopologicalSpace.NonemptyCompacts X` under
`properClosedTwoSidedIdealHomeomorphNonemptyCompacts X`. -/
theorem hausdorffIdealDist_eq_dist_of_ne_top {I J : ClosedTwoSidedIdeal C(X, ℂ)}
    (hI : I ≠ ⊤) (hJ : J ≠ ⊤) :
    hausdorffIdealDist I J =
      dist (properClosedTwoSidedIdealHomeomorphNonemptyCompacts X ⟨I, hI⟩)
        (properClosedTwoSidedIdealHomeomorphNonemptyCompacts X ⟨J, hJ⟩) := by
  rfl

/-- For proper ideals `I ≠ ⊤` and `J ≠ ⊤`, `hausdorffIdealDist I J = 0` iff `I = J`. -/
theorem hausdorffIdealDist_eq_zero_iff_of_ne_top {I J : ClosedTwoSidedIdeal C(X, ℂ)}
    (hI : I ≠ ⊤) (hJ : J ≠ ⊤) :
    hausdorffIdealDist I J = 0 ↔ I = J := by
  rw [hausdorffIdealDist_eq_dist_of_ne_top hI hJ, dist_eq_zero,
    (properClosedTwoSidedIdealHomeomorphNonemptyCompacts X).injective.eq_iff, Subtype.mk.injEq]

/-- Triangle inequality for `hausdorffIdealDist` on proper closed two-sided ideals. -/
theorem hausdorffIdealDist_triangle_of_ne_top {I J K : ClosedTwoSidedIdeal C(X, ℂ)}
    (hI : I ≠ ⊤) (hJ : J ≠ ⊤) (hK : K ≠ ⊤) :
    hausdorffIdealDist I K ≤ hausdorffIdealDist I J + hausdorffIdealDist J K := by
  rw [hausdorffIdealDist_eq_dist_of_ne_top hI hK, hausdorffIdealDist_eq_dist_of_ne_top hI hJ,
    hausdorffIdealDist_eq_dist_of_ne_top hJ hK]
  exact dist_triangle _ _ _

/-- Over a compact metric space `X`, convergence in the Fell topology on
`ClosedTwoSidedIdeal C(X, ℂ)` coincides with convergence to `0` in `hausdorffIdealEDist`. -/
theorem tendsto_fell_iff_hausdorffIdealEDist {ι : Type*} {l : Filter ι}
    {u : ι → ClosedTwoSidedIdeal C(X, ℂ)} {I : ClosedTwoSidedIdeal C(X, ℂ)} :
    Tendsto u l (𝓝 I) ↔ Tendsto (fun i ↦ hausdorffIdealEDist (u i) I) l (𝓝 0) := by
  rw [(closedTwoSidedIdealHomeomorphChabauty X).isInducing.tendsto_nhds_iff,
    ChabautyCloseds.tendsto_iff_hausdorffEDist]
  rfl

/-- Over a compact metric space `X`, for an eventually proper family
`u : ι → ClosedTwoSidedIdeal C(X, ℂ)` and proper limit ideal `I ≠ ⊤`, convergence in the Fell
topology coincides with convergence to `0` in `hausdorffIdealDist`. -/
theorem tendsto_fell_iff_hausdorffIdealDist_of_ne_top {ι : Type*} {l : Filter ι}
    {u : ι → ClosedTwoSidedIdeal C(X, ℂ)} {I : ClosedTwoSidedIdeal C(X, ℂ)}
    (hu : ∀ᶠ i in l, u i ≠ ⊤) (hI : I ≠ ⊤) :
    Tendsto u l (𝓝 I) ↔ Tendsto (fun i ↦ hausdorffIdealDist (u i) I) l (𝓝 0) := by
  have hiff (J : ClosedTwoSidedIdeal C(X, ℂ)) :
      ((closedTwoSidedIdealHomeomorphChabauty X J : ChabautyCloseds X) : Set X).Nonempty ↔
        J ≠ ⊤ := by
    rw [ChabautyCloseds.coe_nonempty, ne_eq, ne_eq]
    refine not_congr ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · exact (closedTwoSidedIdealHomeomorphChabauty X).injective
        (h.trans (closedTwoSidedIdealHomeomorphChabauty_top X).symm)
    · rw [h, closedTwoSidedIdealHomeomorphChabauty_top]
  rw [(closedTwoSidedIdealHomeomorphChabauty X).isInducing.tendsto_nhds_iff]
  have hu' : ∀ᶠ i in l,
      ((closedTwoSidedIdealHomeomorphChabauty X (u i) : ChabautyCloseds X) : Set X).Nonempty :=
    hu.mono fun i hi ↦ (hiff (u i)).mpr hi
  have hI' :
      ((closedTwoSidedIdealHomeomorphChabauty X I : ChabautyCloseds X) : Set X).Nonempty :=
    (hiff I).mpr hI
  exact ChabautyCloseds.tendsto_iff_hausdorffDist_of_nonempty hu' hI'

end CommutativeHausdorff

end ContinuousMap

/-! ### Section 4: Concrete Quantitative Witnesses -/

section ConcreteWitnesses

namespace ContinuousMap

open _root_.PaperLib.CStarAlgebra TopologicalSpace

/-- On `C(unitInterval, ℂ)`, `hausdorffIdealEDist ⊤ ⊥ = ⊤`, witnessing why `Closeds unitInterval`
requires an extended `ℝ≥0∞`-valued Hausdorff distance rather than a finite metric. -/
theorem hausdorffIdealEDist_top_bot_unitInterval :
    hausdorffIdealEDist (⊤ : ClosedTwoSidedIdeal C(unitInterval, ℂ)) ⊥ = ⊤ := by
  rw [hausdorffIdealEDist_def, closedTwoSidedIdealHomeomorphCloseds_top,
    closedTwoSidedIdealHomeomorphCloseds_bot]
  exact TopologicalSpace.Closeds.hausdorffEDist_bot_top_unitInterval

/-- On `C(unitInterval, ℂ)`, the Hausdorff distance between the point-evaluation kernel ideals
at `0` and `1` equals `1`. -/
theorem hausdorffIdealDist_singletons_unitInterval :
    hausdorffIdealDist
      (closedIdealOfClosed ({0} : TopologicalSpace.Closeds unitInterval))
      (closedIdealOfClosed ({1} : TopologicalSpace.Closeds unitInterval)) = 1 := by
  rw [hausdorffIdealDist_def, closedTwoSidedIdealHomeomorphCloseds_closedIdealOfClosed,
    closedTwoSidedIdealHomeomorphCloseds_closedIdealOfClosed]
  exact TopologicalSpace.NonemptyCompacts.hausdorffDist_singleton_zero_one_unitInterval.1

end ContinuousMap

namespace CStarAlgebra

open _root_.CStarAlgebra

/-- On the noncommutative infinite-dimensional AF algebra
`C(OnePoint ℕ, CStarMatrix (Fin 2) (Fin 2) ℂ)` with AF inductive sequence `onePointMatrixAFSeq`,
the Aguilar distance between the point-evaluation kernel ideals at `OnePoint.some 0` and
`OnePoint.some 1` equals `1 / 4`. -/
theorem aguilarIdealDist_onePointMatrixAFSeq_eval_zero_one :
    let ev₀ : C(OnePoint ℕ, CStarMatrix (Fin 2) (Fin 2) ℂ) →⋆ₙₐ[ℂ]
        CStarMatrix (Fin 2) (Fin 2) ℂ :=
      { toFun := fun f ↦ f (OnePoint.some 0)
        map_smul' := fun _ _ ↦ rfl
        map_zero' := rfl
        map_add' := fun _ _ ↦ rfl
        map_mul' := fun _ _ ↦ rfl
        map_star' := fun _ ↦ rfl }
    let ev₁ : C(OnePoint ℕ, CStarMatrix (Fin 2) (Fin 2) ℂ) →⋆ₙₐ[ℂ]
        CStarMatrix (Fin 2) (Fin 2) ℂ :=
      { toFun := fun f ↦ f (OnePoint.some 1)
        map_smul' := fun _ _ ↦ rfl
        map_zero' := rfl
        map_add' := fun _ _ ↦ rfl
        map_mul' := fun _ _ ↦ rfl
        map_star' := fun _ ↦ rfl }
    let I₀ : ClosedTwoSidedIdeal C(OnePoint ℕ, CStarMatrix (Fin 2) (Fin 2) ℂ) :=
      ⟨TwoSidedIdeal.ker ev₀, TwoSidedIdeal.isClosed_ker (f := ev₀) (continuous_eval_const _)⟩
    let I₁ : ClosedTwoSidedIdeal C(OnePoint ℕ, CStarMatrix (Fin 2) (Fin 2) ℂ) :=
      ⟨TwoSidedIdeal.ker ev₁, TwoSidedIdeal.isClosed_ker (f := ev₁) (continuous_eval_const _)⟩
    aguilarIdealDist (A := C(OnePoint ℕ, CStarMatrix (Fin 2) (Fin 2) ℂ))
      onePointMatrixAFSeq I₀ I₁ = 1 / 4 := by
  intro ev₀ ev₁ I₀ I₁
  have hmem₀ (f : C(OnePoint ℕ, CStarMatrix (Fin 2) (Fin 2) ℂ)) :
      f ∈ I₀ ↔ f (OnePoint.some 0) = 0 := by
    change f ∈ TwoSidedIdeal.ker ev₀ ↔ _
    rw [TwoSidedIdeal.mem_ker]
    rfl
  have hmem₁ (f : C(OnePoint ℕ, CStarMatrix (Fin 2) (Fin 2) ℂ)) :
      f ∈ I₁ ↔ f (OnePoint.some 1) = 0 := by
    change f ∈ TwoSidedIdeal.ker ev₁ ↔ _
    rw [TwoSidedIdeal.mem_ker]
    rfl
  have heq₁ :
      (I₀ : Set C(OnePoint ℕ, CStarMatrix (Fin 2) (Fin 2) ℂ)) ∩
        (onePointMatrixAFSeq 1 : Set C(OnePoint ℕ, CStarMatrix (Fin 2) (Fin 2) ℂ)) =
      (I₁ : Set C(OnePoint ℕ, CStarMatrix (Fin 2) (Fin 2) ℂ)) ∩
        (onePointMatrixAFSeq 1 : Set C(OnePoint ℕ, CStarMatrix (Fin 2) (Fin 2) ℂ)) := by
    ext f
    simp only [Set.mem_inter_iff, SetLike.mem_coe, hmem₀, hmem₁, mem_onePointMatrixAFSeq]
    constructor <;> rintro ⟨hf, hseq1⟩ <;> refine ⟨?_, hseq1⟩
    · have h0 : f (OnePoint.some 0) = f ∞ :=
        hseq1 (OnePoint.some 0) (Or.inr ⟨0, by simp, rfl⟩)
      have h1 : f (OnePoint.some 1) = f ∞ :=
        hseq1 (OnePoint.some 1) (Or.inr ⟨1, by simp, rfl⟩)
      rw [h1, ← h0, hf]
    · have h0 : f (OnePoint.some 0) = f ∞ :=
        hseq1 (OnePoint.some 0) (Or.inr ⟨0, by simp, rfl⟩)
      have h1 : f (OnePoint.some 1) = f ∞ :=
        hseq1 (OnePoint.some 1) (Or.inr ⟨1, by simp, rfl⟩)
      rw [h0, ← h1, hf]
  have hne₂ :
      (I₀ : Set C(OnePoint ℕ, CStarMatrix (Fin 2) (Fin 2) ℂ)) ∩
        (onePointMatrixAFSeq 2 : Set C(OnePoint ℕ, CStarMatrix (Fin 2) (Fin 2) ℂ)) ≠
      (I₁ : Set C(OnePoint ℕ, CStarMatrix (Fin 2) (Fin 2) ℂ)) ∩
        (onePointMatrixAFSeq 2 : Set C(OnePoint ℕ, CStarMatrix (Fin 2) (Fin 2) ℂ)) := by
    let δ : C(OnePoint ℕ, CStarMatrix (Fin 2) (Fin 2) ℂ) :=
      ⟨fun x ↦ match x with
          | ∞ => 0
          | OnePoint.some k => if k = 0 then 1 else 0, by
        rw [OnePoint.continuous_iff_from_nat]
        refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨1, fun k hk ↦ ?_⟩)
        symm
        change (if k = 0 then (1 : CStarMatrix (Fin 2) (Fin 2) ℂ) else 0) = 0
        simp [show k ≠ 0 by omega]⟩
    have hδ_seq : δ ∈ onePointMatrixAFSeq 2 := by
      rw [mem_onePointMatrixAFSeq]
      rintro x (rfl | ⟨k, hk, rfl⟩)
      · rfl
      · change (if k = 0 then (1 : CStarMatrix (Fin 2) (Fin 2) ℂ) else 0) = 0
        have hk0 : k ≠ 0 := by change 2 - 1 ≤ k at hk; omega
        simp [hk0]
    have hδ₁ : δ ∈ I₁ := (hmem₁ δ).mpr (by simp [δ])
    have hδ₀ : δ ∉ I₀ := fun h ↦ by
      have h0 : δ (OnePoint.some 0) = 0 := (hmem₀ δ).mp h
      change (1 : CStarMatrix (Fin 2) (Fin 2) ℂ) = 0 at h0
      have h00 := congrArg (fun M : CStarMatrix (Fin 2) (Fin 2) ℂ ↦ M 0 0) h0
      simp at h00
    intro heq
    have hmem : δ ∈ (I₁ : Set _) ∩ (onePointMatrixAFSeq 2 : Set _) := ⟨hδ₁, hδ_seq⟩
    rw [← heq] at hmem
    exact hδ₀ hmem.1
  have hle :
      aguilarIdealDist (A := C(OnePoint ℕ, CStarMatrix (Fin 2) (Fin 2) ℂ))
        onePointMatrixAFSeq I₀ I₁ ≤ (2 : ℝ) ^ (-((2 : ℕ+) : ℕ) : ℤ) := by
    rw [aguilarIdealDist_le_pow_iff (A := C(OnePoint ℕ, CStarMatrix (Fin 2) (Fin 2) ℂ))]
    intro k hk
    have hk_lt : (k : ℕ) < 2 := by exact_mod_cast hk
    have hk1 : k = 1 := by
      apply PNat.eq
      rw [PNat.one_coe]
      have := k.pos
      omega
    subst hk1
    exact heq₁
  have hge :
      (2 : ℝ) ^ (-((2 : ℕ+) : ℕ) : ℤ) ≤
        aguilarIdealDist (A := C(OnePoint ℕ, CStarMatrix (Fin 2) (Fin 2) ℂ))
          onePointMatrixAFSeq I₀ I₁ := by
    by_contra! hlt
    exact hne₂ ((aguilarIdealDist_lt_pow_iff
      (A := C(OnePoint ℕ, CStarMatrix (Fin 2) (Fin 2) ℂ))
      isAFInductiveSeq_onePointMatrixAFSeq I₀ I₁ 2).mp hlt)
  have hpow : ((2 : ℝ) ^ (-((2 : ℕ+) : ℕ) : ℤ)) = 1 / 4 := by norm_num
  linarith [le_antisymm hle hge]

end CStarAlgebra

end ConcreteWitnesses

end PaperLib
