module

public import PaperLib.Analysis.TwoEndsFurstenberg.TubeGeometry
public import PaperLib.Analysis.TwoEndsFurstenberg.TwoEnds

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Data.Set.Card.Arithmetic

/-!
# Discretized Two-Ends and Córdoba $L^2$ Furstenberg Incidence Bounds

This module develops discretized incidence bounds for families of $(\rho, \eta)$-two-ends and
Katz–Tao tube shadings in real inner product spaces. Given a finite point set $P \subseteq E$, a
finite index set $I$, unit directions $v_i$, basepoints $p_i$, and shadings
$S_i \subseteq P \cap T_\delta(p_i, v_i)$ of cardinality at least $M$, the bush
`Metric.tubeBush I S x` records the active indices whose shading contains $x$.

Combining exterior two-ends non-concentration outside $\overline{B}(x, \rho)$ with the sharp
unit-chord and transverse tube-intersection inequalities from `TubeGeometry`, we obtain
single-point bush multiplicity bounds, global double-counting Furstenberg bounds, their Euclidean
codimension-one and Katz–Tao directional specializations, Córdoba–Wolff $L^2$ tube-multiplicity
inequalities for Katz–Tao shadings, and explicit planar witnesses demonstrating both non-vacuity
and necessity of the two-ends hypothesis.

## Main declarations

- `Metric.tubeBush`: the bush $\{i \in I : x \in S_i\}$ of active indices whose shading contains
  $x$.
- `Metric.sum_ncard_eq_sum_ncard_tubeBush`, `Metric.sum_sq_ncard_tubeBush_eq_sum_ncard_inter`,
  `Metric.sq_sum_ncard_le_ncard_mul_sum_inter`, `Metric.sq_card_mul_le_ncard_mul_sum_inter`:
  first- and second-moment bush incidence identities and Cauchy–Schwarz $L^2$ multiplicity bounds.
- `Metric.bush_ncard_mul_le_of_cone_cap`, `Metric.bush_ncard_mul_le_ncard`,
  `Metric.pairwiseDisjoint_diff_closedBall_of_lt_dirSine`,
  `Metric.bush_ncard_mul_le_of_lt_dirSine`, `Metric.bush_ncard_mul_le_ncard_of_lt_dirSine`:
  single-point bush multiplicity bounds and exterior arm disjointness under two-ends shading.
- `Metric.twoEnds_furstenberg_master_bound`,
  `Metric.bush_cone_cap_ncard_le_of_pairwise_le_dist`, `Metric.bush_cone_cap_ncard_le`,
  `Metric.twoEnds_furstenberg_euclidean_bound_of_pairwise_le_dist`,
  `Metric.twoEnds_furstenberg_euclidean_bound`,
  `Metric.twoEnds_furstenberg_planar_bound_of_pairwise_le_dist`,
  `Metric.twoEnds_furstenberg_planar_bound`,
  `Metric.twoEnds_furstenberg_katzTao_directions`: discretized two-ends Furstenberg incidence
  bounds in general Hilbert spaces, finite-dimensional Euclidean spaces, the plane, and Katz–Tao
  direction families.
- `Metric.isBounded_inter_closedTube`, `Metric.diam_inter_closedTube_le`,
  `Metric.diam_le_of_subset_inter_closedTube`,
  `Metric.ncard_le_of_isKatzTaoSet_subset_inter_closedTube_of_nonempty`,
  `Metric.ncard_le_of_isKatzTaoSet_subset_inter_closedTube`,
  `Metric.ncard_inter_le_of_isKatzTaoSet_closedTube`: diameter and Katz–Tao cardinality bounds for
  transverse intersections of closed $\delta$-tubes.
- `Metric.exists_planar_twoEnds_furstenberg_configuration`,
  `Metric.counterexample_without_twoEnds_of_lt`, `Metric.exists_counterexample_without_twoEnds`:
  nontrivial planar two-ends configuration and counterexample family failing without the two-ends
  hypothesis.

## Source correspondence

- `\label{sec:discretized_two_ends_furstenberg}`: `Metric.tubeBush`,
  `Metric.bush_ncard_mul_le_of_cone_cap`, `Metric.twoEnds_furstenberg_master_bound`,
  `Metric.twoEnds_furstenberg_euclidean_bound_of_pairwise_le_dist`,
  `Metric.twoEnds_furstenberg_euclidean_bound`, `Metric.twoEnds_furstenberg_katzTao_directions`,
  `Metric.ncard_inter_le_of_isKatzTaoSet_closedTube`, `Metric.sq_card_mul_le_ncard_mul_sum_inter`,
  `Metric.exists_planar_twoEnds_furstenberg_configuration`,
  `Metric.exists_counterexample_without_twoEnds`
- `\label{lem:bush_multiplicity_two_ends}`: `Metric.tubeBush`, `Metric.tubeBush_def`,
  `Metric.mem_tubeBush_iff`, `Metric.tubeBush_empty`, `Metric.tubeBush_subset`,
  `Metric.finite_tubeBush`, `Metric.bush_ncard_mul_le_of_cone_cap`,
  `Metric.bush_ncard_mul_le_ncard`, `Metric.pairwiseDisjoint_diff_closedBall_of_lt_dirSine`,
  `Metric.bush_ncard_mul_le_of_lt_dirSine`, `Metric.bush_ncard_mul_le_ncard_of_lt_dirSine`
- `\label{thm:discretized_two_ends_furstenberg}`: `Metric.sum_ncard_eq_sum_ncard_tubeBush`,
  `Metric.twoEnds_furstenberg_master_bound`,
  `Metric.bush_cone_cap_ncard_le_of_pairwise_le_dist`, `Metric.bush_cone_cap_ncard_le`,
  `Metric.twoEnds_furstenberg_euclidean_bound_of_pairwise_le_dist`,
  `Metric.twoEnds_furstenberg_euclidean_bound`,
  `Metric.twoEnds_furstenberg_planar_bound_of_pairwise_le_dist`,
  `Metric.twoEnds_furstenberg_planar_bound`,
  `Metric.twoEnds_furstenberg_katzTao_directions`
- `\label{thm:cordoba_l2_furstenberg}`: `Metric.isBounded_inter_closedTube`,
  `Metric.diam_inter_closedTube_le`, `Metric.diam_le_of_subset_inter_closedTube`,
  `Metric.ncard_le_of_isKatzTaoSet_subset_inter_closedTube_of_nonempty`,
  `Metric.ncard_le_of_isKatzTaoSet_subset_inter_closedTube`,
  `Metric.ncard_inter_le_of_isKatzTaoSet_closedTube`,
  `Metric.sum_sq_ncard_tubeBush_eq_sum_ncard_inter`, `Metric.sq_sum_ncard_le_ncard_mul_sum_inter`,
  `Metric.sq_card_mul_le_ncard_mul_sum_inter`
- `\label{prop:bush_incidence_sharpness}`:
  `Metric.exists_planar_twoEnds_furstenberg_configuration`,
  `Metric.counterexample_without_twoEnds_of_lt`, `Metric.exists_counterexample_without_twoEnds`
-/

@[expose] public section

open Set
open scoped ENNReal InnerProductSpace NNReal

namespace Metric

/-! ### Bush multiplicity, double counting, and Cauchy–Schwarz $L^2$ incidence identities -/

section BushDefs

variable {ι α : Type*}

/-- For a finite index set `I : Finset ι`, an indexed family of point sets `S : ι → Set α`, and a
point `x : α`, the *bush* `Metric.tubeBush I S x` is the set `{i : ι | i ∈ I ∧ x ∈ S i}` of active
indices whose shading `S i` contains `x`. -/
def tubeBush (I : Finset ι) (S : ι → Set α) (x : α) : Set ι := {i : ι | i ∈ I ∧ x ∈ S i}

/-- Definitional unfolding of `Metric.tubeBush`. -/
lemma tubeBush_def (I : Finset ι) (S : ι → Set α) (x : α) :
    tubeBush I S x = {i : ι | i ∈ I ∧ x ∈ S i} := rfl

/-- Membership in `Metric.tubeBush I S x` as membership in `I` together with `x ∈ S i`. -/
@[simp, grind =]
lemma mem_tubeBush_iff {I : Finset ι} {S : ι → Set α} {x : α} {i : ι} :
    i ∈ tubeBush I S x ↔ i ∈ I ∧ x ∈ S i := Iff.rfl

/-- The bush `Metric.tubeBush` over the empty index set is empty. -/
@[simp]
lemma tubeBush_empty (S : ι → Set α) (x : α) : tubeBush (∅ : Finset ι) S x = ∅ := by ext; simp

/-- Every bush `Metric.tubeBush I S x` is contained in `(I : Set ι)`. -/
lemma tubeBush_subset (I : Finset ι) (S : ι → Set α) (x : α) :
    tubeBush I S x ⊆ (I : Set ι) := fun _ h ↦ h.1

/-- Every bush `Metric.tubeBush I S x` over a `Finset` `I` is finite. -/
lemma finite_tubeBush (I : Finset ι) (S : ι → Set α) (x : α) :
    (tubeBush I S x).Finite := I.finite_toSet.subset (tubeBush_subset I S x)

private lemma ncard_subset_eq_sum_ite {P A : Set α} (hP : P.Finite) (hA : A ⊆ P)
    [DecidablePred (· ∈ A)] :
    A.ncard = ∑ x ∈ hP.toFinset, if x ∈ A then 1 else 0 := by
  have hA_fin : A.Finite := hP.subset hA
  have hfilt : hP.toFinset.filter (· ∈ A) = hA_fin.toFinset := by
    ext x
    simp only [Finset.mem_filter, Finite.mem_toFinset, and_iff_right_iff_imp]
    exact fun hx ↦ hA hx
  rw [Finset.sum_boole, Nat.cast_id, hfilt, ← ncard_eq_toFinset_card A hA_fin]

private lemma ncard_tubeBush_eq_sum_ite (I : Finset ι) (S : ι → Set α) (x : α)
    [DecidablePred fun i ↦ x ∈ S i] :
    (tubeBush I S x).ncard = ∑ i ∈ I, if x ∈ S i then 1 else 0 := by
  have hfin := finite_tubeBush I S x
  have hfilt : I.filter (fun i ↦ x ∈ S i) = hfin.toFinset := by ext i; simp
  rw [Finset.sum_boole, Nat.cast_id, hfilt, ← ncard_eq_toFinset_card _ hfin]

/-- First-moment incidence identity: if `P` is finite and `S i ⊆ P` for every `i ∈ I`, then the
sum of shading cardinalities `(S i).ncard` over `I` equals the sum of bush multiplicities
`(tubeBush I S x).ncard` over `x ∈ P`. -/
theorem sum_ncard_eq_sum_ncard_tubeBush {P : Set α} (hP : P.Finite) (I : Finset ι)
    {S : ι → Set α} (hS : ∀ i ∈ I, S i ⊆ P) :
    ∑ i ∈ I, (S i).ncard = ∑ x ∈ hP.toFinset, (tubeBush I S x).ncard := by
  classical
  calc ∑ i ∈ I, (S i).ncard
      = ∑ i ∈ I, ∑ x ∈ hP.toFinset, (if x ∈ S i then 1 else 0) :=
        Finset.sum_congr rfl fun i hi ↦ ncard_subset_eq_sum_ite hP (hS i hi)
    _ = ∑ x ∈ hP.toFinset, ∑ i ∈ I, (if x ∈ S i then 1 else 0) := Finset.sum_comm
    _ = ∑ x ∈ hP.toFinset, (tubeBush I S x).ncard :=
        Finset.sum_congr rfl fun x _ ↦ (ncard_tubeBush_eq_sum_ite I S x).symm

/-- Second-moment incidence identity: if `P` is finite and `S i ⊆ P` for every `i ∈ I`, then the
sum of squared bush multiplicities `(tubeBush I S x).ncard ^ 2` over `x ∈ P` equals the double sum
of pairwise intersection cardinalities `(S i ∩ S j).ncard` over `i, j ∈ I`. -/
theorem sum_sq_ncard_tubeBush_eq_sum_ncard_inter {P : Set α} (hP : P.Finite) (I : Finset ι)
    {S : ι → Set α} (hS : ∀ i ∈ I, S i ⊆ P) :
    ∑ x ∈ hP.toFinset, (tubeBush I S x).ncard ^ 2 =
      ∑ i ∈ I, ∑ j ∈ I, (S i ∩ S j).ncard := by
  classical
  have hsq : ∀ x : α, (tubeBush I S x).ncard ^ 2 =
      ∑ i ∈ I, ∑ j ∈ I, if x ∈ S i ∩ S j then 1 else 0 := fun x ↦ by
    rw [ncard_tubeBush_eq_sum_ite I S x, sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hi : x ∈ S i <;> by_cases hj : x ∈ S j <;> simp [hi, hj]
  calc ∑ x ∈ hP.toFinset, (tubeBush I S x).ncard ^ 2
      = ∑ x ∈ hP.toFinset, ∑ i ∈ I, ∑ j ∈ I, (if x ∈ S i ∩ S j then 1 else 0) :=
        Finset.sum_congr rfl fun x _ ↦ hsq x
    _ = ∑ i ∈ I, ∑ x ∈ hP.toFinset, ∑ j ∈ I, (if x ∈ S i ∩ S j then 1 else 0) := Finset.sum_comm
    _ = ∑ i ∈ I, ∑ j ∈ I, ∑ x ∈ hP.toFinset, (if x ∈ S i ∩ S j then 1 else 0) :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ i ∈ I, ∑ j ∈ I, (S i ∩ S j).ncard :=
        Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl fun _ _ ↦
          (ncard_subset_eq_sum_ite hP (inter_subset_left.trans (hS i hi))).symm

/-- Cauchy–Schwarz $L^2$ incidence-multiplicity inequality: for any finite set $P$ and indexed
family $S_i \subseteq P$ ($i \in I$),
$(\sum_{i \in I} \# S_i)^2 \le (\# P) \sum_{i \in I} \sum_{j \in I} \#(S_i \cap S_j)$. -/
theorem sq_sum_ncard_le_ncard_mul_sum_inter {P : Set α} (hP : P.Finite) (I : Finset ι)
    {S : ι → Set α} (hS : ∀ i ∈ I, S i ⊆ P) :
    (∑ i ∈ I, ((S i).ncard : ℝ)) ^ 2 ≤
      (P.ncard : ℝ) * ∑ i ∈ I, ∑ j ∈ I, ((S i ∩ S j).ncard : ℝ) := by
  have h1 : (∑ i ∈ I, ((S i).ncard : ℝ)) =
      ∑ x ∈ hP.toFinset, ((tubeBush I S x).ncard : ℝ) := by
    exact_mod_cast sum_ncard_eq_sum_ncard_tubeBush hP I hS
  have h2 : (∑ x ∈ hP.toFinset, ((tubeBush I S x).ncard : ℝ) ^ 2) =
      ∑ i ∈ I, ∑ j ∈ I, ((S i ∩ S j).ncard : ℝ) := by
    exact_mod_cast sum_sq_ncard_tubeBush_eq_sum_ncard_inter hP I hS
  rw [h1, ← h2, ncard_eq_toFinset_card P hP]
  exact sq_sum_le_card_mul_sum_sq

/-- Córdoba–Wolff Cauchy–Schwarz $L^2$ multiplicity chain: if $P$ is finite and each
$S_i \subseteq P$ ($i \in I$) satisfies $\# S_i \ge M \ge 0$, then $((\# I) M)^2$ is at most
$(\sum_{i \in I} \# S_i)^2 \le (\# P) \sum_{i \in I} \sum_{j \in I} \#(S_i \cap S_j)$. -/
theorem sq_card_mul_le_ncard_mul_sum_inter {P : Set α} (hP : P.Finite) (I : Finset ι)
    {M : ℝ} (hM : 0 ≤ M) {S : ι → Set α} (hS : ∀ i ∈ I, S i ⊆ P)
    (hS_card : ∀ i ∈ I, M ≤ ((S i).ncard : ℝ)) :
    ((I.card : ℝ) * M) ^ 2 ≤ (∑ i ∈ I, ((S i).ncard : ℝ)) ^ 2 ∧
      (∑ i ∈ I, ((S i).ncard : ℝ)) ^ 2 ≤
        (P.ncard : ℝ) * ∑ i ∈ I, ∑ j ∈ I, ((S i ∩ S j).ncard : ℝ) := by
  refine ⟨?_, sq_sum_ncard_le_ncard_mul_sum_inter hP I hS⟩
  have hle : (I.card : ℝ) * M ≤ ∑ i ∈ I, ((S i).ncard : ℝ) := by
    simpa [nsmul_eq_mul] using Finset.card_nsmul_le_sum I _ M hS_card
  exact pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg _) hM) hle 2

end BushDefs

/-! ### Single-point bush multiplicity bounds under the two-ends condition -/

section SinglePointBush

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Single-point bush multiplicity bound (exterior form).** Let $P \subseteq E$ be finite,
$\delta \ge 0$, $\rho > 0$, $\eta \le 1$, and for each $i \in I$ let $v_i$ be a unit vector and
$S_i \subseteq P \cap T_\delta(p_i, v_i)$ be a $(\rho, \eta)$-two-ends set with $\# S_i \ge M$.
If at most $\Delta$ indices $i$ in the bush `Metric.tubeBush I S x` satisfy
$\mathrm{dirSine}(u, v_i) \le 2\delta / \rho$ for every unit vector $u$, then
$(1 - \eta) M \cdot \# I(x) \le \Delta \cdot \#(P \setminus \overline{B}(x, \rho))$. -/
theorem bush_ncard_mul_le_of_cone_cap {P : Set E} (hP : P.Finite) {I : Finset ι}
    {δ ρ η M Δ : ℝ} (hδ : 0 ≤ δ) (hρ : 0 < ρ) (hη : η ≤ 1)
    {v p : ι → E} (hv : ∀ i ∈ I, ‖v i‖ = 1) {S : ι → Set E}
    (hS_sub : ∀ i ∈ I, S i ⊆ P ∩ closedTube δ (p i) (v i))
    (hS_te : ∀ i ∈ I, IsTwoEndsSet ρ η (S i))
    (hS_card : ∀ i ∈ I, M ≤ ((S i).ncard : ℝ)) {x : E}
    (hcap : ∀ u : E, ‖u‖ = 1 →
      ({i : ι | i ∈ tubeBush I S x ∧ dirSine u (v i) ≤ 2 * δ / ρ}.ncard : ℝ) ≤ Δ) :
    (1 - η) * M * ((tubeBush I S x).ncard : ℝ) ≤
      Δ * ((P \ Metric.closedBall x ρ).ncard : ℝ) := by
  classical
  let B : Set ι := tubeBush I S x
  have hB_fin : B.Finite := finite_tubeBush I S x
  let Q : Set E := P \ Metric.closedBall x ρ
  have hQ_fin : Q.Finite := hP.sdiff
  let S' : ι → Set E := fun i ↦ S i \ Metric.closedBall x ρ
  have hS'_sub : ∀ i ∈ hB_fin.toFinset, S' i ⊆ Q := fun i hi ↦
    sdiff_subset_sdiff_left ((hS_sub i (hB_fin.mem_toFinset.mp hi).1).trans inter_subset_left)
  have hinc : ∑ i ∈ hB_fin.toFinset, (S' i).ncard =
      ∑ y ∈ hQ_fin.toFinset, (tubeBush hB_fin.toFinset S' y).ncard :=
    sum_ncard_eq_sum_ncard_tubeBush hQ_fin hB_fin.toFinset hS'_sub
  have hlhs : (1 - η) * M * (B.ncard : ℝ) ≤ ∑ i ∈ hB_fin.toFinset, ((S' i).ncard : ℝ) := by
    calc (1 - η) * M * (B.ncard : ℝ)
        = ∑ _ ∈ hB_fin.toFinset, (1 - η) * M := by
          rw [Finset.sum_const, nsmul_eq_mul, ncard_eq_toFinset_card B hB_fin, mul_comm]
      _ ≤ ∑ i ∈ hB_fin.toFinset, ((S' i).ncard : ℝ) :=
          Finset.sum_le_sum fun i hi ↦
            (mul_le_mul_of_nonneg_left (hS_card i (hB_fin.mem_toFinset.mp hi).1)
              (sub_nonneg.mpr hη)).trans
              ((hS_te i (hB_fin.mem_toFinset.mp hi).1).le_ncard_diff_closedBall x)
  have hrhs : (∑ y ∈ hQ_fin.toFinset, ((tubeBush hB_fin.toFinset S' y).ncard : ℝ)) ≤
      Δ * (Q.ncard : ℝ) := by
    calc (∑ y ∈ hQ_fin.toFinset, ((tubeBush hB_fin.toFinset S' y).ncard : ℝ))
        ≤ ∑ _ ∈ hQ_fin.toFinset, Δ := by
          refine Finset.sum_le_sum fun y hy ↦ ?_
          have hyQ : y ∈ Q := hQ_fin.mem_toFinset.mp hy
          have hdist : ρ < dist y x := not_le.mp (hyQ.2 ∘ Metric.mem_closedBall.mpr)
          have hxy : x ≠ y := fun h ↦ hρ.not_gt (by simpa [h] using hdist)
          have hnorm_pos : 0 < ‖y - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy.symm)
          let u : E := ‖y - x‖⁻¹ • (y - x)
          have hu : ‖u‖ = 1 := by
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hnorm_pos),
              inv_mul_cancel₀ hnorm_pos.ne']
          have hsub_cap : tubeBush hB_fin.toFinset S' y ⊆
              {i : ι | i ∈ tubeBush I S x ∧ dirSine u (v i) ≤ 2 * δ / ρ} := by
            intro i hi
            rw [mem_tubeBush_iff, Finite.mem_toFinset] at hi
            have hiI : i ∈ I := hi.1.1
            have hchord := dirSine_unitChord_mul_dist_le_two_mul (hv i hiI) hδ hxy
              (hS_sub i hiI hi.1.2).2 (hS_sub i hiI hi.2.1).2
            refine ⟨hi.1, (le_div_iff₀ hρ).mpr ?_⟩
            exact (mul_le_mul_of_nonneg_left (dist_comm y x ▸ hdist.le)
              (dirSine_nonneg u (v i))).trans hchord
          exact (Nat.cast_le.mpr (ncard_le_ncard hsub_cap (hB_fin.subset fun _ h ↦ h.1))).trans
            (hcap u hu)
      _ = Δ * (Q.ncard : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul, ncard_eq_toFinset_card Q hQ_fin, mul_comm]
  have hinc_real : (∑ i ∈ hB_fin.toFinset, ((S' i).ncard : ℝ)) =
      ∑ y ∈ hQ_fin.toFinset, ((tubeBush hB_fin.toFinset S' y).ncard : ℝ) := by exact_mod_cast hinc
  exact hlhs.trans (hinc_real.trans_le hrhs)

/-- **Single-point bush multiplicity bound.** Under the hypotheses of
`Metric.bush_ncard_mul_le_of_cone_cap` with $\Delta \ge 0$,
$(1 - \eta) M \cdot \# I(x) \le \Delta \cdot (\# P)$. -/
theorem bush_ncard_mul_le_ncard {P : Set E} (hP : P.Finite) {I : Finset ι}
    {δ ρ η M Δ : ℝ} (hδ : 0 ≤ δ) (hρ : 0 < ρ) (hη : η ≤ 1) (hΔ : 0 ≤ Δ)
    {v p : ι → E} (hv : ∀ i ∈ I, ‖v i‖ = 1) {S : ι → Set E}
    (hS_sub : ∀ i ∈ I, S i ⊆ P ∩ closedTube δ (p i) (v i))
    (hS_te : ∀ i ∈ I, IsTwoEndsSet ρ η (S i))
    (hS_card : ∀ i ∈ I, M ≤ ((S i).ncard : ℝ)) {x : E}
    (hcap : ∀ u : E, ‖u‖ = 1 →
      ({i : ι | i ∈ tubeBush I S x ∧ dirSine u (v i) ≤ 2 * δ / ρ}.ncard : ℝ) ≤ Δ) :
    (1 - η) * M * ((tubeBush I S x).ncard : ℝ) ≤ Δ * (P.ncard : ℝ) :=
  (bush_ncard_mul_le_of_cone_cap hP hδ hρ hη hv hS_sub hS_te hS_card hcap).trans
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (ncard_le_ncard sdiff_subset hP)) hΔ)

/-- **Pairwise disjointness of exterior bush arms.** If $\delta \ge 0$, $\rho > 0$, each
$S_i \subseteq T_\delta(p_i, v_i)$ has unit direction $v_i$, and distinct indices
$i \neq j$ in `Metric.tubeBush I S x` satisfy $\mathrm{dirSine}(v_i, v_j) > 4\delta / \rho$, then
the exterior arms $S_i \setminus \overline{B}(x, \rho)$ ($i \in I(x)$) are pairwise disjoint. -/
theorem pairwiseDisjoint_diff_closedBall_of_lt_dirSine {I : Finset ι} {δ ρ : ℝ}
    (hδ : 0 ≤ δ) (hρ : 0 < ρ) {v p : ι → E} (hv : ∀ i ∈ I, ‖v i‖ = 1)
    {S : ι → Set E} (hS_tube : ∀ i ∈ I, S i ⊆ closedTube δ (p i) (v i)) {x : E}
    (hsep : ∀ i ∈ tubeBush I S x, ∀ j ∈ tubeBush I S x, i ≠ j →
      4 * δ / ρ < dirSine (v i) (v j)) :
    (tubeBush I S x).PairwiseDisjoint fun i ↦ S i \ Metric.closedBall x ρ := by
  intro i hi j hj hij
  refine disjoint_left.mpr fun y hyi hyj ↦ ?_
  have hdist : ρ < dist y x := not_le.mp (hyi.2 ∘ Metric.mem_closedBall.mpr)
  have hmul := dirSine_mul_dist_le_four_mul (hv i hi.1) (hv j hj.1) hδ
    (hS_tube i hi.1 hi.2) (hS_tube i hi.1 hyi.1)
    (hS_tube j hj.1 hj.2) (hS_tube j hj.1 hyj.1)
  have hle : dirSine (v i) (v j) * ρ ≤ 4 * δ :=
    (mul_le_mul_of_nonneg_left (dist_comm y x ▸ hdist.le) (dirSine_nonneg (v i) (v j))).trans hmul
  exact ((div_lt_iff₀ hρ).mp (hsep i hi j hj hij)).not_ge hle

/-- **Single-point bush multiplicity bound under pairwise angular separation (exterior form).**
Under the tube-shading and two-ends hypotheses of `Metric.bush_ncard_mul_le_of_cone_cap`, if
distinct indices $i \neq j$ in `Metric.tubeBush I S x` satisfy
$\mathrm{dirSine}(v_i, v_j) > 4\delta / \rho$, then
$(1 - \eta) M \cdot \# I(x) \le \#(P \setminus \overline{B}(x, \rho))$. -/
theorem bush_ncard_mul_le_of_lt_dirSine {P : Set E} (hP : P.Finite) {I : Finset ι}
    {δ ρ η M : ℝ} (hδ : 0 ≤ δ) (hρ : 0 < ρ) (hη : η ≤ 1)
    {v p : ι → E} (hv : ∀ i ∈ I, ‖v i‖ = 1) {S : ι → Set E}
    (hS_sub : ∀ i ∈ I, S i ⊆ P ∩ closedTube δ (p i) (v i))
    (hS_te : ∀ i ∈ I, IsTwoEndsSet ρ η (S i))
    (hS_card : ∀ i ∈ I, M ≤ ((S i).ncard : ℝ)) {x : E}
    (hsep : ∀ i ∈ tubeBush I S x, ∀ j ∈ tubeBush I S x, i ≠ j →
      4 * δ / ρ < dirSine (v i) (v j)) :
    (1 - η) * M * ((tubeBush I S x).ncard : ℝ) ≤
      ((P \ Metric.closedBall x ρ).ncard : ℝ) := by
  let B : Set ι := tubeBush I S x
  have hB_fin : B.Finite := finite_tubeBush I S x
  have hdisj := pairwiseDisjoint_diff_closedBall_of_lt_dirSine hδ hρ hv
    (fun i hi ↦ (hS_sub i hi).trans inter_subset_right) hsep
  have hU_sub : (⋃ i ∈ B, S i \ Metric.closedBall x ρ) ⊆ P \ Metric.closedBall x ρ :=
    iUnion₂_subset fun i hi ↦ sdiff_subset_sdiff_left ((hS_sub i hi.1).trans inter_subset_left)
  have hU_card : (⋃ i ∈ B, S i \ Metric.closedBall x ρ).ncard =
      ∑ i ∈ hB_fin.toFinset, (S i \ Metric.closedBall x ρ).ncard := by
    rw [hB_fin.ncard_biUnion (fun i hi ↦ (hS_te i hi.1).finite.sdiff) hdisj,
      finsum_mem_eq_finite_toFinset_sum _ hB_fin]
  have hU_le : (∑ i ∈ hB_fin.toFinset, ((S i \ Metric.closedBall x ρ).ncard : ℝ)) ≤
      ((P \ Metric.closedBall x ρ).ncard : ℝ) := by
    exact_mod_cast hU_card ▸ ncard_le_ncard hU_sub hP.sdiff
  calc (1 - η) * M * (B.ncard : ℝ)
      = ∑ _ ∈ hB_fin.toFinset, (1 - η) * M := by
        rw [Finset.sum_const, nsmul_eq_mul, ncard_eq_toFinset_card B hB_fin, mul_comm]
    _ ≤ ∑ i ∈ hB_fin.toFinset, ((S i \ Metric.closedBall x ρ).ncard : ℝ) :=
        Finset.sum_le_sum fun i hi ↦
          (mul_le_mul_of_nonneg_left (hS_card i (hB_fin.mem_toFinset.mp hi).1)
            (sub_nonneg.mpr hη)).trans
            ((hS_te i (hB_fin.mem_toFinset.mp hi).1).le_ncard_diff_closedBall x)
    _ ≤ ((P \ Metric.closedBall x ρ).ncard : ℝ) := hU_le

/-- **Single-point bush multiplicity bound under pairwise angular separation.** Under the
hypotheses of `Metric.bush_ncard_mul_le_of_lt_dirSine`,
$(1 - \eta) M \cdot \# I(x) \le \# P$. -/
theorem bush_ncard_mul_le_ncard_of_lt_dirSine {P : Set E} (hP : P.Finite) {I : Finset ι}
    {δ ρ η M : ℝ} (hδ : 0 ≤ δ) (hρ : 0 < ρ) (hη : η ≤ 1)
    {v p : ι → E} (hv : ∀ i ∈ I, ‖v i‖ = 1) {S : ι → Set E}
    (hS_sub : ∀ i ∈ I, S i ⊆ P ∩ closedTube δ (p i) (v i))
    (hS_te : ∀ i ∈ I, IsTwoEndsSet ρ η (S i))
    (hS_card : ∀ i ∈ I, M ≤ ((S i).ncard : ℝ)) {x : E}
    (hsep : ∀ i ∈ tubeBush I S x, ∀ j ∈ tubeBush I S x, i ≠ j →
      4 * δ / ρ < dirSine (v i) (v j)) :
    (1 - η) * M * ((tubeBush I S x).ncard : ℝ) ≤ (P.ncard : ℝ) :=
  (bush_ncard_mul_le_of_lt_dirSine hP hδ hρ hη hv hS_sub hS_te hS_card hsep).trans
    (Nat.cast_le.mpr (ncard_le_ncard sdiff_subset hP))

end SinglePointBush

/-! ### Discretized two-ends Furstenberg theorems -/

section TwoEndsFurstenberg

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Discretized two-ends Furstenberg theorem (master double-counting bound).** Let
$P \subseteq E$ be finite, $\delta \ge 0$, $\rho > 0$, $\eta \le 1$, $M \ge 0$, and $\Delta \ge 0$.
If each $S_i \subseteq P \cap T_\delta(p_i, v_i)$ ($i \in I$, $\|v_i\| = 1$) is a
$(\rho, \eta)$-two-ends set with $\# S_i \ge M$, and for every $x \in P$ and unit vector $u$ at
most $\Delta$ indices $i \in I(x)$ satisfy $\mathrm{dirSine}(u, v_i) \le 2\delta / \rho$, then
$(1 - \eta) (\# I) M^2 \le \Delta \cdot (\# P)^2$. -/
theorem twoEnds_furstenberg_master_bound {P : Set E} (hP : P.Finite) {I : Finset ι}
    {δ ρ η M Δ : ℝ} (hδ : 0 ≤ δ) (hρ : 0 < ρ) (hη : η ≤ 1) (hM : 0 ≤ M) (hΔ : 0 ≤ Δ)
    {v p : ι → E} (hv : ∀ i ∈ I, ‖v i‖ = 1) {S : ι → Set E}
    (hS_sub : ∀ i ∈ I, S i ⊆ P ∩ closedTube δ (p i) (v i))
    (hS_te : ∀ i ∈ I, IsTwoEndsSet ρ η (S i))
    (hS_card : ∀ i ∈ I, M ≤ ((S i).ncard : ℝ))
    (hcap : ∀ x ∈ P, ∀ u : E, ‖u‖ = 1 →
      ({i : ι | i ∈ tubeBush I S x ∧ dirSine u (v i) ≤ 2 * δ / ρ}.ncard : ℝ) ≤ Δ) :
    (1 - η) * (I.card : ℝ) * M ^ 2 ≤ Δ * (P.ncard : ℝ) ^ 2 := by
  have hsum_card : (I.card : ℝ) * M ≤
      ∑ x ∈ hP.toFinset, ((tubeBush I S x).ncard : ℝ) := by
    have hle : (I.card : ℝ) * M ≤ ∑ i ∈ I, ((S i).ncard : ℝ) := by
      simpa [nsmul_eq_mul] using Finset.card_nsmul_le_sum I _ M hS_card
    have heq : (∑ i ∈ I, ((S i).ncard : ℝ)) =
        ∑ x ∈ hP.toFinset, ((tubeBush I S x).ncard : ℝ) := by
      exact_mod_cast sum_ncard_eq_sum_ncard_tubeBush hP I
        (fun i hi ↦ (hS_sub i hi).trans inter_subset_left)
    exact hle.trans_eq heq
  calc (1 - η) * (I.card : ℝ) * M ^ 2
      = (1 - η) * M * ((I.card : ℝ) * M) := by ring
    _ ≤ (1 - η) * M * ∑ x ∈ hP.toFinset, ((tubeBush I S x).ncard : ℝ) :=
        mul_le_mul_of_nonneg_left hsum_card (mul_nonneg (sub_nonneg.mpr hη) hM)
    _ = ∑ x ∈ hP.toFinset, (1 - η) * M * ((tubeBush I S x).ncard : ℝ) := Finset.mul_sum _ _ _
    _ ≤ ∑ _ ∈ hP.toFinset, Δ * (P.ncard : ℝ) :=
        Finset.sum_le_sum fun x hx ↦ bush_ncard_mul_le_ncard hP hδ hρ hη hΔ hv hS_sub hS_te
          hS_card (hcap x (hP.mem_toFinset.mp hx))
    _ = Δ * (P.ncard : ℝ) ^ 2 := by
        rw [Finset.sum_const, nsmul_eq_mul, ncard_eq_toFinset_card P hP]
        ring

/-- **Projective cone-cap multiplicity bound on a separated bush.** In a finite-dimensional real
inner product space $E$, if $\delta > 0$, $4\sqrt{2}\,\delta \le \rho$, each $v_i$ ($i \in I$) is a
unit vector, and on the bush `Metric.tubeBush I S x` the direction map $i \mapsto v_i$ is injective
with distinct image vectors satisfying $\delta \le \mathrm{dist}(w_1, w_2)$, then for every unit
vector $u \in E$ at most $2 (1 + 8 / \rho)^{\mathrm{finrank}_{\mathbb{R}} E - 1}$ indices
$i \in I(x)$ satisfy $\mathrm{dirSine}(u, v_i) \le 2\delta / \rho$. -/
theorem bush_cone_cap_ncard_le_of_pairwise_le_dist [FiniteDimensional ℝ E] {I : Finset ι}
    {δ : ℝ} (hδ : 0 < δ) {ρ : ℝ} (hρ : 4 * √2 * δ ≤ ρ) {v : ι → E} (hv : ∀ i ∈ I, ‖v i‖ = 1)
    {S : ι → Set E} {x : E} (hinj : Set.InjOn v (tubeBush I S x))
    (hsep : (v '' tubeBush I S x).Pairwise fun w₁ w₂ ↦ δ ≤ dist w₁ w₂) {u : E} (hu : ‖u‖ = 1) :
    ({i : ι | i ∈ tubeBush I S x ∧ dirSine u (v i) ≤ 2 * δ / ρ}.ncard : ℝ) ≤
      2 * (1 + 8 / ρ) ^ (Module.finrank ℝ E - 1) := by
  have hsqrt_pos : 0 < √2 := Real.sqrt_pos.mpr zero_lt_two
  have hρ_pos : 0 < ρ := (by positivity : 0 < 4 * √2 * δ).trans_le hρ
  set σ₀ : ℝ := 2 * δ / ρ
  have hσ₀_nonneg : 0 ≤ σ₀ := div_nonneg (mul_nonneg zero_le_two hδ.le) hρ_pos.le
  have hσ₀_le : σ₀ ≤ 1 / (2 * √2) := by
    rw [div_le_div_iff₀ hρ_pos (by positivity)]
    linarith
  let A : Set ι := {i : ι | i ∈ tubeBush I S x ∧ dirSine u (v i) ≤ σ₀}
  have hA_sub : A ⊆ tubeBush I S x := fun _ h ↦ h.1
  have himg_fin : (v '' A).Finite := ((finite_tubeBush I S x).subset hA_sub).image v
  let F : Finset E := himg_fin.toFinset
  have hcard_eq : (A.ncard : ℝ) = (F.card : ℝ) := by
    rw [← (hinj.mono hA_sub).ncard_image, ncard_eq_toFinset_card _ himg_fin]
  have hF_sub : (F : Set E) ⊆ {w : E | w ∈ Metric.sphere (0 : E) 1 ∧ dirSine u w ≤ σ₀} := by
    intro w hw
    rw [Finite.coe_toFinset] at hw
    rcases hw with ⟨i, hiA, rfl⟩
    exact ⟨by simpa using hv i hiA.1.1, hiA.2⟩
  have hF_sep : (F : Set E).Pairwise fun w₁ w₂ ↦ δ ≤ dist w₁ w₂ := by
    rw [Finite.coe_toFinset]
    exact hsep.mono (image_mono hA_sub)
  have hpack := card_le_of_pairwise_le_dist_sphere_dirSine_le hu hσ₀_nonneg hσ₀_le hδ hF_sub hF_sep
  have hratio : 4 * σ₀ / δ = 8 / ρ := by
    have hδ_ne : δ ≠ 0 := hδ.ne'
    have hρ_ne : ρ ≠ 0 := hρ_pos.ne'
    dsimp [σ₀]
    field_simp
    ring
  rw [hcard_eq]
  simpa only [hratio] using hpack

/-- **Projective cone-cap multiplicity bound on a separated bush (`Metric.IsSeparated` form).** In a
finite-dimensional real inner product space $E$, if $\delta \neq 0$, $4\sqrt{2}\,\delta \le \rho$,
each $v_i$ ($i \in I$) is a unit vector, and on the bush `Metric.tubeBush I S x` the direction map
$i \mapsto v_i$ is injective with $\delta$-separated image (`Metric.IsSeparated`), then for every
unit vector $u \in E$ at most $2 (1 + 8 / \rho)^{\mathrm{finrank}_{\mathbb{R}} E - 1}$ indices
$i \in I(x)$ satisfy $\mathrm{dirSine}(u, v_i) \le 2\delta / \rho$. -/
theorem bush_cone_cap_ncard_le [FiniteDimensional ℝ E] {I : Finset ι} {δ : ℝ≥0} (hδ : δ ≠ 0)
    {ρ : ℝ} (hρ : 4 * √2 * (δ : ℝ) ≤ ρ) {v : ι → E} (hv : ∀ i ∈ I, ‖v i‖ = 1)
    {S : ι → Set E} {x : E} (hinj : Set.InjOn v (tubeBush I S x))
    (hsep : Metric.IsSeparated δ (v '' tubeBush I S x)) {u : E} (hu : ‖u‖ = 1) :
    ({i : ι | i ∈ tubeBush I S x ∧ dirSine u (v i) ≤ 2 * (δ : ℝ) / ρ}.ncard : ℝ) ≤
      2 * (1 + 8 / ρ) ^ (Module.finrank ℝ E - 1) := by
  refine bush_cone_cap_ncard_le_of_pairwise_le_dist
    (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hδ)) hρ hv hinj (fun w₁ hw₁ w₂ hw₂ hne ↦ ?_) hu
  have hlt : (δ : ℝ≥0∞) < edist w₁ w₂ := hsep hw₁ hw₂ hne
  rw [edist_nndist, ENNReal.coe_lt_coe, ← NNReal.coe_lt_coe, coe_nndist] at hlt
  exact hlt.le

/-- **Euclidean codimension-one two-ends Furstenberg bound.** In a finite-dimensional real inner
product space $E$, if $P$ is finite, $\delta > 0$, $4\sqrt{2}\,\delta \le \rho$, $\eta \le 1$,
$M \ge 0$, each $S_i \subseteq P \cap T_\delta(p_i, v_i)$ ($i \in I$, $\|v_i\| = 1$) is a
$(\rho, \eta)$-two-ends set with $\# S_i \ge M$, and on each bush `Metric.tubeBush I S x`
($x \in P$) the direction map $i \mapsto v_i$ is injective with distinct image vectors satisfying
$\delta \le \mathrm{dist}(w_1, w_2)$, then
$(1 - \eta) (\# I) M^2 \le 2 (1 + 8 / \rho)^{\mathrm{finrank}_{\mathbb{R}} E - 1} (\# P)^2$. -/
theorem twoEnds_furstenberg_euclidean_bound_of_pairwise_le_dist [FiniteDimensional ℝ E]
    {P : Set E} (hP : P.Finite) {I : Finset ι} {δ : ℝ} (hδ : 0 < δ) {ρ η M : ℝ}
    (hρ : 4 * √2 * δ ≤ ρ) (hη : η ≤ 1) (hM : 0 ≤ M) {v p : ι → E} (hv : ∀ i ∈ I, ‖v i‖ = 1)
    {S : ι → Set E} (hS_sub : ∀ i ∈ I, S i ⊆ P ∩ closedTube δ (p i) (v i))
    (hS_te : ∀ i ∈ I, IsTwoEndsSet ρ η (S i)) (hS_card : ∀ i ∈ I, M ≤ ((S i).ncard : ℝ))
    (hinj : ∀ x ∈ P, Set.InjOn v (tubeBush I S x))
    (hsep : ∀ x ∈ P, (v '' tubeBush I S x).Pairwise fun w₁ w₂ ↦ δ ≤ dist w₁ w₂) :
    (1 - η) * (I.card : ℝ) * M ^ 2 ≤
      2 * (1 + 8 / ρ) ^ (Module.finrank ℝ E - 1) * (P.ncard : ℝ) ^ 2 := by
  have hsqrt_pos : 0 < √2 := Real.sqrt_pos.mpr zero_lt_two
  have hρ_pos : 0 < ρ := (by positivity : 0 < 4 * √2 * δ).trans_le hρ
  exact twoEnds_furstenberg_master_bound hP hδ.le hρ_pos hη hM (by positivity) hv hS_sub hS_te
    hS_card fun x hx _ hu ↦
      bush_cone_cap_ncard_le_of_pairwise_le_dist hδ hρ hv (hinj x hx) (hsep x hx) hu

/-- **Euclidean codimension-one two-ends Furstenberg bound (`Metric.IsSeparated` form).** In a
finite-dimensional real inner product space $E$, if $P$ is finite, $\delta \neq 0$,
$4\sqrt{2}\,\delta \le \rho$, $\eta \le 1$, $M \ge 0$, each
$S_i \subseteq P \cap T_\delta(p_i, v_i)$ ($i \in I$, $\|v_i\| = 1$) is a $(\rho, \eta)$-two-ends
set with $\# S_i \ge M$, and on each bush `Metric.tubeBush I S x` ($x \in P$) the direction map
$i \mapsto v_i$ is injective with $\delta$-separated image (`Metric.IsSeparated`), then
$(1 - \eta) (\# I) M^2 \le 2 (1 + 8 / \rho)^{\mathrm{finrank}_{\mathbb{R}} E - 1} (\# P)^2$. -/
theorem twoEnds_furstenberg_euclidean_bound [FiniteDimensional ℝ E] {P : Set E} (hP : P.Finite)
    {I : Finset ι} {δ : ℝ≥0} (hδ : δ ≠ 0) {ρ η M : ℝ} (hρ : 4 * √2 * (δ : ℝ) ≤ ρ)
    (hη : η ≤ 1) (hM : 0 ≤ M) {v p : ι → E} (hv : ∀ i ∈ I, ‖v i‖ = 1) {S : ι → Set E}
    (hS_sub : ∀ i ∈ I, S i ⊆ P ∩ closedTube δ (p i) (v i))
    (hS_te : ∀ i ∈ I, IsTwoEndsSet ρ η (S i))
    (hS_card : ∀ i ∈ I, M ≤ ((S i).ncard : ℝ))
    (hinj : ∀ x ∈ P, Set.InjOn v (tubeBush I S x))
    (hsep : ∀ x ∈ P, Metric.IsSeparated δ (v '' tubeBush I S x)) :
    (1 - η) * (I.card : ℝ) * M ^ 2 ≤
      2 * (1 + 8 / ρ) ^ (Module.finrank ℝ E - 1) * (P.ncard : ℝ) ^ 2 := by
  have hδ_pos : 0 < (δ : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hδ)
  have hsqrt_pos : 0 < √2 := Real.sqrt_pos.mpr zero_lt_two
  have hρ_pos : 0 < ρ := (by positivity : 0 < 4 * √2 * (δ : ℝ)).trans_le hρ
  exact twoEnds_furstenberg_master_bound hP δ.2 hρ_pos hη hM (by positivity) hv hS_sub hS_te
    hS_card fun x hx _ hu ↦ bush_cone_cap_ncard_le hδ hρ hv (hinj x hx) (hsep x hx) hu

/-- **Planar two-ends Furstenberg bound.** In a $2$-dimensional real inner product space $E$
($\mathrm{finrank}_{\mathbb{R}} E = 2$), under the hypotheses of
`Metric.twoEnds_furstenberg_euclidean_bound_of_pairwise_le_dist`,
$(1 - \eta) (\# I) M^2 \le 2 (1 + 8 / \rho) (\# P)^2$. -/
theorem twoEnds_furstenberg_planar_bound_of_pairwise_le_dist [FiniteDimensional ℝ E]
    (hdim : Module.finrank ℝ E = 2) {P : Set E} (hP : P.Finite)
    {I : Finset ι} {δ : ℝ} (hδ : 0 < δ) {ρ η M : ℝ} (hρ : 4 * √2 * δ ≤ ρ)
    (hη : η ≤ 1) (hM : 0 ≤ M) {v p : ι → E} (hv : ∀ i ∈ I, ‖v i‖ = 1) {S : ι → Set E}
    (hS_sub : ∀ i ∈ I, S i ⊆ P ∩ closedTube δ (p i) (v i))
    (hS_te : ∀ i ∈ I, IsTwoEndsSet ρ η (S i))
    (hS_card : ∀ i ∈ I, M ≤ ((S i).ncard : ℝ))
    (hinj : ∀ x ∈ P, Set.InjOn v (tubeBush I S x))
    (hsep : ∀ x ∈ P, (v '' tubeBush I S x).Pairwise fun w₁ w₂ ↦ δ ≤ dist w₁ w₂) :
    (1 - η) * (I.card : ℝ) * M ^ 2 ≤ 2 * (1 + 8 / ρ) * (P.ncard : ℝ) ^ 2 := by
  simpa [hdim] using twoEnds_furstenberg_euclidean_bound_of_pairwise_le_dist hP hδ hρ hη hM hv
    hS_sub hS_te hS_card hinj hsep

/-- **Planar two-ends Furstenberg bound (`Metric.IsSeparated` form).** In a $2$-dimensional real
inner product space $E$ ($\mathrm{finrank}_{\mathbb{R}} E = 2$), under the hypotheses of
`Metric.twoEnds_furstenberg_euclidean_bound`,
$(1 - \eta) (\# I) M^2 \le 2 (1 + 8 / \rho) (\# P)^2$. -/
theorem twoEnds_furstenberg_planar_bound [FiniteDimensional ℝ E]
    (hdim : Module.finrank ℝ E = 2) {P : Set E} (hP : P.Finite)
    {I : Finset ι} {δ : ℝ≥0} (hδ : δ ≠ 0) {ρ η M : ℝ} (hρ : 4 * √2 * (δ : ℝ) ≤ ρ)
    (hη : η ≤ 1) (hM : 0 ≤ M) {v p : ι → E} (hv : ∀ i ∈ I, ‖v i‖ = 1) {S : ι → Set E}
    (hS_sub : ∀ i ∈ I, S i ⊆ P ∩ closedTube δ (p i) (v i))
    (hS_te : ∀ i ∈ I, IsTwoEndsSet ρ η (S i))
    (hS_card : ∀ i ∈ I, M ≤ ((S i).ncard : ℝ))
    (hinj : ∀ x ∈ P, Set.InjOn v (tubeBush I S x))
    (hsep : ∀ x ∈ P, Metric.IsSeparated δ (v '' tubeBush I S x)) :
    (1 - η) * (I.card : ℝ) * M ^ 2 ≤ 2 * (1 + 8 / ρ) * (P.ncard : ℝ) ^ 2 := by
  simpa [hdim] using
    twoEnds_furstenberg_euclidean_bound hP hδ hρ hη hM hv hS_sub hS_te hS_card hinj hsep

/-- **Katz–Tao directional two-ends Furstenberg bound.** Let $P \subseteq E$ be finite,
$\delta > 0$, $0 < \rho \le 2\sqrt{2}$, $\eta \le 1$, $M \ge 0$, $t \in \mathbb{R}$, and
$C_{\mathrm{dir}} \ge 0$. If each $S_i \subseteq P \cap T_\delta(p_i, v_i)$ ($i \in I$,
$\|v_i\| = 1$) is a $(\rho, \eta)$-two-ends set with $\# S_i \ge M$, the direction map
$i \mapsto v_i$ is injective on each bush `Metric.tubeBush I S x` ($x \in P$), and
$\{v_i : i \in I\}$ is a Katz–Tao $(\delta, t, C_{\mathrm{dir}})$-set in $E$, then
$(1 - \eta) (\# I) M^2 \le 2 C_{\mathrm{dir}} (2\sqrt{2} / \rho)^t (\# P)^2$. -/
theorem twoEnds_furstenberg_katzTao_directions {P : Set E} (hP : P.Finite) {I : Finset ι}
    {δ ρ η M t C_dir : ℝ} (hδ : 0 < δ) (hρ₀ : 0 < ρ) (hρ : ρ ≤ 2 * √2) (hη : η ≤ 1)
    (hM : 0 ≤ M) (hC : 0 ≤ C_dir) {v p : ι → E} (hv : ∀ i ∈ I, ‖v i‖ = 1)
    {S : ι → Set E} (hS_sub : ∀ i ∈ I, S i ⊆ P ∩ closedTube δ (p i) (v i))
    (hS_te : ∀ i ∈ I, IsTwoEndsSet ρ η (S i))
    (hS_card : ∀ i ∈ I, M ≤ ((S i).ncard : ℝ))
    (hinj : ∀ x ∈ P, Set.InjOn v (tubeBush I S x))
    (hV : IsKatzTaoSet δ t C_dir (v '' (I : Set ι))) :
    (1 - η) * (I.card : ℝ) * M ^ 2 ≤
      2 * C_dir * (2 * √2 / ρ) ^ t * (P.ncard : ℝ) ^ 2 := by
  set Δ : ℝ := 2 * C_dir * (2 * √2 / ρ) ^ t
  have hΔ : 0 ≤ Δ := mul_nonneg (mul_nonneg zero_le_two hC)
    (Real.rpow_nonneg (div_nonneg (by positivity) hρ₀.le) t)
  refine twoEnds_furstenberg_master_bound hP hδ.le hρ₀ hη hM hΔ hv hS_sub hS_te hS_card ?_
  intro x hx u hu
  let A : Set ι := {i : ι | i ∈ tubeBush I S x ∧ dirSine u (v i) ≤ 2 * δ / ρ}
  have hA_sub : A ⊆ tubeBush I S x := fun _ h ↦ h.1
  let V : Set E := v '' (I : Set ι)
  set r : ℝ := 2 * √2 * δ / ρ
  have hr : δ ≤ r := by rw [le_div_iff₀ hρ₀]; nlinarith [mul_le_mul_of_nonneg_left hρ hδ.le]
  have hcov : v '' A ⊆ (V ∩ Metric.closedBall u r) ∪ (V ∩ Metric.closedBall (-u) r) := by
    rintro _ ⟨i, hiA, rfl⟩
    have hmem_V : v i ∈ V := ⟨i, hiA.1.1, rfl⟩
    have hrad : √2 * (2 * δ / ρ) = r := by ring
    rcases mem_closedBall_or_neg_of_dirSine_le hu (hv i hiA.1.1) hiA.2 with hb₁ | hb₂
    · exact Or.inl ⟨hmem_V, hrad ▸ hb₁⟩
    · exact Or.inr ⟨hmem_V, hrad ▸ hb₂⟩
  have hle_nat : A.ncard ≤
      (V ∩ Metric.closedBall u r).ncard + (V ∩ Metric.closedBall (-u) r).ncard := by
    rw [← ((hinj x hx).mono hA_sub).ncard_image]
    exact (ncard_le_ncard hcov
      ((hV.finite.subset inter_subset_left).union (hV.finite.subset inter_subset_left))).trans
      (ncard_union_le _ _)
  have hratio : r / δ = 2 * √2 / ρ := by
    have hδ_ne : δ ≠ 0 := hδ.ne'
    dsimp [r]; field_simp
  calc (A.ncard : ℝ)
      ≤ ((V ∩ Metric.closedBall u r).ncard : ℝ) +
          ((V ∩ Metric.closedBall (-u) r).ncard : ℝ) := by exact_mod_cast hle_nat
    _ ≤ C_dir * (r / δ) ^ t + C_dir * (r / δ) ^ t :=
        add_le_add (hV.ncard_inter_closedBall_le u hr) (hV.ncard_inter_closedBall_le (-u) hr)
    _ = Δ := by rw [hratio]; ring

end TwoEndsFurstenberg

/-! ### Pairwise transverse Katz–Tao tube intersection bounds -/

section CordobaL2

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Transverse closed $\delta$-tubes ($\delta \ge 0$) with unit directions $v_1, v_2$ satisfying
$\mathrm{dirSine}(v_1, v_2) > 0$ have bounded intersection. -/
theorem isBounded_inter_closedTube {v₁ v₂ : E} (hv₁ : ‖v₁‖ = 1) (hv₂ : ‖v₂‖ = 1)
    {δ : ℝ} (hδ : 0 ≤ δ) (p₁ p₂ : E) (hsin : 0 < dirSine v₁ v₂) :
    Bornology.IsBounded (closedTube δ p₁ v₁ ∩ closedTube δ p₂ v₂) := by
  rw [Metric.isBounded_iff]
  refine ⟨4 * δ / dirSine v₁ v₂, fun x hx y hy ↦ (le_div_iff₀ hsin).mpr ?_⟩
  simpa only [mul_comm] using dirSine_mul_dist_le_four_mul hv₁ hv₂ hδ hx.1 hy.1 hx.2 hy.2

/-- **Diameter bound for transverse tube intersections.** For $\delta \ge 0$ and unit vectors
$v_1, v_2$ with $\mathrm{dirSine}(v_1, v_2) > 0$, the intersection
$T_\delta(p_1, v_1) \cap T_\delta(p_2, v_2)$ has metric diameter at most
$4\delta / \mathrm{dirSine}(v_1, v_2)$. -/
theorem diam_inter_closedTube_le {v₁ v₂ : E} (hv₁ : ‖v₁‖ = 1) (hv₂ : ‖v₂‖ = 1)
    {δ : ℝ} (hδ : 0 ≤ δ) (p₁ p₂ : E) (hsin : 0 < dirSine v₁ v₂) :
    Metric.diam (closedTube δ p₁ v₁ ∩ closedTube δ p₂ v₂) ≤ 4 * δ / dirSine v₁ v₂ := by
  refine Metric.diam_le_of_forall_dist_le (div_nonneg (by positivity) hsin.le) fun x hx y hy ↦ ?_
  rw [le_div_iff₀ hsin, mul_comm]
  exact dirSine_mul_dist_le_four_mul hv₁ hv₂ hδ hx.1 hy.1 hx.2 hy.2

/-- Any subset $Q \subseteq T_\delta(p_1, v_1) \cap T_\delta(p_2, v_2)$ of two transverse closed
$\delta$-tubes ($\delta \ge 0$, $\mathrm{dirSine}(v_1, v_2) > 0$) has metric diameter at most
$4\delta / \mathrm{dirSine}(v_1, v_2)$. -/
theorem diam_le_of_subset_inter_closedTube {v₁ v₂ : E} (hv₁ : ‖v₁‖ = 1) (hv₂ : ‖v₂‖ = 1)
    {δ : ℝ} (hδ : 0 ≤ δ) {p₁ p₂ : E} (hsin : 0 < dirSine v₁ v₂) {Q : Set E}
    (hQ : Q ⊆ closedTube δ p₁ v₁ ∩ closedTube δ p₂ v₂) :
    Metric.diam Q ≤ 4 * δ / dirSine v₁ v₂ :=
  (Metric.diam_mono hQ (isBounded_inter_closedTube hv₁ hv₂ hδ p₁ p₂ hsin)).trans
    (diam_inter_closedTube_le hv₁ hv₂ hδ p₁ p₂ hsin)

/-- **Transverse Katz–Tao tube intersection bound (nonempty form).** If $\delta > 0$, unit vectors
$v_1, v_2$ satisfy $\mathrm{dirSine}(v_1, v_2) > 0$, and a nonempty Katz–Tao
$(\delta, s, C_{\mathrm{F}})$-set $Q$ is contained in
$T_\delta(p_1, v_1) \cap T_\delta(p_2, v_2)$, then
$\# Q \le C_{\mathrm{F}} (4 / \mathrm{dirSine}(v_1, v_2))^s$. -/
theorem ncard_le_of_isKatzTaoSet_subset_inter_closedTube_of_nonempty {v₁ v₂ : E}
    (hv₁ : ‖v₁‖ = 1) (hv₂ : ‖v₂‖ = 1) {δ s C_F : ℝ} (hδ : 0 < δ) {p₁ p₂ : E}
    (hsin : 0 < dirSine v₁ v₂) {Q : Set E}
    (hQ_sub : Q ⊆ closedTube δ p₁ v₁ ∩ closedTube δ p₂ v₂)
    (hQ_kt : IsKatzTaoSet δ s C_F Q) (hne : Q.Nonempty) :
    (Q.ncard : ℝ) ≤ C_F * (4 / dirSine v₁ v₂) ^ s := by
  obtain ⟨x₀, hx₀⟩ := hne
  set r : ℝ := 4 * δ / dirSine v₁ v₂
  have hr : δ ≤ r := by rw [le_div_iff₀ hsin]; nlinarith [dirSine_le_one v₁ v₂]
  have hQ_eq : Q ∩ Metric.closedBall x₀ r = Q := by
    refine inter_eq_left.mpr fun y hy ↦ Metric.mem_closedBall.mpr ?_
    rw [le_div_iff₀ hsin, mul_comm]
    exact dirSine_mul_dist_le_four_mul hv₁ hv₂ hδ.le (hQ_sub hy).1 (hQ_sub hx₀).1
      (hQ_sub hy).2 (hQ_sub hx₀).2
  have hratio : r / δ = 4 / dirSine v₁ v₂ := by
    have hδ_ne : δ ≠ 0 := hδ.ne'
    dsimp [r]; field_simp
  have hb := hQ_kt.ncard_inter_closedBall_le x₀ hr
  rwa [hQ_eq, hratio] at hb

/-- **Transverse Katz–Tao tube intersection bound.** If $\delta > 0$, $C_{\mathrm{F}} \ge 0$, unit
vectors $v_1, v_2$ satisfy $\mathrm{dirSine}(v_1, v_2) > 0$, and a Katz–Tao
$(\delta, s, C_{\mathrm{F}})$-set $Q$ is contained in
$T_\delta(p_1, v_1) \cap T_\delta(p_2, v_2)$, then
$\# Q \le C_{\mathrm{F}} (4 / \mathrm{dirSine}(v_1, v_2))^s$. -/
theorem ncard_le_of_isKatzTaoSet_subset_inter_closedTube {v₁ v₂ : E}
    (hv₁ : ‖v₁‖ = 1) (hv₂ : ‖v₂‖ = 1) {δ s C_F : ℝ} (hδ : 0 < δ) (hC : 0 ≤ C_F)
    {p₁ p₂ : E} (hsin : 0 < dirSine v₁ v₂) {Q : Set E}
    (hQ_sub : Q ⊆ closedTube δ p₁ v₁ ∩ closedTube δ p₂ v₂)
    (hQ_kt : IsKatzTaoSet δ s C_F Q) :
    (Q.ncard : ℝ) ≤ C_F * (4 / dirSine v₁ v₂) ^ s := by
  by_cases hne : Q.Nonempty
  · exact ncard_le_of_isKatzTaoSet_subset_inter_closedTube_of_nonempty hv₁ hv₂ hδ hsin hQ_sub
      hQ_kt hne
  · rw [not_nonempty_iff_eq_empty.mp hne, ncard_empty, Nat.cast_zero]
    exact mul_nonneg hC (Real.rpow_nonneg (div_nonneg (by positivity) hsin.le) s)

/-- **Pairwise transverse Katz–Tao shading intersection bound.** If $\delta > 0$,
$C_{\mathrm{F}} \ge 0$, unit vectors $v_1, v_2$ satisfy $\mathrm{dirSine}(v_1, v_2) > 0$,
$S_1 \subseteq T_\delta(p_1, v_1)$ is a Katz–Tao $(\delta, s, C_{\mathrm{F}})$-set, and
$S_2 \subseteq T_\delta(p_2, v_2)$, then
$\#(S_1 \cap S_2) \le C_{\mathrm{F}} (4 / \mathrm{dirSine}(v_1, v_2))^s$. -/
theorem ncard_inter_le_of_isKatzTaoSet_closedTube {v₁ v₂ : E}
    (hv₁ : ‖v₁‖ = 1) (hv₂ : ‖v₂‖ = 1) {δ s C_F : ℝ} (hδ : 0 < δ) (hC : 0 ≤ C_F)
    {p₁ p₂ : E} (hsin : 0 < dirSine v₁ v₂) {S₁ S₂ : Set E}
    (hS₁ : S₁ ⊆ closedTube δ p₁ v₁) (hS₂ : S₂ ⊆ closedTube δ p₂ v₂)
    (hS₁_kt : IsKatzTaoSet δ s C_F S₁) :
    ((S₁ ∩ S₂).ncard : ℝ) ≤ C_F * (4 / dirSine v₁ v₂) ^ s :=
  ncard_le_of_isKatzTaoSet_subset_inter_closedTube hv₁ hv₂ hδ hC hsin
    (inter_subset_inter hS₁ hS₂) (hS₁_kt.mono_subset inter_subset_left)

end CordobaL2

/-! ### Non-vacuity and failure without the two-ends hypothesis -/

section Witnesses

private lemma norm_sq_add_smul_of_ortho {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {e₀ e₁ : E} (he₀ : ‖e₀‖ = 1) (he₁ : ‖e₁‖ = 1)
    (horth : ⟪e₀, e₁⟫_ℝ = 0) (a b : ℝ) :
    ‖a • e₀ + b • e₁‖ ^ 2 = a ^ 2 + b ^ 2 := by
  rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    he₀, he₁, mul_one, mul_one, sq_abs, sq_abs, real_inner_smul_left, real_inner_smul_right,
    horth]
  ring

private lemma planar_semicircle_unit_and_dist {N : ℕ} (hN : 0 < N) :
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
    let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 (1 : ℝ)
    let v : ℕ → EuclideanSpace ℝ (Fin 2) := fun k ↦
      Real.cos (Real.pi * (k : ℝ) / (N : ℝ)) • e₀ + Real.sin (Real.pi * (k : ℝ) / (N : ℝ)) • e₁
    (∀ k : ℕ, ‖v k‖ = 1) ∧
      (∀ j ∈ Finset.range N, ∀ k ∈ Finset.range N, j ≠ k →
        Real.sin (Real.pi / (2 * (N : ℝ))) < dist (v j) (v k)) := by
  intro e₀ e₁ v
  have horth := EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 2)
  have he₀ : ‖e₀‖ = 1 := horth.1 0
  have he₁ : ‖e₁‖ = 1 := horth.1 1
  have he₀₁ : ⟪e₀, e₁⟫_ℝ = 0 := horth.2 (by decide)
  have hN_pos : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  let θ₀ : ℝ := Real.pi / (2 * (N : ℝ))
  have hθ₀_pos : 0 < θ₀ := div_pos Real.pi_pos (by positivity)
  have hθ₀_lt_pi : θ₀ < Real.pi := by
    dsimp [θ₀]; rw [div_lt_iff₀ (by positivity)]
    have h1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    nlinarith [Real.pi_pos]
  have hδ_pos : 0 < Real.sin θ₀ := Real.sin_pos_of_pos_of_lt_pi hθ₀_pos hθ₀_lt_pi
  refine ⟨fun k ↦ ?_, fun j hj k hk hjk ↦ ?_⟩
  · have hsq : ‖v k‖ ^ 2 = 1 :=
      (norm_sq_add_smul_of_ortho he₀ he₁ he₀₁ _ _).trans (Real.cos_sq_add_sin_sq _)
    nlinarith [norm_nonneg (v k)]
  · set α : ℝ := Real.pi * (j : ℝ) / (N : ℝ)
    set β : ℝ := Real.pi * (k : ℝ) / (N : ℝ)
    set γ : ℝ := |(j : ℝ) - (k : ℝ)| * θ₀
    have hγ_ge : θ₀ ≤ γ := by
      have h1 : (1 : ℝ) ≤ |(j : ℝ) - (k : ℝ)| := by
        rcases lt_or_gt_of_ne hjk with hlt | hgt
        · have hle : (j : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
          rw [abs_of_neg (by linarith)]; linarith
        · have hle : (k : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
          rw [abs_of_pos (by linarith)]; linarith
      simpa only [γ, one_mul] using mul_le_mul_of_nonneg_right h1 hθ₀_pos.le
    have hγ_le : γ ≤ Real.pi / 2 := by
      have hjN : (j : ℝ) < (N : ℝ) := by exact_mod_cast Finset.mem_range.mp hj
      have hkN : (k : ℝ) < (N : ℝ) := by exact_mod_cast Finset.mem_range.mp hk
      have habs : |(j : ℝ) - (k : ℝ)| ≤ (N : ℝ) :=
        abs_le.mpr ⟨by linarith [Nat.cast_nonneg (α := ℝ) j],
          by linarith [Nat.cast_nonneg (α := ℝ) k]⟩
      calc γ ≤ (N : ℝ) * θ₀ := mul_le_mul_of_nonneg_right habs hθ₀_pos.le
        _ = Real.pi / 2 := by dsimp [θ₀]; have := hN_pos.ne'; field_simp
    have hsin_γ : Real.sin θ₀ ≤ Real.sin γ :=
      Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) hγ_le hγ_ge
    have hsub_eq :
        v j - v k = (Real.cos α - Real.cos β) • e₀ + (Real.sin α - Real.sin β) • e₁ := by
      dsimp [v]; rw [sub_smul, sub_smul]; abel
    have hcos_2γ : Real.cos (α - β) = 1 - 2 * Real.sin γ ^ 2 := by
      have hab : |α - β| = 2 * γ := by
        have hdiff : α - β = ((j : ℝ) - (k : ℝ)) * (Real.pi / (N : ℝ)) := by dsimp [α, β]; ring
        rw [hdiff, abs_mul, abs_of_pos (div_pos Real.pi_pos hN_pos)]; dsimp [γ, θ₀]; ring
      rw [← Real.cos_abs (α - β), hab, Real.cos_two_mul]
      linear_combination 2 * Real.cos_sq_add_sin_sq γ
    have hnorm_sq : dist (v j) (v k) ^ 2 = (2 * Real.sin γ) ^ 2 := by
      rw [dist_eq_norm, hsub_eq, norm_sq_add_smul_of_ortho he₀ he₁ he₀₁]
      have htrig : (Real.cos α - Real.cos β) ^ 2 + (Real.sin α - Real.sin β) ^ 2 =
          2 - 2 * Real.cos (α - β) := by
        rw [Real.cos_sub]
        linear_combination (Real.cos_sq_add_sin_sq α) + (Real.cos_sq_add_sin_sq β)
      rw [htrig, hcos_2γ]; ring
    have hdist_eq : dist (v j) (v k) = 2 * Real.sin γ := by
      nlinarith [(dist_nonneg : 0 ≤ dist (v j) (v k)), hδ_pos.le.trans hsin_γ]
    linarith

/-- **Nontrivial planar two-ends Furstenberg configuration.** In `EuclideanSpace ℝ (Fin 2)` with
$\delta = 1 / 16$, $\rho = 1 / 2$, $\eta = 1 / 2$, and $M = 2$, the orthogonal two-tube
configuration $S_0 = \{0, 2 e_0\}$, $S_1 = \{0, 2 e_1\}$, $P = S_0 \cup S_1$ over
`I = Finset.univ : Finset (Fin 2)` satisfies all hypotheses of
`Metric.twoEnds_furstenberg_euclidean_bound` with $(\# I) M = 4 > 0$. -/
theorem exists_planar_twoEnds_furstenberg_configuration :
    ∃ (P : Set (EuclideanSpace ℝ (Fin 2))) (I : Finset (Fin 2)) (δ : ℝ≥0) (ρ η M : ℝ)
      (v p : Fin 2 → EuclideanSpace ℝ (Fin 2)) (S : Fin 2 → Set (EuclideanSpace ℝ (Fin 2))),
      P.Finite ∧ δ ≠ 0 ∧ 4 * √2 * (δ : ℝ) ≤ ρ ∧ 0 ≤ η ∧ η < 1 ∧ 0 ≤ M ∧
      (∀ i ∈ I, ‖v i‖ = 1) ∧ (∀ i ∈ I, S i ⊆ P ∩ closedTube δ (p i) (v i)) ∧
      (∀ i ∈ I, IsTwoEndsSet ρ η (S i)) ∧ (∀ i ∈ I, M ≤ ((S i).ncard : ℝ)) ∧
      (∀ x ∈ P, Set.InjOn v (tubeBush I S x)) ∧
      (∀ x ∈ P, Metric.IsSeparated δ (v '' tubeBush I S x)) ∧ (I.card : ℝ) * M = 4 := by
  let v : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun i ↦ EuclideanSpace.single i (1 : ℝ)
  let p : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun _ ↦ 0
  let S : Fin 2 → Set (EuclideanSpace ℝ (Fin 2)) := fun i ↦ {0, (2 : ℝ) • v i}
  let P : Set (EuclideanSpace ℝ (Fin 2)) := S 0 ∪ S 1
  let I : Finset (Fin 2) := Finset.univ
  let δ : ℝ≥0 := 1 / 16
  have horth := EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 2)
  have hv_norm : ∀ i : Fin 2, ‖v i‖ = 1 := fun i ↦ horth.1 i
  have hS_fin : ∀ i : Fin 2, (S i).Finite := fun i ↦ (finite_singleton _).insert 0
  have h0_ne : ∀ i : Fin 2, (0 : EuclideanSpace ℝ (Fin 2)) ≠ (2 : ℝ) • v i := fun i h ↦ by
    have hn : ‖(0 : EuclideanSpace ℝ (Fin 2))‖ = ‖(2 : ℝ) • v i‖ := congrArg norm h
    rw [norm_zero, norm_smul, Real.norm_eq_abs, hv_norm i] at hn; norm_num at hn
  have hS_ncard : ∀ i : Fin 2, (S i).ncard = 2 := fun i ↦ ncard_pair (h0_ne i)
  have hv_inj : Function.Injective v := fun i j hij ↦ by
    by_contra hne
    have h1 : ⟪v i, v j⟫_ℝ = 0 := horth.2 hne
    rw [hij, real_inner_self_eq_norm_sq, hv_norm j] at h1; norm_num at h1
  refine ⟨P, I, δ, 1 / 2, 1 / 2, 2, v, p, S, (hS_fin 0).union (hS_fin 1), by norm_num, ?_,
    by norm_num, by norm_num, by norm_num, fun i _ ↦ hv_norm i, ?_, ?_, ?_,
    fun _ _ ↦ hv_inj.injOn, ?_, ?_⟩
  · have hsqrt : √2 ≤ 2 := by nlinarith [Real.sq_sqrt zero_le_two, Real.sqrt_nonneg 2]
    change 4 * √2 * (1 / 16 : ℝ) ≤ 1 / 2; linarith
  · intro i _
    refine subset_inter (by fin_cases i; exacts [subset_union_left, subset_union_right]) ?_
    refine Subset.trans ?_ (self_subset_closedTube (p i) (v i))
    rintro y (rfl | rfl) <;> rw [mem_lineThrough_iff]
    · exact ⟨0, by simp [p]⟩
    · exact ⟨2, by simp [p]⟩
  · intro i _
    refine isTwoEndsSet_iff.mpr ⟨hS_fin i, insert_nonempty _ _, fun z ↦ ?_⟩
    rw [hS_ncard i]
    have hsub : (S i ∩ Metric.closedBall z (1 / 2)) ⊆ {0} ∨
        (S i ∩ Metric.closedBall z (1 / 2)) ⊆ {(2 : ℝ) • v i} := by
      by_cases h0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ Metric.closedBall z (1 / 2)
      · left
        rintro y ⟨rfl | rfl, hyB⟩
        · rfl
        · exfalso
          rw [Metric.mem_closedBall] at h0 hyB
          have htri := dist_triangle_right ((2 : ℝ) • v i) 0 z
          have hd2 : dist ((2 : ℝ) • v i) 0 = 2 := by
            rw [dist_zero_right, norm_smul, Real.norm_eq_abs, hv_norm i]; norm_num
          linarith
      · right; rintro y ⟨rfl | rfl, hyB⟩; exacts [(h0 hyB).elim, rfl]
    have hle1 : (S i ∩ Metric.closedBall z (1 / 2)).ncard ≤ 1 :=
      hsub.elim (fun h ↦ (ncard_le_ncard h (finite_singleton _)).trans_eq (ncard_singleton _))
        (fun h ↦ (ncard_le_ncard h (finite_singleton _)).trans_eq (ncard_singleton _))
    have hle1' : ((S i ∩ Metric.closedBall z (1 / 2)).ncard : ℝ) ≤ 1 := by exact_mod_cast hle1
    linarith
  · intro i _; rw [hS_ncard i]; norm_num
  · rintro x _ _ ⟨i, _, rfl⟩ _ ⟨j, _, rfl⟩ hne
    have hij : i ≠ j := fun h ↦ hne (congrArg v h)
    have hdist_sq : dist (v i) (v j) ^ 2 = 2 := by
      rw [dist_eq_norm, norm_sub_sq_real, hv_norm i, hv_norm j, horth.2 hij]; ring
    have hdist_gt : (δ : ℝ) < dist (v i) (v j) := by
      change (1 / 16 : ℝ) < dist (v i) (v j)
      nlinarith [(dist_nonneg : 0 ≤ dist (v i) (v j))]
    rwa [edist_nndist, ENNReal.coe_lt_coe, ← NNReal.coe_lt_coe, coe_nndist]
  · simp [I]; norm_num

/-- **Failure of the two-ends Furstenberg bound without the two-ends hypothesis (parametric form).**
For every integer $N > 68$, setting $\delta = \sin(\pi / (2 N))$, $\rho = 1 / 2$, $\eta = 1 / 2$,
$M = 2$, $P = \{0, (\delta / 2) e_0\} \subseteq \mathbb{R}^2$, $p_k = 0$,
$v_k = \cos(\pi k / N) e_0 + \sin(\pi k / N) e_1$, and $S_k = P$ for $k \in \{0, \dots, N - 1\}$
satisfies all remaining hypotheses of `Metric.twoEnds_furstenberg_master_bound` and
`Metric.twoEnds_furstenberg_euclidean_bound` with $\Delta = 2(1 + 8 / \rho) = 34$, yet
$(1 - \eta) (\# I) M^2 = 2 N > 136 = \Delta (\# P)^2$. -/
theorem counterexample_without_twoEnds_of_lt {N : ℕ} (hN : 68 < N) :
    ∃ (P : Set (EuclideanSpace ℝ (Fin 2))) (δ : ℝ≥0)
      (v p : ℕ → EuclideanSpace ℝ (Fin 2)) (S : ℕ → Set (EuclideanSpace ℝ (Fin 2))),
      P.Finite ∧ δ ≠ 0 ∧ 4 * √2 * (δ : ℝ) ≤ (1 / 2 : ℝ) ∧
      (∀ k ∈ Finset.range N, ‖v k‖ = 1) ∧
      (∀ k ∈ Finset.range N, S k ⊆ P ∩ closedTube δ (p k) (v k)) ∧
      (∀ k ∈ Finset.range N, (2 : ℝ) ≤ ((S k).ncard : ℝ)) ∧
      (∀ x ∈ P, Set.InjOn v (tubeBush (Finset.range N) S x)) ∧
      (∀ x ∈ P, Metric.IsSeparated δ (v '' tubeBush (Finset.range N) S x)) ∧
      (∀ x ∈ P, ∀ u : EuclideanSpace ℝ (Fin 2), ‖u‖ = 1 →
        ({k : ℕ | k ∈ tubeBush (Finset.range N) S x ∧
          dirSine u (v k) ≤ 2 * (δ : ℝ) / (1 / 2 : ℝ)}.ncard : ℝ) ≤
          2 * (1 + 8 / (1 / 2 : ℝ)) ^ (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) - 1)) ∧
      2 * (1 + 8 / (1 / 2 : ℝ)) ^ (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) - 1) *
        (P.ncard : ℝ) ^ 2 <
        (1 - (1 / 2 : ℝ)) * ((Finset.range N).card : ℝ) * (2 : ℝ) ^ 2 := by
  have hN0 : 0 < N := by omega
  have hN_real : (68 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hN_pos : 0 < (N : ℝ) := by linarith
  let θ₀ : ℝ := Real.pi / (2 * (N : ℝ))
  have hθ₀_pos : 0 < θ₀ := div_pos Real.pi_pos (by positivity)
  have hθ₀_lt_pi : θ₀ < Real.pi := by
    dsimp [θ₀]; rw [div_lt_iff₀ (by positivity)]; nlinarith [Real.pi_pos]
  have hsin_pos : 0 < Real.sin θ₀ := Real.sin_pos_of_pos_of_lt_pi hθ₀_pos hθ₀_lt_pi
  let δ : ℝ≥0 := ⟨Real.sin θ₀, hsin_pos.le⟩
  have hδ_pos : 0 < (δ : ℝ) := hsin_pos
  have hδ_ne : δ ≠ 0 := NNReal.coe_ne_zero.mp hδ_pos.ne'
  have hδ_bound : 4 * √2 * (δ : ℝ) ≤ 1 / 2 := by
    have hsin_le : (δ : ℝ) ≤ θ₀ := Real.sin_le hθ₀_pos.le
    have hsqrt_le : √2 ≤ 2 := by nlinarith [Real.sq_sqrt zero_le_two, Real.sqrt_nonneg 2]
    have hθ₀_le : θ₀ ≤ 2 / (N : ℝ) := by
      dsimp [θ₀]; rw [div_le_div_iff₀ (by positivity) hN_pos]; nlinarith [Real.pi_le_four]
    have h2N : 2 / (N : ℝ) ≤ 1 / 16 := by
      rw [div_le_div_iff₀ hN_pos (by positivity)]; linarith
    nlinarith [Real.sqrt_nonneg 2, hδ_pos.le, hsin_le.trans (hθ₀_le.trans h2N)]
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 (1 : ℝ)
  have he₀ : ‖e₀‖ = 1 := (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 2)).1 0
  let x₁ : EuclideanSpace ℝ (Fin 2) := ((δ : ℝ) / 2) • e₀
  let P : Set (EuclideanSpace ℝ (Fin 2)) := {0, x₁}
  have h0_ne_x₁ : (0 : EuclideanSpace ℝ (Fin 2)) ≠ x₁ := fun h ↦ by
    have hn : ‖(0 : EuclideanSpace ℝ (Fin 2))‖ = ‖x₁‖ := congrArg norm h
    rw [norm_zero, norm_smul, Real.norm_eq_abs, abs_of_pos (half_pos hδ_pos), he₀, mul_one] at hn
    linarith
  have hP_ncard : P.ncard = 2 := ncard_pair h0_ne_x₁
  let v : ℕ → EuclideanSpace ℝ (Fin 2) := fun k ↦
    Real.cos (Real.pi * (k : ℝ) / (N : ℝ)) • e₀ + Real.sin (Real.pi * (k : ℝ) / (N : ℝ)) • e₁
  let p : ℕ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ 0
  let S : ℕ → Set (EuclideanSpace ℝ (Fin 2)) := fun _ ↦ P
  let I : Finset ℕ := Finset.range N
  obtain ⟨hv_norm, hv_dist⟩ := planar_semicircle_unit_and_dist hN0
  have hv_inj : Set.InjOn v (I : Set ℕ) := fun j hj k hk hjk_eq ↦ by
    by_contra hne
    have hgt : (δ : ℝ) < dist (v j) (v k) := hv_dist j hj k hk hne
    rw [hjk_eq, dist_self] at hgt
    exact hδ_pos.not_gt hgt
  have hv_sep : Metric.IsSeparated δ (v '' (I : Set ℕ)) := by
    rintro _ ⟨j, hj, rfl⟩ _ ⟨k, hk, rfl⟩ hne
    rw [edist_nndist, ENNReal.coe_lt_coe, ← NNReal.coe_lt_coe, coe_nndist]
    exact hv_dist j hj k hk fun h ↦ hne (congrArg v h)
  refine ⟨P, δ, v, p, S, (finite_singleton x₁).insert 0, hδ_ne, hδ_bound, fun k _ ↦ hv_norm k,
    ?_, ?_, fun x _ ↦ hv_inj.mono (tubeBush_subset I S x),
    fun x _ ↦ hv_sep.subset (image_mono (tubeBush_subset I S x)),
    fun x _ _ hu ↦ bush_cone_cap_ncard_le hδ_ne hδ_bound (fun k _ ↦ hv_norm k)
      (hv_inj.mono (tubeBush_subset I S x))
      (hv_sep.subset (image_mono (tubeBush_subset I S x))) hu, ?_⟩
  · intro k _
    refine subset_inter Subset.rfl fun y hy ↦ ?_
    rw [mem_closedTube_iff_norm_orthReject_le (hv_norm k) hδ_pos.le]
    rcases hy with rfl | rfl
    · simp [p]
    · refine (norm_orthReject_le (hv_norm k) (x₁ - p k)).trans ?_
      simp only [x₁, p, sub_zero, norm_smul, Real.norm_eq_abs,
        abs_of_pos (half_pos hδ_pos), he₀, mul_one]
      linarith
  · intro _ _; rw [hP_ncard]; norm_num
  · rw [finrank_euclideanSpace_fin, hP_ncard, Finset.card_range]; norm_num; linarith

/-- **Existential planar counterexample without the two-ends hypothesis.** Specializing
`Metric.counterexample_without_twoEnds_of_lt` at $N = 69$ yields a finite planar tube-shading
configuration satisfying all hypotheses of `Metric.twoEnds_furstenberg_master_bound` and
`Metric.twoEnds_furstenberg_euclidean_bound` except `Metric.IsTwoEndsSet`, for which the
two-ends Furstenberg inequality fails strictly ($138 > 136$). -/
theorem exists_counterexample_without_twoEnds :
    ∃ (N : ℕ) (P : Set (EuclideanSpace ℝ (Fin 2))) (δ : ℝ≥0)
      (v p : ℕ → EuclideanSpace ℝ (Fin 2)) (S : ℕ → Set (EuclideanSpace ℝ (Fin 2))),
      P.Finite ∧ δ ≠ 0 ∧ 4 * √2 * (δ : ℝ) ≤ (1 / 2 : ℝ) ∧
      (∀ k ∈ Finset.range N, ‖v k‖ = 1) ∧
      (∀ k ∈ Finset.range N, S k ⊆ P ∩ closedTube δ (p k) (v k)) ∧
      (∀ k ∈ Finset.range N, (2 : ℝ) ≤ ((S k).ncard : ℝ)) ∧
      (∀ x ∈ P, Set.InjOn v (tubeBush (Finset.range N) S x)) ∧
      (∀ x ∈ P, Metric.IsSeparated δ (v '' tubeBush (Finset.range N) S x)) ∧
      (∀ x ∈ P, ∀ u : EuclideanSpace ℝ (Fin 2), ‖u‖ = 1 →
        ({k : ℕ | k ∈ tubeBush (Finset.range N) S x ∧
          dirSine u (v k) ≤ 2 * (δ : ℝ) / (1 / 2 : ℝ)}.ncard : ℝ) ≤
          2 * (1 + 8 / (1 / 2 : ℝ)) ^ (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) - 1)) ∧
      2 * (1 + 8 / (1 / 2 : ℝ)) ^ (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) - 1) *
        (P.ncard : ℝ) ^ 2 <
        (1 - (1 / 2 : ℝ)) * ((Finset.range N).card : ℝ) * (2 : ℝ) ^ 2 :=
  ⟨69, counterexample_without_twoEnds_of_lt (by omega)⟩

end Witnesses

end Metric
