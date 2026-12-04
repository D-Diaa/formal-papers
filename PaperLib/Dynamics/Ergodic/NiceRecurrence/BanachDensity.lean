module

public import PaperLib.Dynamics.LatticeDensity.BanachDensity
public import PaperLib.Dynamics.Ergodic.NiceRecurrence.Basic

import PaperLib.Dynamics.LatticeDensity.ShiftSpace
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Upper Banach Density on `ℕ`, Intersective Sets, and Furstenberg Correspondence

This module develops finite-interval density (`PaperLib.Dynamics.intervalDensity`),
one-dimensional upper Banach density (`PaperLib.Dynamics.upperBanachDensity`) on `Set ℕ`, its
exact identification with the one-dimensional symmetric-cube upper Banach density
`Dynamics.upperBanachDensityZN` on `Fin 1 → ℤ`, Furstenberg's correspondence principle on `ℕ`,
and the equivalence between combinatorial intersective sets
(`PaperLib.Dynamics.IsIntersectiveSet`) and sets of measurable recurrence
(`PaperLib.MeasureTheory.IsRecurrenceSet`):

1. **Finite-interval and upper Banach densities on `ℕ`**: `PaperLib.Dynamics.intervalDensity` and
   `PaperLib.Dynamics.upperBanachDensity` with unit-interval bounds, monotonicity, limit of maximal
   block densities (`PaperLib.Dynamics.tendsto_sSup_intervalDensity`), comparison with
   `Dynamics.upperNaturalDensity`, shift and finite-perturbation invariance, Fekete sequential
   positivity characterization, and exact density `1 / m` on homogeneous positive multiples
   `{n : ℕ | 1 ≤ n ∧ m ∣ n}`.
2. **One-dimensional `ℤ`-cube bridge and Furstenberg correspondence**:
   `PaperLib.Dynamics.natSetToZ1`, `PaperLib.Dynamics.upperBanachDensity_eq_upperBanachDensityZN`,
   and `PaperLib.Dynamics.furstenberg_correspondence_banach`.
3. **Combinatorial intersective sets and dynamical equivalence**:
   `PaperLib.Dynamics.IsIntersectiveSet`,
   `PaperLib.Dynamics.isIntersectiveSet_iff_isRecurrenceSet`, partition regularity, and positive
   and negative witnesses (`Set.Ioi 0` and `{n : ℕ | Odd n}`).

## Main definitions

- `PaperLib.Dynamics.intervalDensity`: finite-interval density on $[M, M + L)$.
- `PaperLib.Dynamics.upperBanachDensity`: one-dimensional upper Banach density on `Set ℕ`.
- `PaperLib.Dynamics.natSetToZ1`: canonical embedding of `Set ℕ` into `Set (Fin 1 → ℤ)`.
- `PaperLib.Dynamics.IsIntersectiveSet`: combinatorial intersective sets in `ℕ`.

## Main results

- `PaperLib.Dynamics.tendsto_sSup_intervalDensity`,
  `PaperLib.Dynamics.upperNaturalDensity_le_upperBanachDensity`,
  `PaperLib.Dynamics.upperBanachDensity_diff_finite`,
  `PaperLib.Dynamics.upperBanachDensity_union_finite`,
  `PaperLib.Dynamics.upperBanachDensity_preimage_add_right`,
  `PaperLib.Dynamics.upperBanachDensity_image_add_left`,
  `PaperLib.Dynamics.upperBanachDensity_pos_iff`,
  `PaperLib.Dynamics.upperBanachDensity_posMultiples`.
- `PaperLib.Dynamics.upperBanachDensity_eq_upperBanachDensityZN`,
  `PaperLib.Dynamics.furstenberg_correspondence_banach`.
- `PaperLib.Dynamics.isIntersectiveSet_iff_isRecurrenceSet`,
  `PaperLib.Dynamics.IsIntersectiveSet.or_of_union`,
  `PaperLib.Dynamics.IsIntersectiveSet.exists_of_iUnion_eq`,
  `PaperLib.Dynamics.isIntersectiveSet_Ioi_zero`,
  `PaperLib.Dynamics.not_isIntersectiveSet_setOf_odd`,
  `PaperLib.MeasureTheory.IsNiceRecurrence.isIntersectiveSet`.

## References

- H. Furstenberg, *Ergodic behavior of diagonal measures and a theorem of Szemerédi on arithmetic
  progressions*, J. Anal. Math. **31** (1977), 204–256, doi:10.1007/bf02813304.
- H. Furstenberg, *Recurrence in Ergodic Theory and Combinatorial Number Theory*, Princeton
  University Press, 1981, doi:10.1515/9781400855162.
- V. Bergelson, *Sets of recurrence of $\mathbb{Z}^m$-actions and properties of sets of differences
  in $\mathbb{Z}^m$*, J. London Math. Soc. (2) **31** (1985), 295–304,
  doi:10.1112/jlms/s2-31.2.295.
- R. Jin, *Nonstandard methods for upper Banach density problems*, J. Number Theory **91** (2001),
  20–38, doi:10.1006/jnth.2001.2671.
- G. Grekos, V. Toma, and J. Tomanová, *A note on uniform or Banach density*, Ann. Math. Blaise
  Pascal **17** (2010), 153–163, doi:10.5802/ambp.280.
- M. Einsiedler and T. Ward, *Ergodic Theory*, Springer London, 2011,
  doi:10.1007/978-0-85729-021-2.
- A. Fish and S. Skinner, *An inverse of Furstenberg's correspondence principle and applications to
  nice recurrence*, Discrete Contin. Dyn. Syst. **45** (2025), 4238–4248,
  doi:10.3934/dcds.2025055.
-/

public section

open _root_.Dynamics Filter MeasureTheory Set
open scoped ENNReal Pointwise Topology

namespace PaperLib.Dynamics

section IntervalDensity

/-- The finite-interval density of $A \subseteq \mathbb{N}$ on the half-open interval
$[M, M + L) = \{n \in \mathbb{N} \mid M \le n < M + L\}$, defined as
$\#(A \cap [M, M + L)) / L$ when $L \ge 1$ and $0$ when $L = 0$. -/
@[expose] noncomputable def intervalDensity (A : Set ℕ) (M L : ℕ) : ℝ :=
  if L = 0 then 0 else ((A ∩ Set.Ico M (M + L)).ncard : ℝ) / (L : ℝ)

/-- Definitional equation for `PaperLib.Dynamics.intervalDensity`. -/
theorem intervalDensity_def (A : Set ℕ) (M L : ℕ) :
    intervalDensity A M L =
      if L = 0 then 0 else ((A ∩ Set.Ico M (M + L)).ncard : ℝ) / (L : ℝ) :=
  rfl

/-- At length $L = 0$, `PaperLib.Dynamics.intervalDensity` vanishes by convention. -/
@[simp, grind =]
theorem intervalDensity_zero (A : Set ℕ) (M : ℕ) : intervalDensity A M 0 = 0 := by
  simp [intervalDensity_def]

/-- For positive length $L > 0$, `PaperLib.Dynamics.intervalDensity A M L` equals
`((A ∩ Set.Ico M (M + L)).ncard : ℝ) / (L : ℝ)`. -/
theorem intervalDensity_of_pos (A : Set ℕ) (M : ℕ) {L : ℕ} (hL : 0 < L) :
    intervalDensity A M L = ((A ∩ Set.Ico M (M + L)).ncard : ℝ) / (L : ℝ) := by
  simp [intervalDensity_def, hL.ne']

private lemma ncard_Ico_add (M L : ℕ) : (Set.Ico M (M + L)).ncard = L := by
  rw [← Finset.coe_Ico, Set.ncard_coe_finset, Nat.card_Ico]; omega

private lemma ncard_inter_Ico_le (A : Set ℕ) (M L : ℕ) :
    (A ∩ Set.Ico M (M + L)).ncard ≤ L :=
  (Set.ncard_le_ncard Set.inter_subset_right (Set.finite_Ico M (M + L))).trans
    (ncard_Ico_add M L).le

/-- Finite-interval density is nonnegative for all $A \subseteq \mathbb{N}$ and
$M, L \in \mathbb{N}$. -/
theorem intervalDensity_nonneg (A : Set ℕ) (M L : ℕ) : 0 ≤ intervalDensity A M L := by
  rw [intervalDensity_def]; split_ifs
  · exact le_rfl
  · positivity

/-- Finite-interval density never exceeds $1$. -/
theorem intervalDensity_le_one (A : Set ℕ) (M L : ℕ) : intervalDensity A M L ≤ 1 := by
  rcases eq_or_ne L 0 with rfl | hL
  · simp
  · have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hL)
    rw [intervalDensity_of_pos A M (Nat.pos_of_ne_zero hL), div_le_one hLpos]
    exact Nat.cast_le.mpr (ncard_inter_Ico_le A M L)

/-- Monotonicity of `PaperLib.Dynamics.intervalDensity` under set inclusion. -/
theorem intervalDensity_mono {A B : Set ℕ} (h : A ⊆ B) (M L : ℕ) :
    intervalDensity A M L ≤ intervalDensity B M L := by
  rcases eq_or_ne L 0 with rfl | hL
  · simp
  · have hpos : 0 < L := Nat.pos_of_ne_zero hL
    rw [intervalDensity_of_pos A M hpos, intervalDensity_of_pos B M hpos]
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (Set.ncard_le_ncard
      (Set.inter_subset_inter_left _ h)
      ((Set.finite_Ico M (M + L)).subset Set.inter_subset_right))) (Nat.cast_nonneg L)

/-- The empty set has finite-interval density $0$ on every interval $[M, M + L)$. -/
@[simp]
theorem intervalDensity_empty (M L : ℕ) : intervalDensity ∅ M L = 0 := by
  rw [intervalDensity_def]; split_ifs <;> simp

/-- On every positive-length interval $[M, M + L)$, `Set.univ` has density $1$. -/
theorem intervalDensity_univ (M : ℕ) {L : ℕ} (hL : 0 < L) :
    intervalDensity Set.univ M L = 1 := by
  rw [intervalDensity_of_pos Set.univ M hL, Set.univ_inter, ncard_Ico_add,
    div_self (Nat.cast_ne_zero.mpr hL.ne')]

private lemma intervalDensity_zero_left (A : Set ℕ) (L : ℕ) :
    intervalDensity A 0 L = (prefixCard A L : ℝ) / (L : ℝ) := by
  rcases eq_or_ne L 0 with rfl | hL
  · simp
  · rw [intervalDensity_of_pos A 0 (Nat.pos_of_ne_zero hL), zero_add, prefixCard_def,
      show Set.Ico 0 L = Set.Iio L by ext k; simp]

end IntervalDensity

section UpperBanachDensity

/-- The upper Banach density of a subset $A \subseteq \mathbb{N}$:
$$d^*(A) = \inf_{L \ge 1} \sup_{M \ge 0} d_{M, L}(A).$$ -/
@[expose] noncomputable def upperBanachDensity (A : Set ℕ) : ℝ :=
  sInf ((fun L : ℕ ↦ sSup (Set.range fun M : ℕ ↦ intervalDensity A M L)) '' Set.Ici 1)

/-- Definitional equation for `PaperLib.Dynamics.upperBanachDensity`. -/
theorem upperBanachDensity_def (A : Set ℕ) :
    upperBanachDensity A =
      sInf ((fun L : ℕ ↦ sSup (Set.range fun M : ℕ ↦ intervalDensity A M L)) '' Set.Ici 1) :=
  rfl

private noncomputable def maxBlockDensity (A : Set ℕ) (L : ℕ) : ℝ :=
  sSup (Set.range fun M : ℕ ↦ intervalDensity A M L)

private lemma bddAbove_range_intervalDensity (A : Set ℕ) (L : ℕ) :
    BddAbove (Set.range fun M : ℕ ↦ intervalDensity A M L) :=
  ⟨1, by rintro _ ⟨M, rfl⟩; exact intervalDensity_le_one A M L⟩

private lemma nonempty_range_intervalDensity (A : Set ℕ) (L : ℕ) :
    (Set.range fun M : ℕ ↦ intervalDensity A M L).Nonempty :=
  ⟨intervalDensity A 0 L, 0, rfl⟩

private lemma intervalDensity_le_maxBlockDensity (A : Set ℕ) (M L : ℕ) :
    intervalDensity A M L ≤ maxBlockDensity A L :=
  le_csSup (bddAbove_range_intervalDensity A L) ⟨M, rfl⟩

private lemma maxBlockDensity_nonneg (A : Set ℕ) (L : ℕ) : 0 ≤ maxBlockDensity A L :=
  (intervalDensity_nonneg A 0 L).trans (intervalDensity_le_maxBlockDensity A 0 L)

private lemma maxBlockDensity_le_one (A : Set ℕ) (L : ℕ) : maxBlockDensity A L ≤ 1 :=
  csSup_le (nonempty_range_intervalDensity A L)
    (by rintro _ ⟨M, rfl⟩; exact intervalDensity_le_one A M L)

private lemma bddBelow_image_maxBlockDensity (A : Set ℕ) :
    BddBelow (maxBlockDensity A '' Set.Ici 1) :=
  ⟨0, by rintro _ ⟨L, _, rfl⟩; exact maxBlockDensity_nonneg A L⟩

private lemma nonempty_image_maxBlockDensity (A : Set ℕ) :
    (maxBlockDensity A '' Set.Ici 1).Nonempty :=
  ⟨maxBlockDensity A 1, 1, Set.mem_Ici.mpr le_rfl, rfl⟩

private lemma upperBanachDensity_le_maxBlockDensity (A : Set ℕ) {L : ℕ} (hL : 1 ≤ L) :
    upperBanachDensity A ≤ maxBlockDensity A L :=
  csInf_le (bddBelow_image_maxBlockDensity A) ⟨L, hL, rfl⟩

private lemma le_upperBanachDensity_iff (A : Set ℕ) {c : ℝ} :
    c ≤ upperBanachDensity A ↔ ∀ L : ℕ, 1 ≤ L → c ≤ maxBlockDensity A L :=
  ⟨fun h L hL ↦ h.trans (upperBanachDensity_le_maxBlockDensity A hL),
    fun h ↦ le_csInf (nonempty_image_maxBlockDensity A)
      (by rintro _ ⟨L, hL, rfl⟩; exact h L hL)⟩

/-- Upper Banach density is nonnegative for every $A \subseteq \mathbb{N}$. -/
theorem upperBanachDensity_nonneg (A : Set ℕ) : 0 ≤ upperBanachDensity A :=
  (le_upperBanachDensity_iff A).mpr fun L _ ↦ maxBlockDensity_nonneg A L

/-- Upper Banach density is at most $1$ for every $A \subseteq \mathbb{N}$. -/
theorem upperBanachDensity_le_one (A : Set ℕ) : upperBanachDensity A ≤ 1 :=
  (upperBanachDensity_le_maxBlockDensity A le_rfl).trans (maxBlockDensity_le_one A 1)

/-- Monotonicity of `PaperLib.Dynamics.upperBanachDensity` under set inclusion. -/
theorem upperBanachDensity_mono {A B : Set ℕ} (h : A ⊆ B) :
    upperBanachDensity A ≤ upperBanachDensity B := by
  refine (le_upperBanachDensity_iff B).mpr fun L hL ↦ ?_
  refine (upperBanachDensity_le_maxBlockDensity A hL).trans ?_
  exact csSup_le (nonempty_range_intervalDensity A L) (by
    rintro _ ⟨M, rfl⟩
    exact (intervalDensity_mono h M L).trans (intervalDensity_le_maxBlockDensity B M L))

/-- The empty set has upper Banach density $0$. -/
@[simp]
theorem upperBanachDensity_empty : upperBanachDensity ∅ = 0 := by
  refine le_antisymm ?_ (upperBanachDensity_nonneg ∅)
  refine (upperBanachDensity_le_maxBlockDensity ∅ le_rfl).trans ?_
  exact csSup_le (nonempty_range_intervalDensity ∅ 1) (by rintro _ ⟨M, rfl⟩; simp)

/-- The full set $\mathbb{N}$ has upper Banach density $1$. -/
@[simp]
theorem upperBanachDensity_univ : upperBanachDensity Set.univ = 1 := by
  refine le_antisymm (upperBanachDensity_le_one Set.univ) ?_
  refine (le_upperBanachDensity_iff Set.univ).mpr fun L hL ↦ ?_
  have h1 : intervalDensity Set.univ 0 L = 1 := intervalDensity_univ 0 (by omega)
  exact h1 ▸ intervalDensity_le_maxBlockDensity Set.univ 0 L

/-- Every subset of $\mathbb{N}$ with strictly positive upper Banach density is nonempty. -/
theorem nonempty_of_upperBanachDensity_pos {A : Set ℕ} (hA : 0 < upperBanachDensity A) :
    A.Nonempty := by
  by_contra h
  simp [Set.not_nonempty_iff_eq_empty.mp h] at hA

private lemma ncard_biUnion_finset_le {ι : Type*} (s : Finset ι) (f : ι → Set ℕ) :
    (⋃ i ∈ s, f i).ncard ≤ ∑ i ∈ s, (f i).ncard := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [show (⋃ i ∈ insert a s, f i) = f a ∪ ⋃ i ∈ s, f i by ext k; simp, Finset.sum_insert ha]
    exact (Set.ncard_union_le _ _).trans (Nat.add_le_add_left ih _)

private lemma intervalDensity_le_maxBlockDensity_add (A : Set ℕ) (M₀ : ℕ) {L K : ℕ}
    (hL : 1 ≤ L) (hK : 1 ≤ K) :
    intervalDensity A M₀ K ≤ maxBlockDensity A L + (L : ℝ) / (K : ℝ) := by
  let q := K / L
  have hdiv := Nat.div_add_mod K L
  have hmod : K % L < L := Nat.mod_lt K (by omega)
  have hcover : A ∩ Set.Ico M₀ (M₀ + K) ⊆
      (⋃ j ∈ Finset.range q, (A ∩ Set.Ico (M₀ + j * L) (M₀ + j * L + L))) ∪
        Set.Ico (M₀ + q * L) (M₀ + K) := by
    intro x ⟨hxA, hxlo, hxhi⟩
    rcases lt_or_ge x (M₀ + q * L) with hlt | hge
    · left
      let j := (x - M₀) / L
      have hj_div := Nat.div_add_mod (x - M₀) L
      have hj_mod : (x - M₀) % L < L := Nat.mod_lt _ (by omega)
      rw [mul_comm L j] at hj_div
      have hj_lt : j < q := by
        by_contra hnot
        have hqle : q * L ≤ j * L := Nat.mul_le_mul_right L (Nat.le_of_not_lt hnot)
        omega
      exact Set.mem_iUnion₂.mpr ⟨j, Finset.mem_range.mpr hj_lt, hxA, by omega, by omega⟩
    · exact Or.inr ⟨hge, hxhi⟩
  have hfin_union :
      ((⋃ j ∈ Finset.range q, (A ∩ Set.Ico (M₀ + j * L) (M₀ + j * L + L))) ∪
        Set.Ico (M₀ + q * L) (M₀ + K)).Finite :=
    ((Finset.range q).finite_toSet.biUnion fun j _ ↦
      (Set.finite_Ico _ _).subset Set.inter_subset_right).union (Set.finite_Ico _ _)
  have htail_ncard : (Set.Ico (M₀ + q * L) (M₀ + K)).ncard ≤ L :=
    (Set.ncard_le_ncard (fun x hx ↦ by
      rw [Set.mem_Ico] at hx ⊢; rw [mul_comm L q] at hdiv; omega)
      (Set.finite_Ico (M₀ + q * L) (M₀ + q * L + L))).trans (ncard_Ico_add _ L).le
  have hnat : (A ∩ Set.Ico M₀ (M₀ + K)).ncard ≤
      (∑ j ∈ Finset.range q, (A ∩ Set.Ico (M₀ + j * L) (M₀ + j * L + L)).ncard) + L :=
    ((Set.ncard_le_ncard hcover hfin_union).trans (Set.ncard_union_le _ _)).trans
      (Nat.add_le_add (ncard_biUnion_finset_le _ _) htail_ncard)
  have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
  have hblock : ∀ j : ℕ, ((A ∩ Set.Ico (M₀ + j * L) (M₀ + j * L + L)).ncard : ℝ) ≤
      (L : ℝ) * maxBlockDensity A L := fun j ↦ by
    have hd := intervalDensity_le_maxBlockDensity A (M₀ + j * L) L
    rwa [intervalDensity_of_pos A _ (by omega), div_le_iff₀ hLpos,
      mul_comm (maxBlockDensity A L)] at hd
  have hcard_le : ((A ∩ Set.Ico M₀ (M₀ + K)).ncard : ℝ) ≤
      (q : ℝ) * ((L : ℝ) * maxBlockDensity A L) + (L : ℝ) := by
    calc ((A ∩ Set.Ico M₀ (M₀ + K)).ncard : ℝ)
        ≤ (∑ j ∈ Finset.range q,
            ((A ∩ Set.Ico (M₀ + j * L) (M₀ + j * L + L)).ncard : ℝ)) + (L : ℝ) := by
          exact_mod_cast hnat
      _ ≤ (∑ _j ∈ Finset.range q, ((L : ℝ) * maxBlockDensity A L)) + (L : ℝ) := by
          gcongr; exact hblock _
      _ = (q : ℝ) * ((L : ℝ) * maxBlockDensity A L) + (L : ℝ) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hqL_le : (q : ℝ) * (L : ℝ) ≤ (K : ℝ) := by
    exact_mod_cast (by rw [mul_comm]; exact Nat.mul_div_le K L : q * L ≤ K)
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
  have hnonneg : 0 ≤ maxBlockDensity A L := maxBlockDensity_nonneg A L
  rw [intervalDensity_of_pos A M₀ (by omega), div_le_iff₀ hKpos]
  calc ((A ∩ Set.Ico M₀ (M₀ + K)).ncard : ℝ)
      ≤ (K : ℝ) * maxBlockDensity A L + (L : ℝ) := by nlinarith
    _ = (maxBlockDensity A L + (L : ℝ) / (K : ℝ)) * (K : ℝ) := by
        rw [add_mul, div_mul_cancel₀ _ hKpos.ne', mul_comm]

private lemma maxBlockDensity_le_add (A : Set ℕ) {L K : ℕ} (hL : 1 ≤ L) (hK : 1 ≤ K) :
    maxBlockDensity A K ≤ maxBlockDensity A L + (L : ℝ) / (K : ℝ) :=
  csSup_le (nonempty_range_intervalDensity A K)
    (by rintro _ ⟨M, rfl⟩; exact intervalDensity_le_maxBlockDensity_add A M hL hK)

/-- Block-covering upper bound: for any lengths $L, K \ge 1$ and $M_0 \in \mathbb{N}$,
$d_{M_0, K}(A) \le \sup_{M \ge 0} d_{M, L}(A) + L / K$. -/
theorem intervalDensity_le_sSup_intervalDensity_add (A : Set ℕ) (M₀ : ℕ) {L K : ℕ}
    (hL : 1 ≤ L) (hK : 1 ≤ K) :
    intervalDensity A M₀ K ≤
      sSup (Set.range fun M : ℕ ↦ intervalDensity A M L) + (L : ℝ) / (K : ℝ) :=
  intervalDensity_le_maxBlockDensity_add A M₀ hL hK

/-- Comparison between maximal block densities: for any lengths $L, K \ge 1$,
$\sup_{M \ge 0} d_{M, K}(A) \le \sup_{M \ge 0} d_{M, L}(A) + L / K$. -/
theorem sSup_intervalDensity_le_add (A : Set ℕ) {L K : ℕ} (hL : 1 ≤ L) (hK : 1 ≤ K) :
    sSup (Set.range fun M : ℕ ↦ intervalDensity A M K) ≤
      sSup (Set.range fun M : ℕ ↦ intervalDensity A M L) + (L : ℝ) / (K : ℝ) :=
  maxBlockDensity_le_add A hL hK

private lemma tendsto_maxBlockDensity (A : Set ℕ) :
    Tendsto (maxBlockDensity A) atTop (𝓝 (upperBanachDensity A)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨_, ⟨L, hL1, rfl⟩, hL_lt⟩ := exists_lt_of_csInf_lt (nonempty_image_maxBlockDensity A)
    (by linarith : upperBanachDensity A < upperBanachDensity A + ε / 2)
  obtain ⟨K₀, hK₀⟩ := exists_nat_gt (2 * (L : ℝ) / ε)
  refine ⟨max 1 K₀, fun K hK ↦ ?_⟩
  have hK1 : 1 ≤ K := (le_max_left 1 K₀).trans hK
  have hK_ge : K₀ ≤ K := (le_max_right 1 K₀).trans hK
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
  have hdiv_lt : (L : ℝ) / (K : ℝ) < ε / 2 := by
    rw [div_lt_iff₀ hKpos]
    have h1 : 2 * (L : ℝ) < (K₀ : ℝ) * ε := (div_lt_iff₀ hε).mp hK₀
    have h2 : (K₀ : ℝ) ≤ (K : ℝ) := Nat.cast_le.mpr hK_ge
    nlinarith
  have hlo := upperBanachDensity_le_maxBlockDensity A hK1
  have hhi := maxBlockDensity_le_add A hL1 hK1
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hlo)]
  linarith

/-- By Fekete subadditivity of maximal block counts, the supremum block densities
$\sup_{M \ge 0} d_{M, L}(A)$ converge as $L \to \infty$ to
`PaperLib.Dynamics.upperBanachDensity A`. -/
theorem tendsto_sSup_intervalDensity (A : Set ℕ) :
    Tendsto (fun L : ℕ ↦ sSup (Set.range fun M : ℕ ↦ intervalDensity A M L))
      atTop (𝓝 (upperBanachDensity A)) :=
  tendsto_maxBlockDensity A

/-- Upper natural density never exceeds upper Banach density:
$\overline{d}(A) \le d^*(A)$ for every $A \subseteq \mathbb{N}$. -/
theorem upperNaturalDensity_le_upperBanachDensity (A : Set ℕ) :
    upperNaturalDensity A ≤ upperBanachDensity A := by
  refine (le_upperBanachDensity_iff A).mpr fun L hL ↦ ?_
  rw [upperNaturalDensity_eq_limsup_prefixCard]
  have herr : Tendsto (fun K : ℕ ↦ maxBlockDensity A L + (L : ℝ) / (K : ℝ))
      atTop (𝓝 (maxBlockDensity A L)) := by
    simpa only [add_zero] using (tendsto_const_nhds (x := maxBlockDensity A L)).add
      (tendsto_const_div_atTop_nhds_zero_nat (L : ℝ))
  have hev : ∀ᶠ K : ℕ in atTop,
      (prefixCard A K : ℝ) / (K : ℝ) ≤ maxBlockDensity A L + (L : ℝ) / (K : ℝ) := by
    refine (eventually_ge_atTop 1).mono fun K hK ↦ ?_
    rw [← intervalDensity_zero_left]
    exact intervalDensity_le_maxBlockDensity_add A 0 hL hK
  calc limsup (fun K : ℕ ↦ (prefixCard A K : ℝ) / (K : ℝ)) atTop
      ≤ limsup (fun K : ℕ ↦ maxBlockDensity A L + (L : ℝ) / (K : ℝ)) atTop :=
        limsup_le_limsup hev (isCoboundedUnder_prefixCard_div A) herr.isBoundedUnder_le
    _ = maxBlockDensity A L := herr.limsup_eq

/-- Every finite subset of $\mathbb{N}$ has upper Banach density $0$. -/
theorem upperBanachDensity_eq_zero_of_finite {A : Set ℕ} (hA : A.Finite) :
    upperBanachDensity A = 0 := by
  have hlim : Tendsto (maxBlockDensity A) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (tendsto_const_div_atTop_nhds_zero_nat (A.ncard : ℝ))
    refine (eventually_ge_atTop 1).mono fun L hL ↦ ?_
    rw [Real.norm_of_nonneg (maxBlockDensity_nonneg A L)]
    refine csSup_le (nonempty_range_intervalDensity A L) ?_
    rintro _ ⟨M, rfl⟩; dsimp only
    rw [intervalDensity_of_pos A M (by omega)]
    exact div_le_div_of_nonneg_right
      (Nat.cast_le.mpr (Set.ncard_le_ncard Set.inter_subset_left hA)) (Nat.cast_nonneg L)
  exact tendsto_nhds_unique (tendsto_maxBlockDensity A) hlim

/-- Removing a finite subset leaves `PaperLib.Dynamics.upperBanachDensity` unchanged. -/
theorem upperBanachDensity_diff_finite (A : Set ℕ) {F : Set ℕ} (hF : F.Finite) :
    upperBanachDensity (A \ F) = upperBanachDensity A := by
  refine le_antisymm (upperBanachDensity_mono Set.sdiff_subset) ?_
  have hbound : ∀ᶠ L : ℕ in atTop,
      maxBlockDensity A L ≤ maxBlockDensity (A \ F) L + (F.ncard : ℝ) / (L : ℝ) := by
    refine (eventually_ge_atTop 1).mono fun L hL ↦ ?_
    have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
    refine csSup_le (nonempty_range_intervalDensity A L) ?_
    rintro _ ⟨M, rfl⟩
    have hsub : A ∩ Set.Ico M (M + L) ⊆ ((A \ F) ∩ Set.Ico M (M + L)) ∪ F :=
      fun x ⟨hxA, hxI⟩ ↦ by
        by_cases hxF : x ∈ F
        · exact Or.inr hxF
        · exact Or.inl ⟨⟨hxA, hxF⟩, hxI⟩
    have hncard : (A ∩ Set.Ico M (M + L)).ncard ≤
        ((A \ F) ∩ Set.Ico M (M + L)).ncard + F.ncard :=
      (Set.ncard_le_ncard hsub
        (((Set.finite_Ico M (M + L)).subset Set.inter_subset_right).union hF)).trans
        (Set.ncard_union_le _ _)
    calc intervalDensity A M L
        = ((A ∩ Set.Ico M (M + L)).ncard : ℝ) / (L : ℝ) :=
          intervalDensity_of_pos A M (by omega)
      _ ≤ ((((A \ F) ∩ Set.Ico M (M + L)).ncard : ℝ) + (F.ncard : ℝ)) / (L : ℝ) :=
          div_le_div_of_nonneg_right (by exact_mod_cast hncard) hLpos.le
      _ = intervalDensity (A \ F) M L + (F.ncard : ℝ) / (L : ℝ) := by
          rw [add_div, ← intervalDensity_of_pos (A \ F) M (by omega)]
      _ ≤ maxBlockDensity (A \ F) L + (F.ncard : ℝ) / (L : ℝ) := by
          gcongr; exact intervalDensity_le_maxBlockDensity (A \ F) M L
  have hrhs : Tendsto (fun L : ℕ ↦ maxBlockDensity (A \ F) L + (F.ncard : ℝ) / (L : ℝ))
      atTop (𝓝 (upperBanachDensity (A \ F))) := by
    simpa only [add_zero] using (tendsto_maxBlockDensity (A \ F)).add
      (tendsto_const_div_atTop_nhds_zero_nat (F.ncard : ℝ))
  exact le_of_tendsto_of_tendsto (tendsto_maxBlockDensity A) hrhs hbound

/-- Taking the union with a finite subset leaves
`PaperLib.Dynamics.upperBanachDensity` unchanged. -/
theorem upperBanachDensity_union_finite (A : Set ℕ) {F : Set ℕ} (hF : F.Finite) :
    upperBanachDensity (A ∪ F) = upperBanachDensity A := by
  rw [← upperBanachDensity_diff_finite (A ∪ F) hF, Set.union_sdiff_right,
    upperBanachDensity_diff_finite A hF]

/-- Backward-shift invariance of `PaperLib.Dynamics.upperBanachDensity`:
$d^*(\{n \in \mathbb{N} \mid n + k \in A\}) = d^*(A)$ for every $k \in \mathbb{N}$. -/
theorem upperBanachDensity_preimage_add_right (A : Set ℕ) (k : ℕ) :
    upperBanachDensity ((· + k) ⁻¹' A) = upperBanachDensity A := by
  have hshift_eq : ∀ M L : ℕ,
      intervalDensity ((· + k) ⁻¹' A) M L = intervalDensity A (M + k) L := fun M L ↦ by
    rcases eq_or_ne L 0 with rfl | hL
    · simp
    · have hpos : 0 < L := Nat.pos_of_ne_zero hL
      rw [intervalDensity_of_pos _ M hpos, intervalDensity_of_pos _ (M + k) hpos]
      congr 2
      have himg : (· + k) '' (((· + k) ⁻¹' A) ∩ Set.Ico M (M + L)) =
          A ∩ Set.Ico (M + k) (M + k + L) := by
        ext y
        simp only [Set.mem_image, Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ico]
        refine ⟨fun ⟨x, ⟨hxA, hlo, hhi⟩, hxy⟩ ↦ ⟨hxy ▸ hxA, by omega, by omega⟩,
          fun ⟨hyA, hlo, hhi⟩ ↦ ⟨y - k, ⟨by rwa [Nat.sub_add_cancel (by omega)],
            by omega, by omega⟩, Nat.sub_add_cancel (by omega)⟩⟩
      rw [← himg, Set.ncard_image_of_injective _ (add_left_injective k)]
  refine le_antisymm ?_ ?_
  · refine (le_upperBanachDensity_iff A).mpr fun L hL ↦ ?_
    refine (upperBanachDensity_le_maxBlockDensity ((· + k) ⁻¹' A) hL).trans ?_
    refine csSup_le (nonempty_range_intervalDensity _ L) ?_
    rintro _ ⟨M, rfl⟩; dsimp only
    rw [hshift_eq]
    exact intervalDensity_le_maxBlockDensity A (M + k) L
  · have hbound : ∀ᶠ L : ℕ in atTop,
        maxBlockDensity A L ≤ maxBlockDensity ((· + k) ⁻¹' A) L + (k : ℝ) / (L : ℝ) := by
      refine (eventually_ge_atTop 1).mono fun L hL ↦ ?_
      have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
      refine csSup_le (nonempty_range_intervalDensity A L) ?_
      rintro _ ⟨M, rfl⟩; dsimp only
      rcases le_or_gt k M with hkM | hMk
      · have hM : M = (M - k) + k := (Nat.sub_add_cancel hkM).symm
        rw [hM, ← hshift_eq (M - k) L]
        exact (intervalDensity_le_maxBlockDensity _ (M - k) L).trans
          (le_add_of_nonneg_right (by positivity))
      · have hsub : A ∩ Set.Ico M (M + L) ⊆
            Set.Iio k ∪ (A ∩ Set.Ico k (k + L)) := fun x ⟨hxA, _, hxhi⟩ ↦ by
          rcases lt_or_ge x k with hxk | hkx
          · exact Or.inl hxk
          · exact Or.inr ⟨hxA, hkx, by omega⟩
        have hncard : (A ∩ Set.Ico M (M + L)).ncard ≤
            (A ∩ Set.Ico k (k + L)).ncard + k := by
          have hfin : (Set.Iio k ∪ (A ∩ Set.Ico k (k + L))).Finite :=
            (Set.finite_Iio k).union ((Set.finite_Ico k (k + L)).subset Set.inter_subset_right)
          have h1 := (Set.ncard_le_ncard hsub hfin).trans (Set.ncard_union_le _ _)
          have hIio : (Set.Iio k).ncard = k := by
            rw [← Finset.coe_range, Set.ncard_coe_finset, Finset.card_range]
          omega
        calc intervalDensity A M L
            = ((A ∩ Set.Ico M (M + L)).ncard : ℝ) / (L : ℝ) :=
              intervalDensity_of_pos A M (by omega)
          _ ≤ (((A ∩ Set.Ico k (k + L)).ncard : ℝ) + (k : ℝ)) / (L : ℝ) :=
              div_le_div_of_nonneg_right (by exact_mod_cast hncard) hLpos.le
          _ = intervalDensity ((· + k) ⁻¹' A) 0 L + (k : ℝ) / (L : ℝ) := by
              rw [add_div, hshift_eq 0 L, zero_add, intervalDensity_of_pos A k (by omega)]
          _ ≤ maxBlockDensity ((· + k) ⁻¹' A) L + (k : ℝ) / (L : ℝ) := by
              gcongr; exact intervalDensity_le_maxBlockDensity _ 0 L
    have hrhs : Tendsto (fun L : ℕ ↦ maxBlockDensity ((· + k) ⁻¹' A) L + (k : ℝ) / (L : ℝ))
        atTop (𝓝 (upperBanachDensity ((· + k) ⁻¹' A))) := by
      simpa only [add_zero] using (tendsto_maxBlockDensity ((· + k) ⁻¹' A)).add
        (tendsto_const_div_atTop_nhds_zero_nat (k : ℝ))
    exact le_of_tendsto_of_tendsto (tendsto_maxBlockDensity A) hrhs hbound

/-- Forward-translate invariance of `PaperLib.Dynamics.upperBanachDensity`:
$d^*(k + A) = d^*(A)$ for every $k \in \mathbb{N}$. -/
theorem upperBanachDensity_image_add_left (A : Set ℕ) (k : ℕ) :
    upperBanachDensity ((k + ·) '' A) = upperBanachDensity A := by
  have hpre : (· + k) ⁻¹' ((k + ·) '' A) = A := by
    ext n
    simp only [Set.mem_preimage, Set.mem_image]
    exact ⟨fun ⟨a, ha, hEq⟩ ↦ by
      have : a = n := by omega
      exact this ▸ ha, fun hn ↦ ⟨n, hn, Nat.add_comm k n⟩⟩
  rw [← upperBanachDensity_preimage_add_right ((k + ·) '' A) k, hpre]

/-- Fekete sequential characterization of positive upper Banach density:
$d^*(A) > 0$ if and only if there exists $\delta > 0$ such that for every $L_0 \ge 1$ some
interval $[M, M + L)$ of length $L \ge L_0$ has density at least $\delta$. -/
theorem upperBanachDensity_pos_iff {A : Set ℕ} :
    0 < upperBanachDensity A ↔
      ∃ δ > 0, ∀ L₀ : ℕ, 1 ≤ L₀ → ∃ M L : ℕ, L₀ ≤ L ∧ δ ≤ intervalDensity A M L := by
  constructor
  · intro hpos
    refine ⟨upperBanachDensity A / 2, half_pos hpos, fun L₀ hL₀ ↦ ?_⟩
    have hlt : upperBanachDensity A / 2 < maxBlockDensity A L₀ :=
      (half_lt_self hpos).trans_le (upperBanachDensity_le_maxBlockDensity A hL₀)
    obtain ⟨_, ⟨M, rfl⟩, hM⟩ :=
      exists_lt_of_lt_csSup (nonempty_range_intervalDensity A L₀) hlt
    exact ⟨M, L₀, le_rfl, hM.le⟩
  · rintro ⟨δ, hδ, hseq⟩
    have hhalf_pos : 0 < δ / 2 := half_pos hδ
    refine hhalf_pos.trans_le ((le_upperBanachDensity_iff A).mpr fun L hL ↦ ?_)
    obtain ⟨K₀, hK₀⟩ := exists_nat_gt (2 * (L : ℝ) / δ)
    obtain ⟨M, K, hKge, hMK⟩ := hseq (max 1 K₀) (le_max_left 1 K₀)
    have hK1 : 1 ≤ K := (le_max_left 1 K₀).trans hKge
    have hK_gt : K₀ ≤ K := (le_max_right 1 K₀).trans hKge
    have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
    have herr : (L : ℝ) / (K : ℝ) < δ / 2 := by
      rw [div_lt_iff₀ hKpos]
      have h1 : 2 * (L : ℝ) < (K₀ : ℝ) * δ := (div_lt_iff₀ hδ).mp hK₀
      have h2 : (K₀ : ℝ) ≤ (K : ℝ) := Nat.cast_le.mpr hK_gt
      nlinarith
    have hcov := intervalDensity_le_maxBlockDensity_add A M hL hK1
    linarith

/-- For every integer $m \ge 1$, the set of positive multiples
$\{n \in \mathbb{N} \mid 1 \le n \land m \mid n\}$ has exact upper Banach density $1 / m$. -/
theorem upperBanachDensity_posMultiples {m : ℕ} (hm : 1 ≤ m) :
    upperBanachDensity {n : ℕ | 1 ≤ n ∧ m ∣ n} = 1 / (m : ℝ) := by
  let P : Set ℕ := {n : ℕ | 1 ≤ n ∧ m ∣ n}
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  refine le_antisymm ?_ ?_
  · refine (upperBanachDensity_le_maxBlockDensity P hm).trans ?_
    refine csSup_le (nonempty_range_intervalDensity P m) ?_
    rintro _ ⟨M, rfl⟩; dsimp only
    rw [intervalDensity_of_pos P M (by omega)]
    refine div_le_div_of_nonneg_right ?_ hm_pos.le
    have hle1 : (P ∩ Set.Ico M (M + m)).ncard ≤ 1 := by
      rw [Set.ncard_le_one_iff]
      intro a b ⟨⟨_, u, hua⟩, ha_lo, ha_hi⟩ ⟨⟨_, v, hvb⟩, hb_lo, hb_hi⟩
      subst hua; subst hvb
      rcases lt_trichotomy u v with huv | rfl | hvu
      · have hmul : m * (u + 1) ≤ m * v := Nat.mul_le_mul_left m huv
        rw [mul_add, mul_one] at hmul; omega
      · rfl
      · have hmul : m * (v + 1) ≤ m * u := Nat.mul_le_mul_left m hvu
        rw [mul_add, mul_one] at hmul; omega
    exact_mod_cast hle1
  · refine (le_upperBanachDensity_iff P).mpr fun L hL ↦ ?_
    refine le_trans ?_ (intervalDensity_le_maxBlockDensity P m L)
    rw [intervalDensity_of_pos P m (by omega)]
    let c := (L + m - 1) / m
    have hdiv := Nat.div_add_mod (L + m - 1) m
    have hmod : (L + m - 1) % m < m := Nat.mod_lt _ (by omega)
    have hc_mul_ge : L ≤ c * m := by rw [mul_comm m c] at hdiv; omega
    have himg : (((Finset.range c).image fun j ↦ (j + 1) * m : Finset ℕ) : Set ℕ) ⊆
        P ∩ Set.Ico m (m + L) := by
      intro x hx
      rw [Finset.coe_image, Set.mem_image] at hx
      rcases hx with ⟨j, hj, rfl⟩
      rw [Finset.mem_coe, Finset.mem_range] at hj
      have hj_mul : (j + 1) * m ≤ c * m := Nat.mul_le_mul_right m hj
      have hm_le : m ≤ (j + 1) * m := by
        simpa only [one_mul] using Nat.mul_le_mul_right m (by omega : 1 ≤ j + 1)
      have h_hi : (j + 1) * m < m + L := by rw [mul_comm m c] at hdiv; omega
      exact ⟨⟨by omega, j + 1, mul_comm (j + 1) m⟩, hm_le, h_hi⟩
    have hinj : Function.Injective (fun j : ℕ ↦ (j + 1) * m) := fun j₁ j₂ h ↦ by
      have h' := Nat.eq_of_mul_eq_mul_right (by omega : 0 < m) h; omega
    have hncard_ge : c ≤ (P ∩ Set.Ico m (m + L)).ncard := by
      have hcard_img : (((Finset.range c).image fun j ↦ (j + 1) * m : Finset ℕ) : Set ℕ).ncard =
          c := by
        rw [Set.ncard_coe_finset, Finset.card_image_of_injective _ hinj, Finset.card_range]
      rw [← hcard_img]
      exact Set.ncard_le_ncard himg ((Set.finite_Ico m (m + L)).subset Set.inter_subset_right)
    have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [div_le_div_iff₀ hm_pos hLpos, one_mul]
    calc (L : ℝ) ≤ ((c * m : ℕ) : ℝ) := Nat.cast_le.mpr hc_mul_ge
      _ = (c : ℝ) * (m : ℝ) := Nat.cast_mul c m
      _ ≤ ((P ∩ Set.Ico m (m + L)).ncard : ℝ) * (m : ℝ) :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hncard_ge) hm_pos.le

/-- For every integer $m \ge 1$, the set of multiples $\{n \in \mathbb{N} \mid m \mid n\}$ has
exact upper Banach density $1 / m$. -/
theorem upperBanachDensity_multiples {m : ℕ} (hm : 1 ≤ m) :
    upperBanachDensity {n : ℕ | m ∣ n} = 1 / (m : ℝ) := by
  have hEq : {n : ℕ | m ∣ n} \ {0} = {n : ℕ | 1 ≤ n ∧ m ∣ n} := by
    ext n
    simp only [Set.mem_sdiff, Set.mem_singleton_iff, Set.mem_ofPred_eq]
    exact ⟨fun ⟨hdvd, hne⟩ ↦ ⟨by omega, hdvd⟩, fun ⟨h1, hdvd⟩ ↦ ⟨hdvd, by omega⟩⟩
  rw [← upperBanachDensity_diff_finite {n : ℕ | m ∣ n} (Set.finite_singleton 0), hEq]
  exact upperBanachDensity_posMultiples hm

/-- For every integer $m \ge 1$, the set of positive multiples of $m$ has strictly positive upper
Banach density. -/
theorem upperBanachDensity_posMultiples_pos {m : ℕ} (hm : 1 ≤ m) :
    0 < upperBanachDensity {n : ℕ | 1 ≤ n ∧ m ∣ n} := by
  rw [upperBanachDensity_posMultiples hm]
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  positivity

end UpperBanachDensity

section Z1BridgeAndCorrespondence

/-- Canonical embedding of a subset $A \subseteq \mathbb{N}$ into the one-dimensional lattice
$\mathbb{Z}^1 = (\mathrm{Fin}\, 1 \to \mathbb{Z})$ as $\{v \mid 0 \le v_0 \land v_0 \in A\}$. -/
@[expose] def natSetToZ1 (A : Set ℕ) : Set (Fin 1 → ℤ) :=
  {v | 0 ≤ v 0 ∧ (v 0).toNat ∈ A}

/-- Definitional equation for `PaperLib.Dynamics.natSetToZ1`. -/
theorem natSetToZ1_def (A : Set ℕ) :
    natSetToZ1 A = {v : Fin 1 → ℤ | 0 ≤ v 0 ∧ (v 0).toNat ∈ A} :=
  rfl

/-- Membership characterization for `PaperLib.Dynamics.natSetToZ1`. -/
@[simp, grind =]
theorem mem_natSetToZ1_iff {A : Set ℕ} {v : Fin 1 → ℤ} :
    v ∈ natSetToZ1 A ↔ 0 ≤ v 0 ∧ (v 0).toNat ∈ A :=
  Iff.rfl

private lemma ncard_inter_Ico_eq_card_filter (A : Set ℕ) [DecidablePred (· ∈ A)] (M L : ℕ) :
    (A ∩ Set.Ico M (M + L)).ncard = ((Finset.Ico M (M + L)).filter (· ∈ A)).card := by
  rw [show A ∩ Set.Ico M (M + L) =
    (((Finset.Ico M (M + L)).filter (· ∈ A) : Finset ℕ) : Set ℕ) by ext k; simp [and_comm],
    Set.ncard_coe_finset]

private lemma cubeDensity_natSetToZ1_le (A : Set ℕ) (n : ℕ) (a : Fin 1 → ℤ) :
    cubeDensity (natSetToZ1 A) n a ≤
      intervalDensity A (a 0 - (n : ℤ)).toNat (2 * n + 1) := by
  classical
  let M : ℕ := (a 0 - (n : ℤ)).toNat
  rw [cubeDensity_def, card_cubeWindow, pow_one,
    intervalDensity_of_pos A M (by omega : 0 < 2 * n + 1), ncard_inter_Ico_eq_card_filter]
  refine div_le_div_of_nonneg_right (Nat.cast_le.mpr ?_) (by positivity)
  refine Finset.card_le_card_of_injOn (fun x : Fin 1 → ℤ ↦ (x 0 + a 0).toNat) ?_ ?_
  · intro x hx
    rw [Finset.mem_coe, Finset.mem_filter, mem_cubeWindow_iff, mem_natSetToZ1_iff] at hx
    rcases hx with ⟨hxw, hx0, hxA⟩
    have hxbounds := hxw 0
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ico]
    dsimp only [M, Pi.add_apply] at hx0 hxA ⊢
    exact ⟨⟨by omega, by omega⟩, hxA⟩
  · intro x₁ hx₁ x₂ hx₂ hEq
    rw [Finset.mem_coe, Finset.mem_filter, mem_natSetToZ1_iff] at hx₁ hx₂
    have h1 := hx₁.2.1; have h2 := hx₂.2.1
    dsimp only [Pi.add_apply] at h1 h2 hEq
    ext i; rw [Fin.eq_zero i]; omega

private lemma cubeDensity_natSetToZ1_eq (A : Set ℕ) (M n : ℕ) :
    cubeDensity (natSetToZ1 A) n (fun _ ↦ (M : ℤ) + (n : ℤ)) =
      intervalDensity A M (2 * n + 1) := by
  classical
  let a : Fin 1 → ℤ := fun _ ↦ (M : ℤ) + (n : ℤ)
  rw [cubeDensity_def, card_cubeWindow, pow_one,
    intervalDensity_of_pos A M (by omega : 0 < 2 * n + 1), ncard_inter_Ico_eq_card_filter]
  congr 1; norm_cast
  refine Finset.card_bij (fun x _ ↦ (x 0 + a 0).toNat) ?_ ?_ ?_
  · intro x hx
    rw [Finset.mem_filter, mem_cubeWindow_iff, mem_natSetToZ1_iff] at hx
    rcases hx with ⟨hxw, hx0, hxA⟩
    have hxb := hxw 0
    dsimp only [a, Pi.add_apply] at hx0 hxA ⊢
    rw [Finset.mem_filter, Finset.mem_Ico]
    exact ⟨⟨by omega, by omega⟩, hxA⟩
  · intro x₁ hx₁ x₂ hx₂ hEq
    rw [Finset.mem_filter, mem_natSetToZ1_iff] at hx₁ hx₂
    have h1 := hx₁.2.1; have h2 := hx₂.2.1
    dsimp only [a, Pi.add_apply] at h1 h2 hEq
    ext i; rw [Fin.eq_zero i]; omega
  · intro k hk
    rw [Finset.mem_filter, Finset.mem_Ico] at hk
    let x : Fin 1 → ℤ := fun _ ↦ (k : ℤ) - ((M : ℤ) + (n : ℤ))
    refine ⟨x, Finset.mem_filter.mpr ⟨mem_cubeWindow_iff.mpr fun _ ↦ ?_, ?_⟩, ?_⟩
    · dsimp only [x]; omega
    · rw [mem_natSetToZ1_iff]
      dsimp only [x, a, Pi.add_apply]
      refine ⟨by omega, ?_⟩
      have hEq : ((k : ℤ) - ((M : ℤ) + (n : ℤ)) + (a 0)).toNat = k := by
        dsimp only [a]; omega
      simpa [a] using hEq.symm ▸ hk.2
    · dsimp only [x, a]; omega

/-- Identification of `PaperLib.Dynamics.upperBanachDensity` on $\mathbb{N}$ with one-dimensional
symmetric-cube upper Banach density `Dynamics.upperBanachDensityZN` on $\mathbb{Z}^1$. -/
theorem upperBanachDensity_eq_upperBanachDensityZN (A : Set ℕ) :
    upperBanachDensity A = upperBanachDensityZN (N := 1) (natSetToZ1 A) := by
  refine le_antisymm ?_ ?_
  · refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
    have hhalf : 0 < ε / 2 := half_pos hε
    have hex : ∀ n : ℕ, ∃ M : ℕ,
        upperBanachDensity A - ε / 2 < intervalDensity A M (2 * n + 1) := fun n ↦ by
      have hlt : upperBanachDensity A - ε / 2 < maxBlockDensity A (2 * n + 1) :=
        (sub_lt_self _ hhalf).trans_le
          (upperBanachDensity_le_maxBlockDensity A (by omega : 1 ≤ 2 * n + 1))
      obtain ⟨_, ⟨M, rfl⟩, hM⟩ :=
        exists_lt_of_lt_csSup (nonempty_range_intervalDensity A (2 * n + 1)) hlt
      exact ⟨M, hM⟩
    choose M hM using hex
    let a : ℕ → Fin 1 → ℤ := fun n _ ↦ (M n : ℤ) + (n : ℤ)
    have hge : upperBanachDensity A - ε / 2 ≤ seqUpperDensity (natSetToZ1 A) a := by
      rw [seqUpperDensity_def]
      refine le_limsup_of_frequently_le (Frequently.of_forall fun n ↦ ?_)
        (isBoundedUnder_cubeDensity _ _)
      rw [cubeDensity_natSetToZ1_eq]
      exact (hM n).le
    have hle_sup := seqUpperDensity_le_upperBanachDensityZN (natSetToZ1 A) a
    linarith
  · refine (le_upperBanachDensity_iff A).mpr fun L hL ↦ ?_
    refine (upperBanachDensityZN_le_iff (natSetToZ1 A)).mpr fun a ↦ ?_
    rw [seqUpperDensity_def]
    have herr : Tendsto (fun n : ℕ ↦ maxBlockDensity A L + (L : ℝ) / ((2 * n + 1 : ℕ) : ℝ))
        atTop (𝓝 (maxBlockDensity A L)) := by
      have h0 : Tendsto (fun n : ℕ ↦ (L : ℝ) / ((2 * n + 1 : ℕ) : ℝ)) atTop (𝓝 0) := by
        refine squeeze_zero (fun _ ↦ by positivity) (fun n ↦ ?_)
          ((tendsto_const_div_atTop_nhds_zero_nat (L : ℝ)).comp (tendsto_add_atTop_nat 1))
        dsimp only [Function.comp_def]
        refine div_le_div_of_nonneg_left (Nat.cast_nonneg L) (by positivity) ?_
        exact_mod_cast (by omega : n + 1 ≤ 2 * n + 1)
      simpa only [add_zero] using (tendsto_const_nhds (x := maxBlockDensity A L)).add h0
    have hpoint : ∀ n : ℕ, cubeDensity (natSetToZ1 A) n (a n) ≤
        maxBlockDensity A L + (L : ℝ) / ((2 * n + 1 : ℕ) : ℝ) := fun n ↦
      (cubeDensity_natSetToZ1_le A n (a n)).trans
        (intervalDensity_le_maxBlockDensity_add A _ hL (by omega : 1 ≤ 2 * n + 1))
    calc limsup (fun n : ℕ ↦ cubeDensity (natSetToZ1 A) n (a n)) atTop
        ≤ limsup (fun n : ℕ ↦ maxBlockDensity A L + (L : ℝ) / ((2 * n + 1 : ℕ) : ℝ)) atTop :=
          limsup_le_limsup (Eventually.of_forall hpoint) (isCoboundedUnder_cubeDensity _ _)
            herr.isBoundedUnder_le
      _ = maxBlockDensity A L := herr.limsup_eq

private lemma iterate_vadd_unitZ1 {X : Type*} [AddAction (Fin 1 → ℤ) X] (n : ℕ) (x : X) :
    ((fun y : X ↦ (fun _ : Fin 1 ↦ (1 : ℤ)) +ᵥ y)^[n] x) =
      (fun _ : Fin 1 ↦ (n : ℤ)) +ᵥ x := by
  induction n generalizing x with
  | zero => simp [show (fun _ : Fin 1 ↦ (0 : ℤ)) = 0 from rfl]
  | succ k ih =>
    rw [Function.iterate_succ_apply, ih, vadd_vadd]; rfl

/-- **Furstenberg's correspondence principle on $\mathbb{N}$**: for every subset
$A \subseteq \mathbb{N}$ with $d^*(A) > 0$, there exist a probability space $(X, \mu)$, a
measure-preserving map $T : X \to X$, and a measurable set $E \subseteq X$ with
$d^*(A) \le \mu(E)$ such that $\mu(E \cap T^{-n} E) \ne 0$ implies the existence of
$a_1, a_2 \in A$ satisfying $a_1 + n = a_2$. -/
theorem furstenberg_correspondence_banach {A : Set ℕ} (hA : 0 < upperBanachDensity A) :
    ∃ (X : Type) (_ : MeasurableSpace X) (μ : MeasureTheory.Measure X)
      (_ : MeasureTheory.IsProbabilityMeasure μ) (T : X → X) (E : Set X),
      MeasureTheory.MeasurePreserving T μ μ ∧ MeasurableSet E ∧
      upperBanachDensity A ≤ μ.real E ∧
      ∀ n : ℕ, μ (E ∩ T^[n] ⁻¹' E) ≠ 0 → ∃ a₁ ∈ A, ∃ a₂ ∈ A, a₁ + n = a₂ := by
  let E₁ : Set (Fin 1 → ℤ) := natSetToZ1 A
  obtain ⟨ν, herg, hprob, hEq, hInter, -, -⟩ := furstenberg_correspondence_ZN E₁
  have hinv : VAddInvariantMeasure (Fin 1 → ℤ) (orbitClosure E₁) ν := herg.toVAddInvariantMeasure
  let e₁ : Fin 1 → ℤ := fun _ ↦ 1
  let T : orbitClosure E₁ → orbitClosure E₁ := fun x ↦ e₁ +ᵥ x
  have hT_meas : Measurable T := (continuous_const_vadd e₁).measurable
  have hT_mp : MeasurePreserving T ν ν := by
    refine ⟨hT_meas, ?_⟩
    ext s hs
    rw [Measure.map_apply hT_meas hs]
    exact VAddInvariantMeasure.measure_preimage_vadd e₁ hs
  let E : Set (orbitClosure E₁) := originCylinder E₁
  have hE_meas : MeasurableSet E := (isClopen_originCylinder E₁).isOpen.measurableSet
  have hdens_le : upperBanachDensity A ≤ ν.real E := by
    rw [upperBanachDensity_eq_upperBanachDensityZN A, ← hEq]
  refine ⟨orbitClosure E₁, inferInstance, ν, hprob, T, E, hT_mp, hE_meas, hdens_le, fun n hne ↦ ?_⟩
  rcases eq_or_ne n 0 with rfl | hn
  · obtain ⟨a, ha⟩ := nonempty_of_upperBanachDensity_pos hA
    exact ⟨a, ha, a, ha, Nat.add_zero a⟩
  · classical
    let u : Fin 1 → ℤ := fun _ ↦ (n : ℤ)
    let F : Finset (Fin 1 → ℤ) := {0, u}
    have hset_eq : (⋂ a ∈ F, (-a) +ᵥ E) = E ∩ T^[n] ⁻¹' E := by
      ext x
      simp only [F, Finset.mem_insert, Finset.mem_singleton, Set.mem_iInter, forall_eq_or_imp,
        forall_eq, zero_vadd, Set.mem_inter_iff, Set.mem_preimage,
        Set.mem_vadd_set_iff_neg_vadd_mem, neg_neg, T, e₁, u, iterate_vadd_unitZ1]
    have hreal_ne : ν.real (E ∩ T^[n] ⁻¹' E) ≠ 0 :=
      fun h0 ↦ hne ((measureReal_eq_zero_iff (μ := ν)).mp h0)
    have hreal_pos : 0 < ν.real (E ∩ T^[n] ⁻¹' E) :=
      lt_of_le_of_ne measureReal_nonneg hreal_ne.symm
    have hZN_pos : 0 < upperBanachDensityZN (⋂ a ∈ F, (E₁ - {a})) := by
      have hle := hInter F
      rw [hset_eq] at hle
      exact hreal_pos.trans_le hle
    obtain ⟨v, hv⟩ := nonempty_of_upperBanachDensityZN_pos hZN_pos
    simp only [F, Finset.mem_insert, Finset.mem_singleton, Set.mem_iInter, forall_eq_or_imp,
      forall_eq, Set.mem_sub, Set.mem_singleton_iff] at hv
    rcases hv with ⟨⟨w₀, hw₀, _, rfl, rfl⟩, ⟨w₁, hw₁, _, rfl, heq₁⟩⟩
    rw [sub_zero] at heq₁
    rw [mem_natSetToZ1_iff] at hw₀ hw₁
    have hw₁_eq : w₁ 0 = w₀ 0 + (n : ℤ) := by
      have h0 := congrFun heq₁ 0
      dsimp only [Pi.sub_apply, u] at h0
      linarith
    refine ⟨(w₀ 0).toNat, hw₀.2, (w₁ 0).toNat, hw₁.2, ?_⟩
    have h1 := hw₀.1
    have h2 := hw₁.1
    omega

end Z1BridgeAndCorrespondence

section IntersectiveSets

/-- A subset $R \subseteq \mathbb{N}$ is an *intersective set* if for every $A \subseteq \mathbb{N}$
with strictly positive upper Banach density $d^*(A) > 0$, there exist $a_1, a_2 \in A$ and a
positive integer $r \in R$ such that $a_1 + r = a_2$. -/
@[expose] def IsIntersectiveSet (R : Set ℕ) : Prop :=
  ∀ A : Set ℕ, 0 < upperBanachDensity A → ∃ a₁ ∈ A, ∃ a₂ ∈ A, ∃ r ∈ R, 0 < r ∧ a₁ + r = a₂

/-- Definitional equation for `PaperLib.Dynamics.IsIntersectiveSet`. -/
theorem isIntersectiveSet_def (R : Set ℕ) :
    IsIntersectiveSet R =
      (∀ A : Set ℕ, 0 < upperBanachDensity A →
        ∃ a₁ ∈ A, ∃ a₂ ∈ A, ∃ r ∈ R, 0 < r ∧ a₁ + r = a₂) :=
  rfl

/-- Logical characterization of `PaperLib.Dynamics.IsIntersectiveSet`. -/
theorem isIntersectiveSet_iff {R : Set ℕ} :
    IsIntersectiveSet R ↔
      ∀ A : Set ℕ, 0 < upperBanachDensity A →
        ∃ a₁ ∈ A, ∃ a₂ ∈ A, ∃ r ∈ R, 0 < r ∧ a₁ + r = a₂ :=
  Iff.rfl

/-- Monotonicity of `PaperLib.Dynamics.IsIntersectiveSet` under set inclusion. -/
theorem IsIntersectiveSet.mono {R₁ R₂ : Set ℕ} (hR : IsIntersectiveSet R₁) (h : R₁ ⊆ R₂) :
    IsIntersectiveSet R₂ := by
  intro A hA
  obtain ⟨a₁, ha₁, a₂, ha₂, r, hr, hpos, hsum⟩ := hR A hA
  exact ⟨a₁, ha₁, a₂, ha₂, r, h hr, hpos, hsum⟩

/-- Removing $0$ from $R$ does not affect whether $R$ is an intersective set. -/
@[simp]
theorem isIntersectiveSet_diff_zero_iff {R : Set ℕ} :
    IsIntersectiveSet (R \ {0}) ↔ IsIntersectiveSet R := by
  refine ⟨fun h ↦ h.mono Set.sdiff_subset, fun h A hA ↦ ?_⟩
  obtain ⟨a₁, ha₁, a₂, ha₂, r, hr, hpos, hsum⟩ := h A hA
  exact ⟨a₁, ha₁, a₂, ha₂, r, ⟨hr, Nat.ne_of_gt hpos⟩, hpos, hsum⟩

private lemma tendsto_zero_of_nonneg_of_limsup_eq_zero {u : ℕ → ℝ}
    (hu0 : ∀ n, 0 ≤ u n) (hub : IsBoundedUnder (· ≤ ·) atTop u)
    (hlim : limsup u atTop = 0) :
    Tendsto u atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  have hev : ∀ᶠ n in atTop, u n < ε :=
    eventually_lt_of_limsup_lt (hlim ▸ hε) hub
  refine hev.mono fun n hn ↦ ?_
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hu0 n)]
  exact hn

/-- **Equivalence of combinatorial intersective sets and dynamical sets of recurrence**:
a subset $R \subseteq \mathbb{N}$ is an intersective set if and only if $R$ is a set of measurable
recurrence (in any universe `u`). -/
theorem isIntersectiveSet_iff_isRecurrenceSet.{u} {R : Set ℕ} :
    IsIntersectiveSet R ↔ PaperLib.MeasureTheory.IsRecurrenceSet.{u} R := by
  rw [PaperLib.MeasureTheory.isRecurrenceSet_iff_zero]
  constructor
  · intro hR X _ μ _ T hT B hB hμB
    by_contra! hnone
    classical
    let badPair : ℕ × ℕ → Set X := fun p ↦
      if p.2 ∈ R ∧ 0 < p.2 then T^[p.1] ⁻¹' B ∩ T^[p.1 + p.2] ⁻¹' B else ∅
    have hbad_null : ∀ p : ℕ × ℕ, μ (badPair p) = 0 := fun ⟨k, r⟩ ↦ by
      dsimp only [badPair]
      split_ifs with hr
      · have hpre : T^[k] ⁻¹' B ∩ T^[k + r] ⁻¹' B = T^[k] ⁻¹' (B ∩ T^[r] ⁻¹' B) := by
          ext x
          simp only [Set.mem_inter_iff, Set.mem_preimage]
          rw [Nat.add_comm k r, Function.iterate_add_apply]
        have hm : MeasurableSet (B ∩ T^[r] ⁻¹' B) :=
          hB.inter ((hT.iterate r).measurable hB)
        rw [hpre, (hT.iterate k).measure_preimage hm.nullMeasurableSet]
        exact hnone r hr.1 hr.2
      · simp
    let badSet : Set X := ⋃ p : ℕ × ℕ, badPair p
    have hbadSet_null : μ badSet = 0 := measure_iUnion_null hbad_null
    let F : ℕ → X → ℝ := fun N x ↦
      (∑ k ∈ Finset.range N, (T^[k] ⁻¹' B).indicator (1 : X → ℝ) x) / (N : ℝ)
    have hF_eq_prefix : ∀ (N : ℕ) (x : X),
        F N x = (prefixCard {k : ℕ | T^[k] x ∈ B} N : ℝ) / (N : ℝ) := fun N x ↦ by
      dsimp only [F]
      rw [prefixCard_eq_card_filter]
      congr 1
      calc ∑ k ∈ Finset.range N, (T^[k] ⁻¹' B).indicator (1 : X → ℝ) x
          = ∑ k ∈ Finset.range N, (if T^[k] x ∈ B then (1 : ℝ) else 0) := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            by_cases hk : T^[k] x ∈ B <;> simp [hk]
        _ = (((Finset.range N).filter (fun k ↦ T^[k] x ∈ B)).card : ℝ) := by rw [Finset.sum_boole]
    have hF_int : ∀ N : ℕ, Integrable (F N) μ := fun N ↦
      (integrable_finsetSum (Finset.range N) fun k _ ↦
        (integrable_const (1 : ℝ)).indicator ((hT.iterate k).measurable hB)).div_const (N : ℝ)
    have hF_meas : ∀ N : ℕ, AEStronglyMeasurable (F N) μ := fun N ↦ (hF_int N).aestronglyMeasurable
    have hF_bound : ∀ N : ℕ, ∀ᵐ x ∂μ, ‖F N x‖ ≤ (1 : ℝ) := fun N ↦
      Eventually.of_forall fun x ↦ by
        rw [hF_eq_prefix, Real.norm_of_nonneg (prefixCard_div_nonneg _ N)]
        exact prefixCard_div_le_one _ N
    have hF_lim : ∀ᵐ x ∂μ, Tendsto (fun N ↦ F N x) atTop (𝓝 (0 : ℝ)) := by
      have hae : ∀ᵐ x ∂μ, x ∉ badSet := by simpa [ae_iff] using hbadSet_null
      refine hae.mono fun x hx ↦ ?_
      let Aₓ : Set ℕ := {k : ℕ | T^[k] x ∈ B}
      have hd_zero : upperBanachDensity Aₓ = 0 := by
        by_contra hne
        have hpos : 0 < upperBanachDensity Aₓ :=
          lt_of_le_of_ne (upperBanachDensity_nonneg Aₓ) (Ne.symm hne)
        obtain ⟨a₁, ha₁, a₂, ha₂, r, hr, hrpos, rfl⟩ := hR Aₓ hpos
        refine hx (Set.mem_iUnion.mpr ⟨(a₁, r), ?_⟩)
        simp only [badPair, hr, hrpos, and_self, ↓reduceIte, Set.mem_inter_iff, Set.mem_preimage]
        exact ⟨ha₁, ha₂⟩
      have hnat_zero : upperNaturalDensity Aₓ = 0 :=
        le_antisymm ((upperNaturalDensity_le_upperBanachDensity Aₓ).trans hd_zero.le)
          (upperNaturalDensity_nonneg Aₓ)
      rw [upperNaturalDensity_eq_limsup_prefixCard] at hnat_zero
      exact (tendsto_zero_of_nonneg_of_limsup_eq_zero (prefixCard_div_nonneg Aₓ)
        (isBoundedUnder_prefixCard_div Aₓ) hnat_zero).congr fun N ↦ (hF_eq_prefix N x).symm
    have hint_lim : Tendsto (fun N ↦ ∫ x, F N x ∂μ) atTop (𝓝 (∫ _ : X, (0 : ℝ) ∂μ)) :=
      tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ)) hF_meas (integrable_const 1)
        hF_bound hF_lim
    rw [integral_zero] at hint_lim
    have hint_eq : ∀ᶠ N : ℕ in atTop, ∫ x, F N x ∂μ = μ.real B := by
      refine (eventually_ge_atTop 1).mono fun N hN ↦ ?_
      have hNpos : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      dsimp only [F]
      rw [integral_div, integral_finsetSum (Finset.range N)
        (f := fun k a ↦ (T^[k] ⁻¹' B).indicator (1 : X → ℝ) a)
        (fun k _ ↦ (integrable_const (1 : ℝ)).indicator ((hT.iterate k).measurable hB))]
      have hk : ∀ k : ℕ, ∫ x, (T^[k] ⁻¹' B).indicator (1 : X → ℝ) x ∂μ = μ.real B := fun k ↦ by
        rw [integral_indicator_one ((hT.iterate k).measurable hB),
          (hT.iterate k).measureReal_preimage hB.nullMeasurableSet]
      simp only [hk, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      exact mul_div_cancel_left₀ _ hNpos
    have hconst : Tendsto (fun _ : ℕ ↦ μ.real B) atTop (𝓝 (0 : ℝ)) :=
      hint_lim.congr' hint_eq
    have hB_zero : μ.real B = 0 := tendsto_nhds_unique tendsto_const_nhds hconst
    exact hμB ((measureReal_eq_zero_iff (μ := μ)).mp hB_zero)
  · intro hRec A hA
    obtain ⟨X, mX, μ, hprob, T, E, hT, hE, hdens, hcorr⟩ :=
      furstenberg_correspondence_banach hA
    have hreal_pos : 0 < μ.real E := hA.trans_le hdens
    have hμE : μ E ≠ 0 := fun h0 ↦ hreal_pos.ne' ((measureReal_eq_zero_iff (μ := μ)).mpr h0)
    obtain ⟨r, hr, hpos, hinter⟩ := @hRec X mX μ hprob T hT E hE hμE
    obtain ⟨a₁, ha₁, a₂, ha₂, hsum⟩ := hcorr r hinter
    exact ⟨a₁, ha₁, a₂, ha₂, r, hr, hpos, hsum⟩

/-- The empty set is not an intersective set. -/
@[simp]
theorem not_isIntersectiveSet_empty : ¬ IsIntersectiveSet ∅ := by
  rw [isIntersectiveSet_iff_isRecurrenceSet.{0}]
  exact PaperLib.MeasureTheory.not_isRecurrenceSet_empty

/-- Intersective sets are partition regular under binary unions. -/
theorem IsIntersectiveSet.or_of_union {R₁ R₂ : Set ℕ}
    (h : IsIntersectiveSet (R₁ ∪ R₂)) :
    IsIntersectiveSet R₁ ∨ IsIntersectiveSet R₂ := by
  rw [isIntersectiveSet_iff_isRecurrenceSet.{0}] at h ⊢
  rw [isIntersectiveSet_iff_isRecurrenceSet.{0}]
  exact h.or_of_union

/-- Intersective sets are partition regular under finite indexed unions. -/
theorem IsIntersectiveSet.exists_of_iUnion_eq {r : ℕ} {R : Set ℕ} {C : Fin r → Set ℕ}
    (hR : IsIntersectiveSet R) (hcov : R = ⋃ i, C i) :
    ∃ i : Fin r, IsIntersectiveSet (C i) := by
  rw [isIntersectiveSet_iff_isRecurrenceSet.{0}] at hR
  obtain ⟨i, hi⟩ := hR.exists_of_iUnion_eq hcov
  exact ⟨i, isIntersectiveSet_iff_isRecurrenceSet.{0}.mpr hi⟩

/-- Positive witness: the set of all positive integers `Set.Ioi 0` is an intersective set. -/
theorem isIntersectiveSet_Ioi_zero : IsIntersectiveSet (Set.Ioi 0) :=
  isIntersectiveSet_iff_isRecurrenceSet.{0}.mpr PaperLib.MeasureTheory.isRecurrenceSet_Ioi_zero

/-- Negative witness: the set of odd integers `{n : ℕ | Odd n}` is not an intersective set. -/
theorem not_isIntersectiveSet_setOf_odd : ¬ IsIntersectiveSet {n : ℕ | Odd n} := by
  rw [isIntersectiveSet_iff_isRecurrenceSet.{0}]
  exact PaperLib.MeasureTheory.not_isRecurrenceSet_setOf_odd

end IntersectiveSets

end PaperLib.Dynamics

namespace PaperLib.MeasureTheory

/-- Every set of nice recurrence is a combinatorial intersective set. -/
theorem IsNiceRecurrence.isIntersectiveSet.{u} {R : Set ℕ} (hR : IsNiceRecurrence.{u} R) :
    PaperLib.Dynamics.IsIntersectiveSet R :=
  PaperLib.Dynamics.isIntersectiveSet_iff_isRecurrenceSet.{u}.mpr hR.isRecurrenceSet

end PaperLib.MeasureTheory
