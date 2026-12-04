module

public import PaperLib.NumberTheory.Additive.RogersRamanujan.Staircase
public import Mathlib.Analysis.Normed.Field.Basic
public import PaperLib.Analysis.MacdonaldPolynomialsAt.QPochhammer

import PaperLib.NumberTheory.Additive.RogersRamanujan.Analytic
import PaperLib.Combinatorics.Enumerative.PartitionStats
import Mathlib.Analysis.Normed.Group.Tannery
import TauCeti.Topology.Algebra.InfiniteSum.NatInt

/-!
# Combinatorial Rogers--Ramanujan Identities and Partition Generating Functions

Generating-function and combinatorial theory for the Rogers--Ramanujan partition identities on
`Nat.Partition n` (building on `PaperLib.NumberTheory.Additive.RogersRamanujan.Staircase` and
`PaperLib.NumberTheory.Additive.RogersRamanujan.Analytic`):

1. **Bivariate and univariate generating functions (`‖q‖ < 1`, `‖z * q‖ < 1`)**:
   `PaperLib.Nat.Partition.summable_restricted_parts_card_pow`,
   `PaperLib.Nat.Partition.tsum_restricted_parts_card_pow_eq_tprod`,
   `PaperLib.Nat.Partition.tsum_card_parts_le_mul_pow`,
   `PaperLib.Nat.Partition.tsum_superDistincts_parts_card_pow`,
   `PaperLib.Nat.Partition.tsum_superDistinctsGtOne_parts_card_pow`, and mod-$5$ product
   evaluations.
2. **Combinatorial Rogers--Ramanujan Identities I & II and witnesses**:
   `PaperLib.Nat.Partition.card_modFiveOneFour_eq_card_superDistincts` and
   `PaperLib.Nat.Partition.card_modFiveTwoThree_eq_card_superDistinctsGtOne`, together with explicit
   non-vacuity and separation examples at `n = 4, 5, 6`.

## Main declarations

* `PaperLib.Nat.Partition.summable_norm_restricted_parts_card_pow`,
  `PaperLib.Nat.Partition.summable_restricted_parts_card_pow`,
  `PaperLib.Nat.Partition.hasProd_restricted_parts_card_pow`,
  `PaperLib.Nat.Partition.tsum_restricted_parts_card_pow_eq_tprod`.
* `PaperLib.Nat.Partition.summable_card_parts_le_mul_pow`,
  `PaperLib.Nat.Partition.hasSum_card_parts_le_mul_pow`,
  `PaperLib.Nat.Partition.tsum_card_parts_le_mul_pow`.
* `PaperLib.Nat.Partition.summable_superDistincts_parts_card_pow`,
  `PaperLib.Nat.Partition.tsum_superDistincts_parts_card_pow`,
  `PaperLib.Nat.Partition.summable_superDistinctsGtOne_parts_card_pow`,
  `PaperLib.Nat.Partition.tsum_superDistinctsGtOne_parts_card_pow`.
* `PaperLib.Nat.Partition.tsum_modFiveOneFour_parts_card_pow`,
  `PaperLib.Nat.Partition.tsum_modFiveTwoThree_parts_card_pow`,
  `PaperLib.Nat.Partition.summable_modFiveOneFour_mul_pow`,
  `PaperLib.Nat.Partition.tsum_modFiveOneFour_mul_pow`,
  `PaperLib.Nat.Partition.summable_modFiveTwoThree_mul_pow`,
  `PaperLib.Nat.Partition.tsum_modFiveTwoThree_mul_pow`,
  `PaperLib.Nat.Partition.summable_superDistincts_mul_pow`,
  `PaperLib.Nat.Partition.tsum_superDistincts_mul_pow`,
  `PaperLib.Nat.Partition.summable_superDistinctsGtOne_mul_pow`,
  `PaperLib.Nat.Partition.tsum_superDistinctsGtOne_mul_pow`.
* `PaperLib.Nat.Partition.card_modFiveOneFour_eq_card_superDistincts`,
  `PaperLib.Nat.Partition.card_modFiveTwoThree_eq_card_superDistinctsGtOne`.

## References

* G. E. Andrews, *The Theory of Partitions*, Cambridge Mathematical Library, Cambridge University
  Press, 1984, `doi:10.1017/cbo9780511608650`.
* G. H. Hardy, E. M. Wright, D. R. Heath-Brown, and J. H. Silverman, *An Introduction to the
  Theory of Numbers*, 6th ed., Oxford University Press, 2008,
  `doi:10.1093/oso/9780199219858.001.0001`.
* L. J. Rogers, *Second Memoir on the Expansion of certain Infinite Products*, Proc. London Math.
  Soc. **s1-25** (1893), 318–343, `doi:10.1112/plms/s1-25.1.318`.
* A. M. Garsia and S. C. Milne, *A Rogers--Ramanujan bijection*, J. Combin. Theory Ser. A **31**
  (1981), 289–339, `doi:10.1016/0097-3165(81)90062-5`.
* D. M. Bressoud, *An easy proof of the Rogers--Ramanujan identities*, J. Number Theory **16**
  (1983), 235–241, `doi:10.1016/0022-314x(83)90043-4`.
-/

public section

open scoped Finset

namespace PaperLib.Nat.Partition

open _root_.Nat (Partition)
open _root_.Nat.Partition

/-! ### Bivariate and Univariate Generating Functions -/

section GeneratingFunctions

private def restrictedLe (P : ℕ → Prop) [DecidablePred P] (N n : ℕ) : Finset n.Partition :=
  (restricted n P).filter fun p ↦ ∀ a ∈ p.parts, a ≤ N

private lemma restrictedLe_eq_restricted_of_le (P : ℕ → Prop) [DecidablePred P] {N n : ℕ}
    (hn : n ≤ N) : restrictedLe P N n = restricted n P := by
  ext p
  simp only [restrictedLe, Finset.mem_filter, and_iff_left_iff_imp]
  exact fun _ a ha ↦ (p.le_of_mem_parts ha).trans hn

private lemma restrictedLe_subset (P : ℕ → Prop) [DecidablePred P] (N n : ℕ) :
    restrictedLe P N n ⊆ restricted n P :=
  Finset.filter_subset _ _

private lemma restrictedLe_zero_right (P : ℕ → Prop) [DecidablePred P] (n : ℕ) :
    restrictedLe P 0 n = if n = 0 then Finset.univ else ∅ := by
  ext p
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [restrictedLe, restricted]
  · simp only [restrictedLe, Finset.mem_filter, hn.ne', ↓reduceIte, Finset.notMem_empty,
      iff_false, not_and, not_forall]
    intro _
    have hne : p.parts ≠ 0 := fun h0 ↦ by
      have := p.parts_sum; rw [h0, Multiset.sum_zero] at this; omega
    obtain ⟨a, ha⟩ := Multiset.exists_mem_of_ne_zero hne
    exact ⟨a, ha, by have := p.parts_pos ha; omega⟩

private lemma restrictedLe_succ_of_not (P : ℕ → Prop) [DecidablePred P] {N : ℕ}
    (hN : ¬ P (N + 1)) (n : ℕ) :
    restrictedLe P (N + 1) n = restrictedLe P N n := by
  ext p
  simp only [restrictedLe, Finset.mem_filter, restricted, Finset.mem_univ, true_and]
  refine and_congr_right fun hp ↦ forall₂_congr fun a ha ↦ ?_
  have hne : a ≠ N + 1 := fun h ↦ hN (h ▸ hp a ha)
  omega

private lemma parts_filter_eq_replicate {n : ℕ} (p : n.Partition) (m : ℕ) :
    p.parts.filter (· = m) = Multiset.replicate (p.parts.count m) m := by
  ext x
  by_cases hx : x = m
  · subst hx; simp
  · simp only [Multiset.count_filter, hx, ↓reduceIte, Multiset.count_replicate]
    simp only [Ne.symm hx, ↓reduceIte]

private lemma count_mul_le_parts_sum {n : ℕ} (p : n.Partition) (m : ℕ) :
    m * p.parts.count m ≤ n ∧ (p.parts.filter (· ≠ m)).sum = n - m * p.parts.count m := by
  have hsum := congrArg Multiset.sum (Multiset.filter_add_not (· = m) p.parts).symm
  rw [parts_filter_eq_replicate, Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul,
    mul_comm (p.parts.count m) m, p.parts_sum] at hsum
  exact ⟨by omega, Nat.eq_sub_of_add_eq' hsum.symm⟩

private lemma sigma_partition_parts_eq {ij₁ ij₂ : ℕ × ℕ} {q₁ : ij₁.1.Partition}
    {q₂ : ij₂.1.Partition}
    (h : (⟨ij₁, q₁⟩ : Σ ij : ℕ × ℕ, ij.1.Partition) = ⟨ij₂, q₂⟩) :
    q₁.parts = q₂.parts := by
  rcases ij₁ with ⟨a₁, b₁⟩
  rcases ij₂ with ⟨a₂, b₂⟩
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Sigma.mk.inj h).1
  cases eq_of_heq (Sigma.mk.inj h).2
  rfl

private lemma sigma_partition_ext {i₁ i₂ k₁ k₂ : ℕ} {q₁ : i₁.Partition} {q₂ : i₂.Partition}
    (hi : i₁ = i₂) (hk : k₁ = k₂) (hp : q₁.parts = q₂.parts) :
    (⟨(i₁, k₁), q₁⟩ : Σ ij : ℕ × ℕ, ij.1.Partition) = ⟨(i₂, k₂), q₂⟩ := by
  subst hi; subst hk
  exact congrArg (Sigma.mk _) (Nat.Partition.ext hp)

private lemma restrictedLe_succ_sum {R : Type*} [CommRing R] (P : ℕ → Prop) [DecidablePred P]
    {N : ℕ} (hN : P (N + 1)) (z : R) (n : ℕ) :
    (∑ p ∈ restrictedLe P (N + 1) n, z ^ p.parts.card) =
      ∑ ij ∈ Finset.antidiagonal n,
        (∑ q ∈ restrictedLe P N ij.1, z ^ q.parts.card) *
          (if (N + 1) ∣ ij.2 then z ^ (ij.2 / (N + 1)) else 0) := by
  let S : Finset ((ij : ℕ × ℕ) × ij.1.Partition) :=
    (Finset.antidiagonal n).sigma fun ij ↦
      if (N + 1) ∣ ij.2 then restrictedLe P N ij.1 else ∅
  have hS : (∑ ij ∈ Finset.antidiagonal n,
        (∑ q ∈ restrictedLe P N ij.1, z ^ q.parts.card) *
          (if (N + 1) ∣ ij.2 then z ^ (ij.2 / (N + 1)) else 0)) =
      ∑ x ∈ S, z ^ (x.2.parts.card + x.1.2 / (N + 1)) := by
    rw [Finset.sum_sigma]
    refine Finset.sum_congr rfl fun ij _ ↦ ?_
    split_ifs with hdvd
    · rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun q _ ↦ ?_; dsimp only; rw [pow_add]
    · simp
  rw [hS]
  refine Finset.sum_bij (fun p _ ↦
      let k := (N + 1) * p.parts.count (N + 1)
      let q : (n - k).Partition :=
        { parts := p.parts.filter (· ≠ N + 1)
          parts_pos := fun ha ↦ p.parts_pos (Multiset.mem_of_mem_filter ha)
          parts_sum := (count_mul_le_parts_sum p (N + 1)).2 }
      ⟨(n - k, k), q⟩) ?_ ?_ ?_ ?_
  · intro p hp
    simp only [restrictedLe, restricted, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    have hle := (count_mul_le_parts_sum p (N + 1)).1
    rw [Finset.mem_sigma, Finset.mem_antidiagonal]
    dsimp only
    simp only [dvd_mul_right, ↓reduceIte]
    refine ⟨by omega, ?_⟩
    simp only [restrictedLe, restricted, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun a ha ↦ hp.1 a (Multiset.mem_of_mem_filter ha), fun a ha ↦ ?_⟩
    have ha' := Multiset.mem_filter.mp ha
    have ha_le := hp.2 a ha'.1
    omega
  · intro p₁ _ p₂ _ heq
    have hc_eq : p₁.parts.count (N + 1) = p₂.parts.count (N + 1) :=
      Nat.eq_of_mul_eq_mul_left (Nat.succ_pos N) (congrArg (Prod.snd ∘ Sigma.fst) heq)
    have hparts_flt := sigma_partition_parts_eq heq
    dsimp only at hparts_flt
    apply _root_.Nat.Partition.ext
    rw [← Multiset.filter_add_not (· = N + 1) p₁.parts,
      ← Multiset.filter_add_not (· = N + 1) p₂.parts,
      parts_filter_eq_replicate, parts_filter_eq_replicate, hc_eq, hparts_flt]
  · rintro ⟨⟨i, k⟩, q⟩ hx
    rw [Finset.mem_sigma, Finset.mem_antidiagonal] at hx
    rcases hx with ⟨hik, hq_mem⟩
    dsimp only at hik hq_mem
    by_cases hdvd : (N + 1) ∣ k
    · simp only [hdvd, ↓reduceIte, restrictedLe, restricted, Finset.mem_filter, Finset.mem_univ,
        true_and] at hq_mem
      let j := k / (N + 1)
      have hkj : k = (N + 1) * j := (Nat.mul_div_cancel' hdvd).symm
      let p : n.Partition :=
        { parts := q.parts + Multiset.replicate j (N + 1)
          parts_pos := by
            intro a ha
            rcases Multiset.mem_add.mp ha with haq | har
            · exact q.parts_pos haq
            · rw [(Multiset.mem_replicate.mp har).2]; omega
          parts_sum := by
            rw [Multiset.sum_add, q.parts_sum, Multiset.sum_replicate, smul_eq_mul, mul_comm,
              ← hkj, hik] }
      have hp_mem : p ∈ restrictedLe P (N + 1) n := by
        simp only [restrictedLe, restricted, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨fun a ha ↦ ?_, fun a ha ↦ ?_⟩
        · rcases Multiset.mem_add.mp ha with haq | har
          · exact hq_mem.1 a haq
          · rw [(Multiset.mem_replicate.mp har).2]; exact hN
        · rcases Multiset.mem_add.mp ha with haq | har
          · exact (hq_mem.2 a haq).trans (Nat.le_succ N)
          · rw [(Multiset.mem_replicate.mp har).2]
      have hnot : N + 1 ∉ q.parts := fun hmem ↦ by have := hq_mem.2 (N + 1) hmem; omega
      have hcount : p.parts.count (N + 1) = j := by simp [p, hnot]
      have hflt_q : q.parts.filter (· ≠ N + 1) = q.parts :=
        Multiset.filter_eq_self.mpr fun a ha h ↦ hnot (h ▸ ha)
      have hflt_r : (Multiset.replicate j (N + 1)).filter (· ≠ N + 1) = 0 :=
        Multiset.filter_eq_nil.mpr fun a ha ↦ by
          simpa using (Multiset.mem_replicate.mp ha).2
      have hflt : p.parts.filter (· ≠ N + 1) = q.parts := by
        simp only [p, Multiset.filter_add, hflt_q, hflt_r, add_zero]
      refine ⟨p, hp_mem, ?_⟩
      exact sigma_partition_ext (by rw [hcount, ← hkj]; omega) (by rw [hcount, ← hkj]) hflt
    · simp only [hdvd, ↓reduceIte] at hq_mem; exact absurd hq_mem (Finset.notMem_empty _)
  · intro p _
    dsimp only
    have hcard : p.parts.card = (p.parts.filter (· ≠ N + 1)).card + p.parts.count (N + 1) := by
      have h := congrArg Multiset.card (Multiset.filter_add_not (· = N + 1) p.parts).symm
      rw [parts_filter_eq_replicate, Multiset.card_add, Multiset.card_replicate, add_comm] at h
      exact h
    rw [Nat.mul_div_cancel_left _ (Nat.succ_pos N), ← hcard]

private lemma hasSum_cauchy_antidiagonal {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {f g : ℕ → 𝕜} {A B : 𝕜} (hf : HasSum f A) (hg : HasSum g B)
    (hfn : Summable fun n ↦ ‖f n‖) (hgn : Summable fun n ↦ ‖g n‖) :
    HasSum (fun n ↦ ∑ kl ∈ Finset.antidiagonal n, f kl.1 * g kl.2) (A * B) := by
  have hsum := summable_sum_mul_antidiagonal_of_summable_mul (summable_mul_of_summable_norm hfn hgn)
  have heq : A * B = ∑' n, ∑ kl ∈ Finset.antidiagonal n, f kl.1 * g kl.2 := by
    rw [← hf.tsum_eq, ← hg.tsum_eq]
    exact tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hfn hgn
  rw [heq]; exact hsum.hasSum

private lemma hasSum_single_part_pow {𝕜 : Type*} [NormedField 𝕜]
    {m : ℕ} (hm : 1 ≤ m) {z q : 𝕜} (hzt : ‖z * q ^ m‖ < 1) :
    HasSum (fun k : ℕ ↦ (if m ∣ k then z ^ (k / m) else 0) * q ^ k) (1 - z * q ^ m)⁻¹ := by
  have hgeom : HasSum (fun j : ℕ ↦ (z * q ^ m) ^ j) (1 - z * q ^ m)⁻¹ := by
    simpa only [Ring.inverse_eq_inv'] using hasSum_geometric_of_norm_lt_one hzt
  have hinj : Function.Injective (fun j : ℕ ↦ m * j) := mul_right_injective₀ (by omega)
  have hsup : ∀ k : ℕ, k ∉ Set.range (fun j : ℕ ↦ m * j) →
      (if m ∣ k then z ^ (k / m) else 0) * q ^ k = 0 := fun k hk ↦ by
    have hndvd : ¬ m ∣ k := fun ⟨j, hj⟩ ↦ hk ⟨j, hj.symm⟩
    simp only [hndvd, ↓reduceIte, zero_mul]
  rw [← hinj.hasSum_iff hsup]
  refine hgeom.congr_fun fun j ↦ ?_
  simp only [Function.comp_apply, dvd_mul_right, ↓reduceIte,
    Nat.mul_div_cancel_left j hm, mul_pow, pow_mul]

private lemma mul_pow_succ_eq {M : Type*} [CommMonoid M] (z q : M) (k : ℕ) :
    z * q ^ (k + 1) = (z * q) * q ^ k := by
  rw [pow_add, pow_one, mul_comm (q ^ k) q, ← mul_assoc]

private lemma norm_pow_succ_mul_lt_one {𝕜 : Type*} [NormedField 𝕜] {z q : 𝕜}
    (hq : ‖q‖ < 1) (hzq : ‖z * q‖ < 1) (k : ℕ) : ‖z * q ^ (k + 1)‖ < 1 := by
  rw [mul_pow_succ_eq, norm_mul, norm_pow]
  exact (mul_le_of_le_one_right (norm_nonneg (z * q))
    (pow_le_one₀ (norm_nonneg q) hq.le)).trans_lt hzq

private lemma one_sub_norm_mul_le_norm_one_sub_pow_succ {𝕜 : Type*} [NormedField 𝕜] {z q : 𝕜}
    (hq : ‖q‖ < 1) (hzq : ‖z * q‖ < 1) (k : ℕ) :
    1 - ‖z * q‖ ≤ ‖1 - z * q ^ (k + 1)‖ ∧ 1 - z * q ^ (k + 1) ≠ 0 := by
  have hle : ‖z * q ^ (k + 1)‖ ≤ ‖z * q‖ := by
    rw [mul_pow_succ_eq, norm_mul, norm_pow]
    exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg q) hq.le)
  have h1 := norm_sub_norm_le (1 : 𝕜) (z * q ^ (k + 1))
  rw [norm_one] at h1
  refine ⟨by linarith, fun h ↦ ?_⟩
  rw [h, norm_zero] at h1
  linarith

private lemma hasSum_restrictedLe_real {𝕜 : Type*} [NormedField 𝕜]
    (P : ℕ → Prop) [DecidablePred P] (N : ℕ) {z q : 𝕜} (hq : ‖q‖ < 1) (hzq : ‖z * q‖ < 1) :
    HasSum (fun n : ℕ ↦ (∑ p ∈ restrictedLe P N n, ‖z‖ ^ p.parts.card) * ‖q‖ ^ n)
      (∏ k ∈ Finset.range N, if P (k + 1) then (1 - ‖z‖ * ‖q‖ ^ (k + 1))⁻¹ else 1) := by
  have hqn : ‖‖q‖‖ < 1 := by rwa [Real.norm_of_nonneg (norm_nonneg q)]
  have hzq' : ‖‖z‖ * ‖q‖‖ < 1 := by
    rwa [Real.norm_of_nonneg (mul_nonneg (norm_nonneg z) (norm_nonneg q)), ← norm_mul]
  induction N with
  | zero =>
    simp only [Finset.prod_range_zero]
    refine (hasSum_ite_eq 0 (1 : ℝ)).congr_fun fun n ↦ ?_
    rw [restrictedLe_zero_right]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · simp [hn.ne']
  | succ N ih =>
    rw [Finset.prod_range_succ]
    by_cases hN : P (N + 1)
    · have h1R := hasSum_single_part_pow (𝕜 := ℝ) (Nat.succ_pos N)
        (norm_pow_succ_mul_lt_one hqn hzq' N)
      have hihR_norm : Summable fun n : ℕ ↦
          ‖(∑ p ∈ restrictedLe P N n, ‖z‖ ^ p.parts.card) * ‖q‖ ^ n‖ :=
        ih.summable.congr fun _ ↦
          (Real.norm_of_nonneg (mul_nonneg (Finset.sum_nonneg fun _ _ ↦ by positivity)
            (pow_nonneg (norm_nonneg q) _))).symm
      have h1R_norm : Summable fun k : ℕ ↦
          ‖(if N + 1 ∣ k then ‖z‖ ^ (k / (N + 1)) else 0) * ‖q‖ ^ k‖ :=
        h1R.summable.congr fun _ ↦
          (Real.norm_of_nonneg (mul_nonneg (by split_ifs <;> positivity)
            (pow_nonneg (norm_nonneg q) _))).symm
      simp only [hN, ↓reduceIte]
      refine (hasSum_cauchy_antidiagonal ih h1R hihR_norm h1R_norm).congr_fun fun n ↦ ?_
      rw [restrictedLe_succ_sum P hN, Finset.sum_mul]
      refine Finset.sum_congr rfl fun ij hij ↦ ?_
      rw [← Finset.mem_antidiagonal.mp hij, pow_add]; ring
    · simp only [hN, ↓reduceIte, mul_one]
      exact ih.congr_fun fun n ↦ by rw [restrictedLe_succ_of_not P hN]

private lemma hasSum_restrictedLe {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    (P : ℕ → Prop) [DecidablePred P] (N : ℕ) {z q : 𝕜} (hq : ‖q‖ < 1) (hzq : ‖z * q‖ < 1) :
    HasSum (fun n : ℕ ↦ (∑ p ∈ restrictedLe P N n, z ^ p.parts.card) * q ^ n)
      (∏ k ∈ Finset.range N, if P (k + 1) then (1 - z * q ^ (k + 1))⁻¹ else 1) := by
  induction N with
  | zero =>
    simp only [Finset.prod_range_zero]
    refine (hasSum_ite_eq 0 (1 : 𝕜)).congr_fun fun n ↦ ?_
    rw [restrictedLe_zero_right]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · simp [hn.ne']
  | succ N ih =>
    rw [Finset.prod_range_succ]
    by_cases hN : P (N + 1)
    · have hqn : ‖‖q‖‖ < 1 := by rwa [Real.norm_of_nonneg (norm_nonneg q)]
      have hzq' : ‖‖z‖ * ‖q‖‖ < 1 := by
        rwa [Real.norm_of_nonneg (mul_nonneg (norm_nonneg z) (norm_nonneg q)), ← norm_mul]
      have hihR := (hasSum_restrictedLe_real P N hq hzq).summable
      have h1R := (hasSum_single_part_pow (𝕜 := ℝ) (Nat.succ_pos N)
        (norm_pow_succ_mul_lt_one hqn hzq' N)).summable
      have h1K := hasSum_single_part_pow (𝕜 := 𝕜) (Nat.succ_pos N)
        (norm_pow_succ_mul_lt_one hq hzq N)
      have hihK_norm : Summable fun n : ℕ ↦
          ‖(∑ p ∈ restrictedLe P N n, z ^ p.parts.card) * q ^ n‖ :=
        hihR.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ by
          rw [norm_mul, norm_pow]
          exact mul_le_mul_of_nonneg_right ((norm_sum_le _ _).trans_eq
            (Finset.sum_congr rfl fun p _ ↦ norm_pow z _)) (pow_nonneg (norm_nonneg q) n)
      have h1K_norm : Summable fun k : ℕ ↦
          ‖(if N + 1 ∣ k then z ^ (k / (N + 1)) else 0) * q ^ k‖ :=
        h1R.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun k ↦ by
          rw [norm_mul, norm_pow]
          refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (norm_nonneg q) k)
          split_ifs <;> simp [norm_pow]
      simp only [hN, ↓reduceIte]
      refine (hasSum_cauchy_antidiagonal ih h1K hihK_norm h1K_norm).congr_fun fun n ↦ ?_
      rw [restrictedLe_succ_sum P hN, Finset.sum_mul]
      refine Finset.sum_congr rfl fun ij hij ↦ ?_
      rw [← Finset.mem_antidiagonal.mp hij, pow_add]; ring
    · simp only [hN, ↓reduceIte, mul_one]
      exact ih.congr_fun fun n ↦ by rw [restrictedLe_succ_of_not P hN]

private lemma prod_restrictedLe_le_exp {𝕜 : Type*} [NormedField 𝕜] (P : ℕ → Prop) [DecidablePred P]
    {z q : 𝕜} (hq : ‖q‖ < 1) (hzq : ‖z * q‖ < 1) (N : ℕ) :
    (∏ k ∈ Finset.range N, if P (k + 1) then (1 - ‖z‖ * ‖q‖ ^ (k + 1))⁻¹ else 1) ≤
      Real.exp (‖z * q‖ / ((1 - ‖z * q‖) * (1 - ‖q‖))) := by
  have h1zq : 0 < 1 - ‖z * q‖ := sub_pos.mpr hzq
  have h1q : 0 < 1 - ‖q‖ := sub_pos.mpr hq
  have hle_eq : ∀ k : ℕ, ‖z‖ * ‖q‖ ^ (k + 1) = ‖z * q‖ * ‖q‖ ^ k := fun k ↦ by
    rw [mul_pow_succ_eq, norm_mul]
  have hbound : ∀ k : ℕ, ‖z‖ * ‖q‖ ^ (k + 1) ≤ ‖z * q‖ := fun k ↦ by
    rw [hle_eq]; exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg q) hq.le)
  have hfac : ∀ k : ℕ,
      (if P (k + 1) then (1 - ‖z‖ * ‖q‖ ^ (k + 1))⁻¹ else 1) ≤
        Real.exp (‖z * q‖ * ‖q‖ ^ k / (1 - ‖z * q‖)) := fun k ↦ by
    split_ifs
    · have hpos : 0 < 1 - ‖z‖ * ‖q‖ ^ (k + 1) := by linarith [hbound k]
      calc (1 - ‖z‖ * ‖q‖ ^ (k + 1))⁻¹
          = 1 + (‖z‖ * ‖q‖ ^ (k + 1)) / (1 - ‖z‖ * ‖q‖ ^ (k + 1)) := by
            field_simp [hpos.ne']; ring
        _ ≤ 1 + (‖z * q‖ * ‖q‖ ^ k) / (1 - ‖z * q‖) := by
            rw [hle_eq k]
            gcongr
            rw [← hle_eq k]; linarith [hbound k]
        _ ≤ Real.exp (‖z * q‖ * ‖q‖ ^ k / (1 - ‖z * q‖)) := by
            rw [add_comm]; exact Real.add_one_le_exp _
    · exact Real.one_le_exp (by positivity)
  have hnn : ∀ k : ℕ, 0 ≤ if P (k + 1) then (1 - ‖z‖ * ‖q‖ ^ (k + 1))⁻¹ else 1 := fun k ↦ by
    split_ifs <;> [exact inv_nonneg.mpr (by linarith [hbound k]); exact zero_le_one]
  calc (∏ k ∈ Finset.range N, if P (k + 1) then (1 - ‖z‖ * ‖q‖ ^ (k + 1))⁻¹ else 1)
      ≤ ∏ k ∈ Finset.range N, Real.exp (‖z * q‖ * ‖q‖ ^ k / (1 - ‖z * q‖)) := by
        gcongr with k
        · exact fun k _ ↦ hnn k
        · exact hfac k
    _ = Real.exp (∑ k ∈ Finset.range N, ‖z * q‖ * ‖q‖ ^ k / (1 - ‖z * q‖)) :=
        (Real.exp_sum (Finset.range N) _).symm
    _ ≤ Real.exp (‖z * q‖ / ((1 - ‖z * q‖) * (1 - ‖q‖))) := by
        apply Real.exp_le_exp.mpr
        have hsum_eq : (∑ k ∈ Finset.range N, ‖z * q‖ * ‖q‖ ^ k / (1 - ‖z * q‖)) =
            (‖z * q‖ / (1 - ‖z * q‖)) * ∑ k ∈ Finset.range N, ‖q‖ ^ k := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
        have hgeom : (∑ k ∈ Finset.range N, ‖q‖ ^ k) ≤ (1 - ‖q‖)⁻¹ := by
          rw [← tsum_geometric_of_lt_one (norm_nonneg q) hq]
          exact (summable_geometric_of_lt_one (norm_nonneg q) hq).sum_le_tsum (Finset.range N)
            fun _ _ ↦ pow_nonneg (norm_nonneg q) _
        rw [hsum_eq]
        refine (mul_le_mul_of_nonneg_left hgeom (div_nonneg (norm_nonneg _) h1zq.le)).trans_eq ?_
        field_simp [h1zq.ne', h1q.ne']

private lemma summable_real_restricted_parts_card_pow {𝕜 : Type*} [NormedField 𝕜]
    (P : ℕ → Prop) [DecidablePred P] {z q : 𝕜} (hq : ‖q‖ < 1) (hzq : ‖z * q‖ < 1) :
    Summable fun n : ℕ ↦ (∑ p ∈ restricted n P, ‖z‖ ^ p.parts.card) * ‖q‖ ^ n := by
  refine summable_of_sum_le (c := Real.exp (‖z * q‖ / ((1 - ‖z * q‖) * (1 - ‖q‖))))
    (fun n ↦ mul_nonneg (Finset.sum_nonneg fun _ _ ↦ by positivity) (pow_nonneg (norm_nonneg q) n))
    fun s ↦ ?_
  let N := s.sup id
  have htrunc := hasSum_restrictedLe_real P N hq hzq
  calc ∑ n ∈ s, (∑ p ∈ restricted n P, ‖z‖ ^ p.parts.card) * ‖q‖ ^ n
      = ∑ n ∈ s, (∑ p ∈ restrictedLe P N n, ‖z‖ ^ p.parts.card) * ‖q‖ ^ n :=
        Finset.sum_congr rfl fun n hn ↦ by
          have hle : n ≤ N := Finset.le_sup (f := id) hn
          rw [restrictedLe_eq_restricted_of_le P hle]
    _ ≤ ∏ k ∈ Finset.range N, if P (k + 1) then (1 - ‖z‖ * ‖q‖ ^ (k + 1))⁻¹ else 1 := by
        rw [← htrunc.tsum_eq]
        exact htrunc.summable.sum_le_tsum s fun n _ ↦
          mul_nonneg (Finset.sum_nonneg fun _ _ ↦ by positivity) (pow_nonneg (norm_nonneg q) n)
    _ ≤ Real.exp (‖z * q‖ / ((1 - ‖z * q‖) * (1 - ‖q‖))) :=
        prod_restrictedLe_le_exp P hq hzq N

/-- Absolute summability of the bivariate restricted-partition generating series
`∑' n, (∑ p ∈ restricted n P, z ^ p.parts.card) * q ^ n` for `‖q‖ < 1` and `‖z * q‖ < 1`
in any normed field `𝕜`. -/
theorem summable_norm_restricted_parts_card_pow {𝕜 : Type*} [NormedField 𝕜]
    (P : ℕ → Prop) [DecidablePred P] {z q : 𝕜} (hq : ‖q‖ < 1) (hzq : ‖z * q‖ < 1) :
    Summable fun n : ℕ ↦ ‖(∑ p ∈ restricted n P, z ^ p.parts.card) * q ^ n‖ :=
  (summable_real_restricted_parts_card_pow P hq hzq).of_nonneg_of_le
    (fun _ ↦ norm_nonneg _) fun n ↦ by
      rw [norm_mul, norm_pow]
      exact mul_le_mul_of_nonneg_right ((norm_sum_le _ _).trans_eq
        (Finset.sum_congr rfl fun p _ ↦ norm_pow z _)) (pow_nonneg (norm_nonneg q) n)

/-- Summability of the bivariate restricted-partition generating series
`∑' n, (∑ p ∈ restricted n P, z ^ p.parts.card) * q ^ n` for `‖q‖ < 1` and `‖z * q‖ < 1`
in any complete normed field `𝕜`. -/
theorem summable_restricted_parts_card_pow {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    (P : ℕ → Prop) [DecidablePred P] {z q : 𝕜} (hq : ‖q‖ < 1) (hzq : ‖z * q‖ < 1) :
    Summable fun n : ℕ ↦ (∑ p ∈ restricted n P, z ^ p.parts.card) * q ^ n :=
  (summable_norm_restricted_parts_card_pow P hq hzq).of_norm

private lemma multipliable_restricted_tprod {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    (P : ℕ → Prop) [DecidablePred P] {z q : 𝕜} (hq : ‖q‖ < 1) (hzq : ‖z * q‖ < 1) :
    Multipliable fun k : ℕ ↦ if P (k + 1) then (1 - z * q ^ (k + 1))⁻¹ else 1 := by
  have h1zq : 0 < 1 - ‖z * q‖ := sub_pos.mpr hzq
  have hsum : Summable fun k : ℕ ↦
      ‖(if P (k + 1) then (1 - z * q ^ (k + 1))⁻¹ else 1) - 1‖ := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
      ((summable_geometric_of_lt_one (norm_nonneg q) hq).mul_left (‖z * q‖ / (1 - ‖z * q‖)))
    split_ifs
    · obtain ⟨hden, hne⟩ := one_sub_norm_mul_le_norm_one_sub_pow_succ hq hzq k
      have heq : (1 - z * q ^ (k + 1))⁻¹ - 1 = z * q ^ (k + 1) / (1 - z * q ^ (k + 1)) := by
        field_simp [hne]; ring
      rw [heq, norm_div]
      calc ‖z * q ^ (k + 1)‖ / ‖1 - z * q ^ (k + 1)‖
          = ‖z * q‖ * ‖q‖ ^ k / ‖1 - z * q ^ (k + 1)‖ := by
            rw [mul_pow_succ_eq, norm_mul, norm_pow]
        _ ≤ ‖z * q‖ * ‖q‖ ^ k / (1 - ‖z * q‖) := div_le_div_of_nonneg_left (by positivity) h1zq hden
        _ = ‖z * q‖ / (1 - ‖z * q‖) * ‖q‖ ^ k := by ring
    · simp only [sub_self, norm_zero]
      exact mul_nonneg (div_nonneg (norm_nonneg _) h1zq.le) (pow_nonneg (norm_nonneg q) k)
  simpa only [add_sub_cancel] using multipliable_one_add_of_summable hsum

/-- Unconditional `HasProd` infinite-product identity for the bivariate restricted-partition
generating function when `‖q‖ < 1` and `‖z * q‖ < 1` in any complete normed field `𝕜`. -/
theorem hasProd_restricted_parts_card_pow {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    (P : ℕ → Prop) [DecidablePred P] {z q : 𝕜} (hq : ‖q‖ < 1) (hzq : ‖z * q‖ < 1) :
    HasProd (fun k : ℕ ↦ if P (k + 1) then (1 - z * q ^ (k + 1))⁻¹ else 1)
      (∑' n : ℕ, (∑ p ∈ restricted n P, z ^ p.parts.card) * q ^ n) := by
  rw [(multipliable_restricted_tprod P hq hzq).hasProd_iff_tendsto_nat]
  have hbound := summable_real_restricted_parts_card_pow P hq hzq
  have htend : Filter.Tendsto
      (fun N : ℕ ↦ ∑' n : ℕ, (∑ p ∈ restrictedLe P N n, z ^ p.parts.card) * q ^ n)
      Filter.atTop
      (nhds (∑' n : ℕ, (∑ p ∈ restricted n P, z ^ p.parts.card) * q ^ n)) := by
    refine tendsto_tsum_of_dominated_convergence hbound (fun n ↦ ?_)
      (Filter.Eventually.of_forall ?_)
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop n] with N hN
      rw [restrictedLe_eq_restricted_of_le P hN]
    · intro N n
      rw [norm_mul, norm_pow]
      refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (norm_nonneg q) n)
      calc ‖∑ p ∈ restrictedLe P N n, z ^ p.parts.card‖
          ≤ ∑ p ∈ restrictedLe P N n, ‖z‖ ^ p.parts.card :=
            (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun p _ ↦ norm_pow z _)
        _ ≤ ∑ p ∈ restricted n P, ‖z‖ ^ p.parts.card :=
            Finset.sum_le_sum_of_subset_of_nonneg (restrictedLe_subset P N n)
              fun _ _ _ ↦ by positivity
  exact htend.congr fun N ↦ (hasSum_restrictedLe P N hq hzq).tsum_eq

/-- **Bivariate restricted-partition generating function**: for `‖q‖ < 1` and `‖z * q‖ < 1`
in any complete normed field `𝕜`,
`∑' n, (∑ p ∈ restricted n P, z ^ p.parts.card) * q ^ n =`
`∏' k, if P (k + 1) then (1 - z * q ^ (k + 1))⁻¹ else 1`. -/
theorem tsum_restricted_parts_card_pow_eq_tprod {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    (P : ℕ → Prop) [DecidablePred P] {z q : 𝕜} (hq : ‖q‖ < 1) (hzq : ‖z * q‖ < 1) :
    (∑' n : ℕ, (∑ p ∈ restricted n P, z ^ p.parts.card) * q ^ n) =
      ∏' k : ℕ, if P (k + 1) then (1 - z * q ^ (k + 1))⁻¹ else 1 :=
  (hasProd_restricted_parts_card_pow P hq hzq).tprod_eq.symm

private lemma card_filter_parts_card_le_eq_card_restricted (n m : ℕ) :
    #(Finset.univ.filter fun p : n.Partition ↦ p.parts.card ≤ m) =
      #(restricted n (· ≤ m)) := by
  refine Finset.card_bij (fun p _ ↦ p.conjugate) ?_ ?_ ?_
  · intro p hp
    rw [Finset.mem_filter] at hp
    rw [restricted, Finset.mem_filter]
    exact ⟨Finset.mem_univ _, fun a ha ↦
      (le_largestPart_of_mem ha).trans (by rw [largestPart_conjugate]; exact hp.2)⟩
  · intro p₁ _ p₂ _ heq
    simpa only [conjugate_conjugate] using congrArg conjugate heq
  · intro q hq
    rw [restricted, Finset.mem_filter] at hq
    refine ⟨q.conjugate, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, conjugate_conjugate q⟩
    rw [card_conjugate_parts]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · exact hq.2 q.largestPart (largestPart_mem_parts hn q)

/-- Summability of the generating series for partitions with at most `m` parts when `‖q‖ < 1`. -/
theorem summable_card_parts_le_mul_pow {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {q : 𝕜} (hq : ‖q‖ < 1) (m : ℕ) :
    Summable fun n : ℕ ↦
      (#(Finset.univ.filter fun p : n.Partition ↦ p.parts.card ≤ m) : 𝕜) * q ^ n := by
  refine (summable_restricted_parts_card_pow (𝕜 := 𝕜) (· ≤ m) (z := 1) hq
    (by simpa using hq)).congr fun n ↦ ?_
  simp [card_filter_parts_card_le_eq_card_restricted]

/-- Generating function for partitions with at most `m` parts (`tsum` form): for `‖q‖ < 1` in any
complete normed field `𝕜`,
`∑' n, (#(Finset.univ.filter fun p : n.Partition ↦ p.parts.card ≤ m) : 𝕜) * q ^ n = (q; q)_m⁻¹`. -/
theorem tsum_card_parts_le_mul_pow {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {q : 𝕜} (hq : ‖q‖ < 1) (m : ℕ) :
    (∑' n : ℕ, (#(Finset.univ.filter fun p : n.Partition ↦ p.parts.card ≤ m) : 𝕜) * q ^ n) =
      (TauCeti.qPochhammer q q m)⁻¹ := by
  have h := tsum_restricted_parts_card_pow_eq_tprod (𝕜 := 𝕜) (· ≤ m) (z := 1) hq
    (by simpa using hq)
  simp only [one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, one_mul,
    ← card_filter_parts_card_le_eq_card_restricted] at h
  rw [h, tprod_eq_prod (s := Finset.range m) fun k hk ↦ by
      rw [Finset.mem_range] at hk; simp only [show ¬ k + 1 ≤ m by omega, ↓reduceIte]]
  rw [TauCeti.qPochhammer_def, ← Finset.prod_inv_distrib]
  refine Finset.prod_congr rfl fun k hk ↦ ?_
  rw [Finset.mem_range] at hk
  simp only [show k + 1 ≤ m by omega, ↓reduceIte]
  rw [pow_add, pow_one, mul_comm (q ^ k) q]

/-- Generating function for partitions with at most `m` parts (`HasSum` form). -/
theorem hasSum_card_parts_le_mul_pow {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {q : 𝕜} (hq : ‖q‖ < 1) (m : ℕ) :
    HasSum
      (fun n : ℕ ↦ (#(Finset.univ.filter fun p : n.Partition ↦ p.parts.card ≤ m) : 𝕜) * q ^ n)
      (TauCeti.qPochhammer q q m)⁻¹ :=
  tsum_card_parts_le_mul_pow hq m ▸ (summable_card_parts_le_mul_pow hq m).hasSum

private lemma qPochhammer_norm_inv_le_qPochhammerInf {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (m : ℕ) : (TauCeti.qPochhammer r r m)⁻¹ ≤ (TauCeti.qPochhammerInf r r)⁻¹ := by
  have hr_norm : ‖r‖ < 1 := by rwa [Real.norm_of_nonneg hr0]
  have hinf_pos : 0 < TauCeti.qPochhammerInf r r := by
    have hne := TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hr_norm hr_norm
    have hle : 0 ≤ TauCeti.qPochhammerInf r r :=
      ge_of_tendsto (TauCeti.tendsto_qPochhammer hr_norm r)
        (Filter.Eventually.of_forall fun k ↦ (TauCeti.qPochhammer_pos hr1 hr0 hr1.le k).le)
    exact lt_of_le_of_ne hle hne.symm
  have hrem_le : TauCeti.qPochhammerInf (r * r ^ m) r ≤ 1 := by
    refine le_of_tendsto (TauCeti.tendsto_qPochhammer hr_norm (r * r ^ m))
      (Filter.Eventually.of_forall fun k ↦ ?_)
    rw [TauCeti.qPochhammer_def]
    have hfac : ∀ j : ℕ, 0 ≤ 1 - (r * r ^ m) * r ^ j ∧ 1 - (r * r ^ m) * r ^ j ≤ 1 := fun j ↦ by
      have h1 : r ^ m ≤ 1 := pow_le_one₀ hr0 hr1.le
      have h2 : r ^ j ≤ 1 := pow_le_one₀ hr0 hr1.le
      have h3 : (r * r ^ m) * r ^ j ≤ 1 :=
        (mul_le_of_le_one_right (mul_nonneg hr0 (pow_nonneg hr0 m)) h2).trans
          ((mul_le_of_le_one_right hr0 h1).trans hr1.le)
      exact ⟨by linarith, sub_le_self _ (mul_nonneg (mul_nonneg hr0 (pow_nonneg hr0 m))
        (pow_nonneg hr0 j))⟩
    suffices h : 0 ≤ (∏ j ∈ Finset.range k, (1 - (r * r ^ m) * r ^ j)) ∧
        (∏ j ∈ Finset.range k, (1 - (r * r ^ m) * r ^ j)) ≤ 1 from h.2
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.prod_range_succ]
      exact ⟨mul_nonneg ih.1 (hfac k).1,
        (mul_le_of_le_one_right ih.1 (hfac k).2).trans ih.2⟩
  have hinf_le : TauCeti.qPochhammerInf r r ≤ TauCeti.qPochhammer r r m := by
    rw [TauCeti.qPochhammerInf_eq_qPochhammer_mul hr_norm r m]
    exact mul_le_of_le_one_right (TauCeti.qPochhammer_pos hr1 hr0 hr1.le m).le hrem_le
  exact inv_anti₀ hinf_pos hinf_le

private lemma summable_norm_pow_sq_mul_pow {𝕜 : Type*} [NormedField 𝕜]
    {q : 𝕜} (hq : ‖q‖ < 1) (z : 𝕜) : Summable fun m : ℕ ↦ ‖z‖ ^ m * ‖q‖ ^ (m ^ 2) := by
  have hlim : Filter.Tendsto (fun m : ℕ ↦ ‖z‖ * ‖q‖ ^ (2 * m + 1)) Filter.atTop (nhds 0) := by
    have hq2 : ‖q ^ 2‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq two_ne_zero
    have hpow : Filter.Tendsto (fun m : ℕ ↦ ‖q‖ ^ (2 * m + 1)) Filter.atTop (nhds 0) := by
      have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg (q ^ 2)) hq2).mul_const ‖q‖
      rw [zero_mul] at ht
      exact ht.congr fun m ↦ by rw [norm_pow, ← pow_mul, ← pow_succ]
    simpa only [mul_zero] using hpow.const_mul ‖z‖
  refine summable_of_ratio_norm_eventually_le (r := 1 / 2) (by norm_num) ?_
  filter_upwards [hlim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with m hm
  have hnn : 0 ≤ ‖z‖ ^ m * ‖q‖ ^ (m ^ 2) := by positivity
  have hnn1 : 0 ≤ ‖z‖ ^ (m + 1) * ‖q‖ ^ ((m + 1) ^ 2) := by positivity
  rw [Real.norm_of_nonneg hnn1, Real.norm_of_nonneg hnn,
    show (m + 1) ^ 2 = m ^ 2 + (2 * m + 1) by ring, pow_succ, pow_add]
  calc ‖z‖ ^ m * ‖z‖ * (‖q‖ ^ (m ^ 2) * ‖q‖ ^ (2 * m + 1))
      = (‖z‖ * ‖q‖ ^ (2 * m + 1)) * (‖z‖ ^ m * ‖q‖ ^ (m ^ 2)) := by ring
    _ ≤ (1 / 2) * (‖z‖ ^ m * ‖q‖ ^ (m ^ 2)) := mul_le_mul_of_nonneg_right hm.le hnn

private lemma sigma_nat_sub_heq {g : ℕ → ℕ} {m a b : ℕ} (hab : a = b)
    (ha : m ∈ (Finset.range (a + 1)).filter (fun j ↦ g j ≤ a))
    (hb : m ∈ (Finset.range (b + 1)).filter (fun j ↦ g j ≤ b)) :
    (⟨m, ha⟩ : ↥((Finset.range (a + 1)).filter (fun j ↦ g j ≤ a))) ≍
      (⟨m, hb⟩ : ↥((Finset.range (b + 1)).filter (fun j ↦ g j ≤ b))) := by
  subst hab; rfl

private def sigmaOffsetEquiv (g : ℕ → ℕ) (hg_ge : ∀ m : ℕ, m ≤ g m) :
    (Σ n : ℕ, ↥((Finset.range (n + 1)).filter (fun m ↦ g m ≤ n))) ≃ ℕ × ℕ where
  toFun x := (x.2.1, x.1 - g x.2.1)
  invFun p :=
    ⟨g p.1 + p.2, ⟨p.1, Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le ((hg_ge p.1).trans (Nat.le_add_right _ _))),
        Nat.le_add_right _ _⟩⟩⟩
  left_inv x := by
    rcases x with ⟨n, ⟨m, hm⟩⟩
    have hle : g m ≤ n := (Finset.mem_filter.mp hm).2
    exact Sigma.ext (Nat.add_sub_of_le hle) (sigma_nat_sub_heq (Nat.add_sub_of_le hle) _ hm)
  right_inv p := Prod.ext rfl (Nat.add_sub_cancel_left _ _)

private lemma summable_and_tsum_fiber_parts_card_pow {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    (F : ∀ n : ℕ, Finset (Nat.Partition n)) (g : ℕ → ℕ)
    (hmaps : ∀ n : ℕ, ∀ p ∈ F n,
      p.parts.card ∈ (Finset.range (n + 1)).filter (fun m ↦ g m ≤ n))
    (hcard : ∀ n m : ℕ, #(F n |>.filter fun p ↦ p.parts.card = m) =
      if g m ≤ n then #(Finset.univ.filter fun η : (n - g m).Partition ↦ η.parts.card ≤ m) else 0)
    (hg : ∀ m : ℕ, m ^ 2 ≤ g m) (hg_ge : ∀ m : ℕ, m ≤ g m) {q : 𝕜} (hq : ‖q‖ < 1) (z : 𝕜) :
    Summable (fun n : ℕ ↦ (∑ p ∈ F n, z ^ p.parts.card) * q ^ n) ∧
      (∑' n : ℕ, (∑ p ∈ F n, z ^ p.parts.card) * q ^ n) =
        ∑' m : ℕ, z ^ m * q ^ g m / TauCeti.qPochhammer q q m := by
  have hqn : ‖‖q‖‖ < 1 := by rwa [Real.norm_of_nonneg (norm_nonneg q)]
  let G : ℕ × ℕ → ℝ := fun p ↦
    (‖z‖ ^ p.1 * ‖q‖ ^ g p.1) *
      ((#(Finset.univ.filter fun η : p.2.Partition ↦ η.parts.card ≤ p.1) : ℝ) * ‖q‖ ^ p.2)
  have hG_nn : 0 ≤ G := fun p ↦ by dsimp [G]; positivity
  have hG_sum : Summable G := by
    rw [summable_prod_of_nonneg hG_nn]
    refine ⟨fun m ↦ ?_, ?_⟩
    · simpa [G] using (summable_card_parts_le_mul_pow (𝕜 := ℝ) hqn m).mul_left
        (‖z‖ ^ m * ‖q‖ ^ g m)
    · have hbound : ∀ m : ℕ, (∑' k : ℕ, G (m, k)) ≤
          (TauCeti.qPochhammerInf ‖q‖ ‖q‖)⁻¹ * (‖z‖ ^ m * ‖q‖ ^ (m ^ 2)) := fun m ↦ by
        dsimp only [G]
        rw [tsum_mul_left, tsum_card_parts_le_mul_pow (𝕜 := ℝ) hqn m, mul_comm]
        have hqpow : ‖q‖ ^ g m ≤ ‖q‖ ^ (m ^ 2) :=
          pow_le_pow_of_le_one (norm_nonneg q) hq.le (hg m)
        have hinv := qPochhammer_norm_inv_le_qPochhammerInf (norm_nonneg q) hq m
        have hinf_nn : 0 ≤ (TauCeti.qPochhammerInf ‖q‖ ‖q‖)⁻¹ := inv_nonneg.mpr <|
          ge_of_tendsto (TauCeti.tendsto_qPochhammer hqn ‖q‖)
            (Filter.Eventually.of_forall fun k ↦
              (TauCeti.qPochhammer_pos hq (norm_nonneg q) hq.le k).le)
        exact mul_le_mul hinv (mul_le_mul_of_nonneg_left hqpow (by positivity))
          (by positivity) hinf_nn
      exact Summable.of_nonneg_of_le (fun m ↦ tsum_nonneg fun _ ↦ hG_nn _) hbound
        ((summable_norm_pow_sq_mul_pow hq z).mul_left _)
  have hnat_le : ∀ N : ℕ, ‖(N : 𝕜)‖ ≤ (N : ℝ) := fun N ↦ by
    induction N with
    | zero => simp
    | succ N ih =>
      push_cast
      exact (norm_add_le _ _).trans (by rw [norm_one]; linarith)
  let Fprod : ℕ × ℕ → 𝕜 := fun p ↦
    (z ^ p.1 * q ^ g p.1) *
      ((#(Finset.univ.filter fun η : p.2.Partition ↦ η.parts.card ≤ p.1) : 𝕜) * q ^ p.2)
  have hprod : Summable Fprod := by
    refine (hG_sum.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun p ↦ ?_).of_norm
    dsimp only [G, Fprod]
    rw [norm_mul, norm_mul, norm_mul, norm_pow, norm_pow, norm_pow]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (hnat_le _) (pow_nonneg (norm_nonneg q) p.2))
      (mul_nonneg (pow_nonneg (norm_nonneg z) p.1) (pow_nonneg (norm_nonneg q) (g p.1)))
  have hsig : Summable fun x : Σ n : ℕ, ↥((Finset.range (n + 1)).filter (fun m ↦ g m ≤ n)) ↦
      Fprod (sigmaOffsetEquiv g hg_ge x) :=
    (sigmaOffsetEquiv g hg_ge).summable_iff.mpr hprod
  have hrow : ∀ n : ℕ, (∑ p ∈ F n, z ^ p.parts.card) * q ^ n =
      ∑' x : ↥((Finset.range (n + 1)).filter (fun m ↦ g m ≤ n)),
        Fprod (sigmaOffsetEquiv g hg_ge ⟨n, x⟩) := fun n ↦ by
    rw [tsum_fintype, ← Finset.sum_fiberwise_of_maps_to (hmaps n), Finset.sum_mul]
    refine Finset.sum_bij (fun m hm ↦
      (⟨m, hm⟩ : ↥((Finset.range (n + 1)).filter (fun m ↦ g m ≤ n)))) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro _ _ _ _ h; exact congrArg Subtype.val h
    · intro x _; exact ⟨x.1, x.2, rfl⟩
    · intro m hm
      have hgle : g m ≤ n := (Finset.mem_filter.mp hm).2
      have hconst : (∑ p ∈ (F n).filter (fun p ↦ p.parts.card = m), z ^ p.parts.card) =
          (#((F n).filter (fun p ↦ p.parts.card = m)) : 𝕜) * z ^ m := by
        calc (∑ p ∈ (F n).filter (fun p ↦ p.parts.card = m), z ^ p.parts.card)
            = ∑ _p ∈ (F n).filter (fun p ↦ p.parts.card = m), z ^ m :=
              Finset.sum_congr rfl fun p hp ↦ by rw [(Finset.mem_filter.mp hp).2]
          _ = (#((F n).filter (fun p ↦ p.parts.card = m)) : 𝕜) * z ^ m := by
              rw [Finset.sum_const, nsmul_eq_mul]
      rw [hconst, hcard n m]
      simp only [hgle, ↓reduceIte, Fprod, sigmaOffsetEquiv, Equiv.coe_fn_mk]
      conv_lhs => arg 2; rw [show n = g m + (n - g m) by omega, pow_add]
      rw [← mul_assoc, mul_left_comm (z ^ m * q ^ g m), ← mul_assoc, ← mul_assoc]
  constructor
  · exact hsig.sigma.congr fun n ↦ (hrow n).symm
  · calc (∑' n : ℕ, (∑ p ∈ F n, z ^ p.parts.card) * q ^ n)
        = ∑' n : ℕ, ∑' x : ↥((Finset.range (n + 1)).filter (fun m ↦ g m ≤ n)),
            Fprod (sigmaOffsetEquiv g hg_ge ⟨n, x⟩) := tsum_congr hrow
      _ = ∑' x : Σ n : ℕ, ↥((Finset.range (n + 1)).filter (fun m ↦ g m ≤ n)),
            Fprod (sigmaOffsetEquiv g hg_ge x) :=
          (hsig.tsum_sigma' fun _ ↦ Summable.of_finite).symm
      _ = ∑' p : ℕ × ℕ, Fprod p := (sigmaOffsetEquiv g hg_ge).tsum_eq Fprod
      _ = ∑' m : ℕ, ∑' k : ℕ, Fprod (m, k) := hprod.tsum_prod
      _ = ∑' m : ℕ, z ^ m * q ^ g m / TauCeti.qPochhammer q q m :=
          tsum_congr fun m ↦ by
            dsimp only [Fprod]
            rw [tsum_mul_left, tsum_card_parts_le_mul_pow hq m, div_eq_mul_inv]

/-- Summability of the bivariate super-distinct partition generating series for `‖q‖ < 1` and any
`z : 𝕜` in a complete normed field `𝕜`. -/
theorem summable_superDistincts_parts_card_pow {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {q : 𝕜} (hq : ‖q‖ < 1) (z : 𝕜) :
    Summable fun n : ℕ ↦ (∑ p ∈ superDistincts n, z ^ p.parts.card) * q ^ n :=
  (summable_and_tsum_fiber_parts_card_pow superDistincts (· ^ 2)
    (fun _ _ hp ↦ mem_range_superDistincts_parts_card hp)
    card_superDistincts_filter_parts_card (fun _ ↦ le_rfl) (fun m ↦ by nlinarith) hq z).1

/-- **Bivariate super-distinct partition generating function**: for `‖q‖ < 1` and any `z : 𝕜`
in a complete normed field `𝕜`,
`∑' n, (∑ p ∈ superDistincts n, z ^ p.parts.card) * q ^ n =`
`∑' m, z ^ m * q ^ (m ^ 2) / (q; q)_m`. -/
theorem tsum_superDistincts_parts_card_pow {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {q : 𝕜} (hq : ‖q‖ < 1) (z : 𝕜) :
    (∑' n : ℕ, (∑ p ∈ superDistincts n, z ^ p.parts.card) * q ^ n) =
      ∑' m : ℕ, z ^ m * q ^ (m ^ 2) / TauCeti.qPochhammer q q m :=
  (summable_and_tsum_fiber_parts_card_pow superDistincts (· ^ 2)
    (fun _ _ hp ↦ mem_range_superDistincts_parts_card hp)
    card_superDistincts_filter_parts_card (fun _ ↦ le_rfl) (fun m ↦ by nlinarith) hq z).2

/-- Summability of the bivariate super-distinct (parts `> 1`) partition generating series for
`‖q‖ < 1` and any `z : 𝕜` in a complete normed field `𝕜`. -/
theorem summable_superDistinctsGtOne_parts_card_pow {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {q : 𝕜} (hq : ‖q‖ < 1) (z : 𝕜) :
    Summable fun n : ℕ ↦ (∑ p ∈ superDistinctsGtOne n, z ^ p.parts.card) * q ^ n :=
  (summable_and_tsum_fiber_parts_card_pow superDistinctsGtOne (fun m ↦ m ^ 2 + m)
    (fun _ _ hp ↦ mem_range_superDistinctsGtOne_parts_card hp)
    card_superDistinctsGtOne_filter_parts_card (fun _ ↦ Nat.le_add_right _ _)
    (fun _ ↦ Nat.le_add_left _ _) hq z).1

/-- **Bivariate super-distinct (parts `> 1`) partition generating function**: for `‖q‖ < 1` and any
`z : 𝕜` in a complete normed field `𝕜`,
`∑' n, (∑ p ∈ superDistinctsGtOne n, z ^ p.parts.card) * q ^ n =`
`∑' m, z ^ m * q ^ (m ^ 2 + m) / (q; q)_m`. -/
theorem tsum_superDistinctsGtOne_parts_card_pow {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {q : 𝕜} (hq : ‖q‖ < 1) (z : 𝕜) :
    (∑' n : ℕ, (∑ p ∈ superDistinctsGtOne n, z ^ p.parts.card) * q ^ n) =
      ∑' m : ℕ, z ^ m * q ^ (m ^ 2 + m) / TauCeti.qPochhammer q q m :=
  (summable_and_tsum_fiber_parts_card_pow superDistinctsGtOne (fun m ↦ m ^ 2 + m)
    (fun _ _ hp ↦ mem_range_superDistinctsGtOne_parts_card hp)
    card_superDistinctsGtOne_filter_parts_card (fun _ ↦ Nat.le_add_right _ _)
    (fun _ ↦ Nat.le_add_left _ _) hq z).2

private lemma pow_five_mul_add {M : Type*} [CommMonoid M] (z q : M) (j r : ℕ) :
    z * q ^ (5 * j + r) = (z * q ^ r) * (q ^ 5) ^ j := by
  rw [add_comm (5 * j) r, pow_add, pow_mul, mul_assoc]

private lemma multipliable_inv_one_sub_q_five_mul {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {z q : 𝕜} (hq : ‖q‖ < 1) (hzq : ‖z * q‖ < 1) (r : ℕ) (hr : 1 ≤ r) :
    Multipliable fun j : ℕ ↦ (1 - z * q ^ (5 * j + r))⁻¹ := by
  have hq5 : ‖q ^ 5‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have hzq_r : ‖z * q ^ r‖ < 1 := by
    rw [show r = (r - 1) + 1 by omega]; exact norm_pow_succ_mul_lt_one hq hzq (r - 1)
  have h1zq : 0 < 1 - ‖z * q ^ r‖ := sub_pos.mpr hzq_r
  have hsum_inv : Summable fun j : ℕ ↦ ‖(1 - z * q ^ (5 * j + r))⁻¹ - 1‖ := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun j ↦ ?_)
      ((summable_geometric_of_lt_one (norm_nonneg (q ^ 5)) hq5).mul_left
        (‖z * q ^ r‖ / (1 - ‖z * q ^ r‖)))
    have hle : ‖z * q ^ (5 * j + r)‖ ≤ ‖z * q ^ r‖ * ‖q ^ 5‖ ^ j := by
      rw [pow_five_mul_add, norm_mul, norm_pow]
    have hlt1 : ‖z * q ^ (5 * j + r)‖ < 1 :=
      hle.trans_lt
        ((mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hq5.le)).trans_lt
          hzq_r)
    have h1 := norm_sub_norm_le (1 : 𝕜) (z * q ^ (5 * j + r))
    rw [norm_one] at h1
    have hne : 1 - z * q ^ (5 * j + r) ≠ 0 := fun h ↦ by rw [h, norm_zero] at h1; linarith
    have hden : 1 - ‖z * q ^ r‖ ≤ ‖1 - z * q ^ (5 * j + r)‖ := by
      have h2 : ‖z * q ^ (5 * j + r)‖ ≤ ‖z * q ^ r‖ :=
        hle.trans (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hq5.le))
      linarith
    have heq : (1 - z * q ^ (5 * j + r))⁻¹ - 1 = z * q ^ (5 * j + r) / (1 - z * q ^ (5 * j + r)) :=
      by field_simp [hne]; ring
    rw [heq, norm_div]
    calc ‖z * q ^ (5 * j + r)‖ / ‖1 - z * q ^ (5 * j + r)‖
        ≤ (‖z * q ^ r‖ * ‖q ^ 5‖ ^ j) / (1 - ‖z * q ^ r‖) :=
          div_le_div₀ (by positivity) hle h1zq hden
      _ = ‖z * q ^ r‖ / (1 - ‖z * q ^ r‖) * ‖q ^ 5‖ ^ j := by ring
  simpa only [add_sub_cancel] using multipliable_one_add_of_summable hsum_inv

private lemma tprod_inv_one_sub_q_five_mul {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {z q : 𝕜} (hq : ‖q‖ < 1) (hzq : ‖z * q‖ < 1) (r : ℕ) (hr : 1 ≤ r) :
    (∏' j : ℕ, (1 - z * q ^ (5 * j + r))⁻¹) =
      (TauCeti.qPochhammerInf (z * q ^ r) (q ^ 5))⁻¹ := by
  have hq5 : ‖q ^ 5‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have hzq_r : ‖z * q ^ r‖ < 1 := by
    rw [show r = (r - 1) + 1 by omega]; exact norm_pow_succ_mul_lt_one hq hzq (r - 1)
  have hsum_num : Summable fun j : ℕ ↦ ‖-(z * q ^ (5 * j + r))‖ := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun j ↦ ?_)
      ((summable_geometric_of_lt_one (norm_nonneg (q ^ 5)) hq5).mul_left ‖z * q ^ r‖)
    rw [norm_neg, pow_five_mul_add, norm_mul, norm_pow]
  have hmul_num : Multipliable fun j : ℕ ↦ 1 - z * q ^ (5 * j + r) := by
    simpa only [sub_eq_add_neg] using multipliable_one_add_of_summable hsum_num
  have hsum_tail : Summable fun j : ℕ ↦ ‖-(z * q ^ (5 * (j + 1) + r))‖ := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun j ↦ ?_)
      ((summable_geometric_of_lt_one (norm_nonneg (q ^ 5)) hq5).mul_left
        (‖z * q ^ r‖ * ‖q ^ 5‖))
    rw [norm_neg, pow_five_mul_add, norm_mul, norm_pow, pow_add, pow_one]
    exact le_of_eq (by ring)
  have hmul_tail : Multipliable fun j : ℕ ↦ 1 - z * q ^ (5 * (j + 1) + r) := by
    simpa only [sub_eq_add_neg] using multipliable_one_add_of_summable hsum_tail
  have hmul_inv := multipliable_inv_one_sub_q_five_mul hq hzq r hr
  have hprod_one : (∏' j : ℕ, (1 - z * q ^ (5 * j + r))) *
      (∏' j : ℕ, (1 - z * q ^ (5 * j + r))⁻¹) = 1 := by
    rw [← hmul_num.tprod_mul hmul_inv]
    have hcon : (fun j : ℕ ↦ (1 - z * q ^ (5 * j + r)) * (1 - z * q ^ (5 * j + r))⁻¹) =
        fun _ ↦ 1 := funext fun j ↦ by
      have hle : ‖z * q ^ (5 * j + r)‖ < 1 := by
        rw [pow_five_mul_add, norm_mul, norm_pow]
        exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hq5.le)).trans_lt
          hzq_r
      have hne : 1 - z * q ^ (5 * j + r) ≠ 0 := fun h ↦ by
        have := norm_sub_norm_le (1 : 𝕜) (z * q ^ (5 * j + r))
        rw [h, norm_zero, norm_one] at this; linarith
      exact mul_inv_cancel₀ hne
    rw [hcon, tprod_one]
  have hinf_eq : TauCeti.qPochhammerInf (z * q ^ r) (q ^ 5) =
      ∏' j : ℕ, (1 - z * q ^ (5 * j + r)) := by
    have ht := tprod_eq_zero_mul' (f := fun j : ℕ ↦ 1 - z * q ^ (5 * j + r)) hmul_tail
    rw [TauCeti.qPochhammerInf_def, ht]
    simp only [mul_zero, zero_add]
    congr 1
    refine tprod_congr fun j ↦ ?_
    rw [pow_five_mul_add z q (j + 1) r, mul_comm ((q ^ 5) ^ (j + 1)) (z * q ^ r)]
  rw [hinf_eq]
  exact eq_inv_of_mul_eq_one_right hprod_one

private lemma tprod_restricted_mod_five_pair {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {z q : 𝕜} (hq : ‖q‖ < 1) (hzq : ‖z * q‖ < 1)
    (P : ℕ → Prop) [DecidablePred P] {r₁ r₂ : ℕ} (hr₁ : 1 ≤ r₁) (hr₂ : 1 ≤ r₂)
    (hblock : ∀ j : ℕ, (∏ r : Fin 5,
        if P (5 * j + r.1 + 1) then (1 - z * q ^ (5 * j + r.1 + 1))⁻¹ else 1) =
      (1 - z * q ^ (5 * j + r₁))⁻¹ * (1 - z * q ^ (5 * j + r₂))⁻¹) :
    (∑' n : ℕ, (∑ p ∈ restricted n P, z ^ p.parts.card) * q ^ n) =
      (TauCeti.qPochhammerInf (z * q ^ r₁) (q ^ 5) *
        TauCeti.qPochhammerInf (z * q ^ r₂) (q ^ 5))⁻¹ := by
  have hprod := hasProd_restricted_parts_card_pow P hq hzq
  have hblk := (hprod.prod_fin_mul_add_nat 5).tprod_eq
  rw [← hblk]
  have hcon : (fun j : ℕ ↦ ∏ r : Fin 5,
        if P (j * 5 + r.1 + 1) then (1 - z * q ^ (j * 5 + r.1 + 1))⁻¹ else 1) =
      fun j : ℕ ↦ (1 - z * q ^ (5 * j + r₁))⁻¹ * (1 - z * q ^ (5 * j + r₂))⁻¹ := by
    funext j; simpa only [mul_comm j 5] using hblock j
  rw [hcon,
    (multipliable_inv_one_sub_q_five_mul hq hzq r₁ hr₁).tprod_mul
      (multipliable_inv_one_sub_q_five_mul hq hzq r₂ hr₂),
    tprod_inv_one_sub_q_five_mul hq hzq r₁ hr₁,
    tprod_inv_one_sub_q_five_mul hq hzq r₂ hr₂, ← mul_inv]

/-- **Bivariate generating function for `modFiveOneFour`**: for `‖q‖ < 1` and `‖z * q‖ < 1` in any
complete normed field `𝕜`,
`∑' n, (∑ p ∈ modFiveOneFour n, z ^ p.parts.card) * q ^ n = ((z * q; q^5)_∞ (z * q^4; q^5)_∞)⁻¹`. -/
theorem tsum_modFiveOneFour_parts_card_pow {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {z q : 𝕜} (hq : ‖q‖ < 1) (hzq : ‖z * q‖ < 1) :
    (∑' n : ℕ, (∑ p ∈ modFiveOneFour n, z ^ p.parts.card) * q ^ n) =
      (TauCeti.qPochhammerInf (z * q) (q ^ 5) * TauCeti.qPochhammerInf (z * q ^ 4) (q ^ 5))⁻¹ := by
  have h := tprod_restricted_mod_five_pair hq hzq (fun a ↦ a % 5 = 1 ∨ a % 5 = 4)
    (r₁ := 1) (r₂ := 4) (by norm_num) (by norm_num) fun j ↦ by
    rw [Fin.prod_univ_five]
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Fin 5).1 = 3 by rfl,
      show (4 : Fin 5).1 = 4 by rfl]
    have h0 : (5 * j + 0 + 1) % 5 = 1 := by omega
    have h1 : ¬ ((5 * j + 1 + 1) % 5 = 1 ∨ (5 * j + 1 + 1) % 5 = 4) := by omega
    have h2 : ¬ ((5 * j + 2 + 1) % 5 = 1 ∨ (5 * j + 2 + 1) % 5 = 4) := by omega
    have h3 : (5 * j + 3 + 1) % 5 = 4 := by omega
    have h4 : ¬ ((5 * j + 4 + 1) % 5 = 1 ∨ (5 * j + 4 + 1) % 5 = 4) := by omega
    simp only [h0, h1, h2, h3, h4, ↓reduceIte, or_true, true_or]
    ring_nf
  simpa only [← modFiveOneFour_def, pow_one] using h

/-- **Bivariate generating function for `modFiveTwoThree`**: for `‖q‖ < 1` and `‖z * q‖ < 1` in any
complete normed field `𝕜`,
`∑' n, (∑ p ∈ modFiveTwoThree n, z ^ p.parts.card) * q ^ n =`
`((z * q^2; q^5)_∞ (z * q^3; q^5)_∞)⁻¹`. -/
theorem tsum_modFiveTwoThree_parts_card_pow {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {z q : 𝕜} (hq : ‖q‖ < 1) (hzq : ‖z * q‖ < 1) :
    (∑' n : ℕ, (∑ p ∈ modFiveTwoThree n, z ^ p.parts.card) * q ^ n) =
      (TauCeti.qPochhammerInf (z * q ^ 2) (q ^ 5) *
        TauCeti.qPochhammerInf (z * q ^ 3) (q ^ 5))⁻¹ := by
  have h := tprod_restricted_mod_five_pair hq hzq (fun a ↦ a % 5 = 2 ∨ a % 5 = 3)
    (r₁ := 2) (r₂ := 3) (by norm_num) (by norm_num) fun j ↦ by
    rw [Fin.prod_univ_five]
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Fin 5).1 = 3 by rfl,
      show (4 : Fin 5).1 = 4 by rfl]
    have h0 : ¬ ((5 * j + 0 + 1) % 5 = 2 ∨ (5 * j + 0 + 1) % 5 = 3) := by omega
    have h1 : (5 * j + 1 + 1) % 5 = 2 := by omega
    have h2 : (5 * j + 2 + 1) % 5 = 3 := by omega
    have h3 : ¬ ((5 * j + 3 + 1) % 5 = 2 ∨ (5 * j + 3 + 1) % 5 = 3) := by omega
    have h4 : ¬ ((5 * j + 4 + 1) % 5 = 2 ∨ (5 * j + 4 + 1) % 5 = 3) := by omega
    simp only [h0, h1, h2, h3, h4, ↓reduceIte, or_true, true_or]
    ring_nf
  simpa only [← modFiveTwoThree_def] using h

/-- Summability of the univariate generating function for `modFiveOneFour` when `‖q‖ < 1`. -/
theorem summable_modFiveOneFour_mul_pow {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {q : 𝕜} (hq : ‖q‖ < 1) :
    Summable fun n : ℕ ↦ ((modFiveOneFour n).card : 𝕜) * q ^ n := by
  simpa [modFiveOneFour_def] using
    summable_restricted_parts_card_pow (𝕜 := 𝕜) (fun a ↦ a % 5 = 1 ∨ a % 5 = 4) (z := 1) hq
      (by simpa using hq)

/-- Univariate generating function for `modFiveOneFour` when `‖q‖ < 1`. -/
theorem tsum_modFiveOneFour_mul_pow {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {q : 𝕜} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, ((modFiveOneFour n).card : 𝕜) * q ^ n) =
      (TauCeti.qPochhammerInf q (q ^ 5) * TauCeti.qPochhammerInf (q ^ 4) (q ^ 5))⁻¹ := by
  simpa using tsum_modFiveOneFour_parts_card_pow (𝕜 := 𝕜) (z := 1) hq (by simpa using hq)

/-- Summability of the univariate generating function for `modFiveTwoThree` when `‖q‖ < 1`. -/
theorem summable_modFiveTwoThree_mul_pow {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {q : 𝕜} (hq : ‖q‖ < 1) :
    Summable fun n : ℕ ↦ ((modFiveTwoThree n).card : 𝕜) * q ^ n := by
  simpa [modFiveTwoThree_def] using
    summable_restricted_parts_card_pow (𝕜 := 𝕜) (fun a ↦ a % 5 = 2 ∨ a % 5 = 3) (z := 1) hq
      (by simpa using hq)

/-- Univariate generating function for `modFiveTwoThree` when `‖q‖ < 1`. -/
theorem tsum_modFiveTwoThree_mul_pow {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {q : 𝕜} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, ((modFiveTwoThree n).card : 𝕜) * q ^ n) =
      (TauCeti.qPochhammerInf (q ^ 2) (q ^ 5) * TauCeti.qPochhammerInf (q ^ 3) (q ^ 5))⁻¹ := by
  simpa using tsum_modFiveTwoThree_parts_card_pow (𝕜 := 𝕜) (z := 1) hq (by simpa using hq)

/-- Summability of the univariate generating function for `superDistincts` when `‖q‖ < 1`. -/
theorem summable_superDistincts_mul_pow {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {q : 𝕜} (hq : ‖q‖ < 1) :
    Summable fun n : ℕ ↦ ((superDistincts n).card : 𝕜) * q ^ n := by
  simpa using summable_superDistincts_parts_card_pow (𝕜 := 𝕜) hq 1

/-- Univariate generating function for `superDistincts` when `‖q‖ < 1`. -/
theorem tsum_superDistincts_mul_pow {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {q : 𝕜} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, ((superDistincts n).card : 𝕜) * q ^ n) =
      (TauCeti.qPochhammerInf q (q ^ 5) * TauCeti.qPochhammerInf (q ^ 4) (q ^ 5))⁻¹ := by
  have h := tsum_superDistincts_parts_card_pow (𝕜 := 𝕜) hq 1
  simp only [one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, one_mul] at h
  exact h.trans (PaperLib.RogersRamanujan.tsum_first hq)

/-- Summability of the univariate generating function for `superDistinctsGtOne` when `‖q‖ < 1`. -/
theorem summable_superDistinctsGtOne_mul_pow {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {q : 𝕜} (hq : ‖q‖ < 1) :
    Summable fun n : ℕ ↦ ((superDistinctsGtOne n).card : 𝕜) * q ^ n := by
  simpa using summable_superDistinctsGtOne_parts_card_pow (𝕜 := 𝕜) hq 1

/-- Univariate generating function for `superDistinctsGtOne` when `‖q‖ < 1`. -/
theorem tsum_superDistinctsGtOne_mul_pow {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {q : 𝕜} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, ((superDistinctsGtOne n).card : 𝕜) * q ^ n) =
      (TauCeti.qPochhammerInf (q ^ 2) (q ^ 5) * TauCeti.qPochhammerInf (q ^ 3) (q ^ 5))⁻¹ := by
  have h := tsum_superDistinctsGtOne_parts_card_pow (𝕜 := 𝕜) hq 1
  simp only [one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, one_mul] at h
  exact h.trans (PaperLib.RogersRamanujan.tsum_second hq)

end GeneratingFunctions

/-! ### Combinatorial Rogers--Ramanujan Identities I & II -/

section CombinatorialIdentities

/-- **First combinatorial Rogers--Ramanujan identity**: for every `n : ℕ`, the number of partitions
of `n` into parts congruent to `1` or `4` modulo `5` equals the number of partitions of `n` into
super-distinct parts. -/
theorem card_modFiveOneFour_eq_card_superDistincts (n : ℕ) :
    (modFiveOneFour n).card = (superDistincts n).card := by
  have heq : ((modFiveOneFour n).card : ℝ) = ((superDistincts n).card : ℝ) := by
    refine PaperLib.RogersRamanujan.eq_of_tsum_pow_eq_on_ball (r := 1) one_pos
      (fun q hq ↦ summable_modFiveOneFour_mul_pow (by simpa [Real.norm_eq_abs] using hq))
      (fun q hq ↦ summable_superDistincts_mul_pow (by simpa [Real.norm_eq_abs] using hq))
      (fun q hq ↦ ?_) n
    have hqn : ‖q‖ < 1 := by simpa [Real.norm_eq_abs] using hq
    rw [tsum_modFiveOneFour_mul_pow hqn, tsum_superDistincts_mul_pow hqn]
  exact Nat.cast_injective heq

/-- **Second combinatorial Rogers--Ramanujan identity**: for every `n : ℕ`, the number of
partitions of `n` into parts congruent to `2` or `3` modulo `5` equals the number of partitions
of `n` into super-distinct parts strictly greater than `1`. -/
theorem card_modFiveTwoThree_eq_card_superDistinctsGtOne (n : ℕ) :
    (modFiveTwoThree n).card = (superDistinctsGtOne n).card := by
  have heq : ((modFiveTwoThree n).card : ℝ) = ((superDistinctsGtOne n).card : ℝ) := by
    refine PaperLib.RogersRamanujan.eq_of_tsum_pow_eq_on_ball (r := 1) one_pos
      (fun q hq ↦ summable_modFiveTwoThree_mul_pow (by simpa [Real.norm_eq_abs] using hq))
      (fun q hq ↦ summable_superDistinctsGtOne_mul_pow (by simpa [Real.norm_eq_abs] using hq))
      (fun q hq ↦ ?_) n
    have hqn : ‖q‖ < 1 := by simpa [Real.norm_eq_abs] using hq
    rw [tsum_modFiveTwoThree_mul_pow hqn, tsum_superDistinctsGtOne_mul_pow hqn]
  exact Nat.cast_injective heq

end CombinatorialIdentities

/-! ### Non-Vacuity and Separation Witnesses at `n = 4, 5, 6` -/

section Witnesses

private lemma card_filter_parts_card_le_of_zero (m : ℕ) :
    #(Finset.univ.filter fun η : (0 : ℕ).Partition ↦ η.parts.card ≤ m) = 1 := by
  simp

private lemma card_filter_parts_card_le_zero {n : ℕ} (hn : n ≠ 0) :
    #(Finset.univ.filter fun η : n.Partition ↦ η.parts.card ≤ 0) = 0 := by
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro η hη
  rw [Finset.mem_filter, Nat.le_zero, Multiset.card_eq_zero] at hη
  have := η.parts_sum; rw [hη.2, Multiset.sum_zero] at this; exact hn this.symm

private lemma card_filter_parts_card_le_one {n : ℕ} (hn : 0 < n) :
    #(Finset.univ.filter fun η : n.Partition ↦ η.parts.card ≤ 1) = 1 := by
  have hflt : (Finset.univ.filter fun η : n.Partition ↦ η.parts.card ≤ 1) = {indiscrete n} := by
    ext η
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro hle
      rcases Nat.eq_zero_or_pos η.parts.card with h0 | _
      · rw [Multiset.card_eq_zero] at h0
        have := η.parts_sum; rw [h0, Multiset.sum_zero] at this; omega
      · obtain ⟨a, ha⟩ := Multiset.card_eq_one.mp (by omega : η.parts.card = 1)
        have ha_sum : a = n := by simpa [ha] using η.parts_sum
        apply _root_.Nat.Partition.ext; rw [indiscrete_parts hn.ne', ha, ha_sum]
    · rintro rfl; rw [indiscrete_parts hn.ne']; simp
  rw [hflt, Finset.card_singleton]

private lemma card_filter_parts_card_le_two_two :
    #(Finset.univ.filter fun η : (2 : ℕ).Partition ↦ η.parts.card ≤ 2) = 2 := by
  have hall : (Finset.univ.filter fun η : (2 : ℕ).Partition ↦ η.parts.card ≤ 2) =
      {indiscrete 2, TauCeti.Nat.Partition.ones 2} := by
    ext η
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · intro _
      by_cases h2 : 2 ∈ η.parts
      · left; apply _root_.Nat.Partition.ext; rw [indiscrete_parts (by decide)]
        have hzero : η.parts.erase 2 = 0 := Multiset.eq_zero_iff_forall_notMem.mpr fun x hx ↦ by
          have hsum : 2 + (η.parts.erase 2).sum = 2 := by
            simpa [η.parts_sum] using congrArg Multiset.sum (Multiset.cons_erase h2)
          have := η.parts_pos (η.parts.erase_subset 2 hx)
          have := Multiset.le_sum_of_mem hx; omega
        simpa [hzero] using (Multiset.cons_erase h2).symm
      · right; apply _root_.Nat.Partition.ext; rw [TauCeti.Nat.Partition.ones_parts]
        have hall1 : ∀ a ∈ η.parts, a = 1 := fun a ha ↦ by
          have := η.parts_pos ha; have := η.le_of_mem_parts ha
          have hne : a ≠ 2 := fun h ↦ h2 (h ▸ ha); omega
        have hrep := Multiset.eq_replicate_card.mpr hall1
        have hcard : η.parts.card = 2 := by
          have := congrArg Multiset.sum hrep; simpa [η.parts_sum] using this.symm
        rw [hrep, hcard]
    · rintro (rfl | rfl)
      · rw [indiscrete_parts (by decide)]; simp
      · rw [TauCeti.Nat.Partition.ones_parts]; simp
  rw [hall, Finset.card_pair]
  intro h
  have := congrArg (fun p : (2 : ℕ).Partition ↦ p.parts.card) h
  rw [indiscrete_parts (by decide), TauCeti.Nat.Partition.ones_parts] at this; simp at this

example :
    ((modFiveOneFour 4).card = 2 ∧ (superDistincts 4).card = 2) ∧
    ((modFiveTwoThree 4).card = 1 ∧ (superDistinctsGtOne 4).card = 1) ∧
    ((modFiveOneFour 5).card = 2 ∧ (superDistincts 5).card = 2) ∧
    ((modFiveTwoThree 5).card = 1 ∧ (superDistinctsGtOne 5).card = 1) ∧
    ((modFiveOneFour 6).card = 3 ∧ (superDistincts 6).card = 3) ∧
    ((modFiveTwoThree 6).card = 2 ∧ (superDistinctsGtOne 6).card = 2) ∧
    (ofSums 4 {3, 1} (by decide) ∈ superDistincts 4 ∧
      ofSums 4 {3, 1} (by decide) ∉ superDistinctsGtOne 4) ∧
    (ofSums 5 {3, 2} (by decide) ∈ modFiveTwoThree 5 ∧
      ofSums 5 {3, 2} (by decide) ∈ distincts 5 ∧
      ofSums 5 {3, 2} (by decide) ∉ superDistincts 5) := by
  have hsd4 : (superDistincts 4).card = 2 := by
    rw [card_superDistincts_eq_sum]
    have hflt : (Finset.range 5).filter (fun m ↦ m ^ 2 ≤ 4) = {0, 1, 2} := by decide
    rw [hflt, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
      card_filter_parts_card_le_zero (by decide),
      card_filter_parts_card_le_one (by decide), show 4 - 2 ^ 2 = 0 by rfl,
      card_filter_parts_card_le_of_zero]
    norm_num
  have hsd5 : (superDistincts 5).card = 2 := by
    rw [card_superDistincts_eq_sum]
    have hflt : (Finset.range 6).filter (fun m ↦ m ^ 2 ≤ 5) = {0, 1, 2} := by decide
    rw [hflt, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
      card_filter_parts_card_le_zero (by decide),
      card_filter_parts_card_le_one (by decide), show 5 - 2 ^ 2 = 1 by rfl]
    have h1 : (Finset.univ.filter fun η : (1 : ℕ).Partition ↦ η.parts.card ≤ 2) = Finset.univ :=
      Finset.filter_eq_self.mpr fun η _ ↦ by rw [partition_one_parts]; simp
    rw [h1, Finset.card_univ, Fintype.card_unique]
    norm_num
  have hsd6 : (superDistincts 6).card = 3 := by
    rw [card_superDistincts_eq_sum]
    have hflt : (Finset.range 7).filter (fun m ↦ m ^ 2 ≤ 6) = {0, 1, 2} := by decide
    rw [hflt, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
      card_filter_parts_card_le_zero (by decide),
      card_filter_parts_card_le_one (by decide), show 6 - 2 ^ 2 = 2 by rfl,
      card_filter_parts_card_le_two_two]
    norm_num
  have hsdg4 : (superDistinctsGtOne 4).card = 1 := by
    rw [card_superDistinctsGtOne_eq_sum]
    have hflt : (Finset.range 5).filter (fun m ↦ m ^ 2 + m ≤ 4) = {0, 1} := by decide
    rw [hflt, Finset.sum_pair (by decide), card_filter_parts_card_le_zero (by decide),
      card_filter_parts_card_le_one (by decide)]
  have hsdg5 : (superDistinctsGtOne 5).card = 1 := by
    rw [card_superDistinctsGtOne_eq_sum]
    have hflt : (Finset.range 6).filter (fun m ↦ m ^ 2 + m ≤ 5) = {0, 1} := by decide
    rw [hflt, Finset.sum_pair (by decide), card_filter_parts_card_le_zero (by decide),
      card_filter_parts_card_le_one (by decide)]
  have hsdg6 : (superDistinctsGtOne 6).card = 2 := by
    rw [card_superDistinctsGtOne_eq_sum]
    have hflt : (Finset.range 7).filter (fun m ↦ m ^ 2 + m ≤ 6) = {0, 1, 2} := by decide
    rw [hflt, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
      card_filter_parts_card_le_zero (by decide),
      card_filter_parts_card_le_one (by decide), show 6 - (2 ^ 2 + 2) = 0 by rfl,
      card_filter_parts_card_le_of_zero]
    norm_num
  refine ⟨⟨?_, hsd4⟩, ⟨?_, hsdg4⟩, ⟨?_, hsd5⟩, ⟨?_, hsdg5⟩, ⟨?_, hsd6⟩, ⟨?_, hsdg6⟩,
    ⟨?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · rw [card_modFiveOneFour_eq_card_superDistincts, hsd4]
  · rw [card_modFiveTwoThree_eq_card_superDistinctsGtOne, hsdg4]
  · rw [card_modFiveOneFour_eq_card_superDistincts, hsd5]
  · rw [card_modFiveTwoThree_eq_card_superDistinctsGtOne, hsdg5]
  · rw [card_modFiveOneFour_eq_card_superDistincts, hsd6]
  · rw [card_modFiveTwoThree_eq_card_superDistinctsGtOne, hsdg6]
  · rw [mem_superDistincts, isSuperDistinct_iff]; decide
  · rw [mem_superDistinctsGtOne]; decide
  · rw [mem_modFiveTwoThree]; decide
  · rw [distincts, Finset.mem_filter]; exact ⟨Finset.mem_univ _, by decide⟩
  · rw [mem_superDistincts, isSuperDistinct_iff]; decide

end Witnesses

end PaperLib.Nat.Partition
