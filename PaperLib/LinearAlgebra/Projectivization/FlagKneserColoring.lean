/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.SetFamily.SubspaceExtremal
public import PaperLib.LinearAlgebra.Projectivization.FlagKneser

import PaperLib.Combinatorics.SetFamily.GrassmannInclusion
import PaperLib.LinearAlgebra.Projectivization.FlagKneserChromatic
import Mathlib.RingTheory.LittleWedderburn

/-!
# Maximal Coclique Bounds, Spectral Flag Incidence, and Dense Ambient Estimates

Over a finite division ring $F$ of cardinality $q = \mathrm{Nat.card}\,F$ and a
$(2n+1)$-dimensional left $F$-vector space $V$, this module develops under standard Lean axioms the
combinatorial, spectral, and dense-ambient subspace estimates needed for stability and coloring
analyses of the central subspace flag Kneser graph
`SimpleGraph.subspaceFlagKneserGraph F V n (n + 1)`:

1. **Gaussian binomial identities and asymptotic bounds**:
   - Exact ratio identity `qBinom_two_mul_mul_pred_eq` relating point-star and hyperplane-star flag
     counts.
   - Exponential upper bound `ihringerBBSBound_le_four_mul_pow` for
     `PaperLib.Combinatorics.SetFamily.ihringerBBSBound` and Bernoulli-type product lower bound
     `pow_div_add_one_ge_of_mul_le`.
2. **Maximal coclique structure and single-color flag counting bounds**:
   - Incompatibility of a combined point-star and hyperplane-star inside an independent set for
     $n \ge 2$ (`pointStar_and_hyperplaneStar_not_isIndepSet`), together with the $n \ge 1$
     non-containment form (`pointStar_and_hyperplaneStar_not_isIndepSet_of_not_le`) and the $n = 1$
     incidence sharpness result (`isIndepSet_pointStar_union_hyperplaneStar_one_of_le`).
   - Structure and upper bound for maximal cocliques containing a point-star
     (`natCard_upper_of_pointStar_maximal`), plus extra-flag bounds across structural cases
     (`natCard_extra_case3_le`, `natCard_extra_case4_le`, `natCard_extra_case1_le`,
     `natCard_extra_case2_le`, `natCard_extra_case5H_le`).
3. **Spectral avoiding-subspace and flag-pair bounds**:
   - Quantitative Bose–Burton lower bounds for point-avoiding $n$-subspaces
     (`natCard_avoiding_subspaces_ge`) and hyperplane-avoiding $(n+1)$-subspaces
     (`natCard_avoiding_hyperplanes_ge`, via Wedderburn's theorem and projective duality).
   - Bipartite expander-mixing lower bounds (`natCard_flag_pairs_lower_bound`,
     `natCard_flag_pairs_compl_lower_bound`) and Cauchy–Schwarz slice upper bound
     (`natCard_flag_pairs_in_sliceSet_le`).
4. **Dense ambient subspace intersection and point–line pair bounds**:
   - Hyperplane and out-of-$S_0$ flag intersection bounds relative to an $(n+2)$-subspace $S_0$
     (`natCard_flag_inter_subspace_le_hyperplane`, `natCard_flag_inter_subspace_case3_le`,
     `natCard_flag_inter_subspace_case4_out_le`).
   - Point–line incidence lower bound avoiding a forbidden line family inside $S_0$
     (`natCard_goodPointLinePairs_ge`).

## Main definitions

No new public structures or types are introduced; all results use `Submodule F V`,
`Submodule.SubspaceFlag F V`, `SimpleGraph.subspaceFlagKneserGraph`, `qBinom`, and
`PaperLib.Combinatorics.SetFamily.ihringerBBSBound`.

## Main results

- `PaperLib.ProjectiveFlag.qBinom_two_mul_mul_pred_eq`
- `PaperLib.ProjectiveFlag.ihringerBBSBound_le_four_mul_pow`
- `PaperLib.ProjectiveFlag.pow_div_add_one_ge_of_mul_le`
- `PaperLib.ProjectiveFlag.pointStar_and_hyperplaneStar_not_isIndepSet`
- `PaperLib.ProjectiveFlag.pointStar_and_hyperplaneStar_not_isIndepSet_of_not_le`
- `PaperLib.ProjectiveFlag.isIndepSet_pointStar_union_hyperplaneStar_one_of_le`
- `PaperLib.ProjectiveFlag.natCard_upper_of_pointStar_maximal`
- `PaperLib.ProjectiveFlag.natCard_extra_case3_le`
- `PaperLib.ProjectiveFlag.natCard_extra_case4_le`
- `PaperLib.ProjectiveFlag.natCard_extra_case1_le`
- `PaperLib.ProjectiveFlag.natCard_extra_case2_le`
- `PaperLib.ProjectiveFlag.natCard_extra_case5H_le`
- `PaperLib.ProjectiveFlag.natCard_avoiding_subspaces_ge`
- `PaperLib.ProjectiveFlag.natCard_avoiding_hyperplanes_ge`
- `PaperLib.ProjectiveFlag.natCard_flag_pairs_lower_bound`
- `PaperLib.ProjectiveFlag.natCard_flag_pairs_compl_lower_bound`
- `PaperLib.ProjectiveFlag.natCard_flag_pairs_in_sliceSet_le`
- `PaperLib.ProjectiveFlag.natCard_flag_inter_subspace_le_hyperplane`
- `PaperLib.ProjectiveFlag.natCard_flag_inter_subspace_case3_le`
- `PaperLib.ProjectiveFlag.natCard_flag_inter_subspace_case4_out_le`
- `PaperLib.ProjectiveFlag.natCard_goodPointLinePairs_ge`

## References

- R. C. Bose and R. C. Burton, *A characterization of flat spaces in a finite geometry and the
  uniqueness of the Hamming and the MacDonald codes*, J. Combinatorial Theory **1** (1966), 96–104.
- A. Blokhuis, A. E. Brouwer, and T. Szőnyi, *On the chromatic number of $q$-Kneser graphs*,
  Des. Codes Cryptogr. **65** (2012), 187–197, doi:10.1007/s10623-011-9582-z.
- C. Godsil and K. Meagher, *Erdős–Ko–Rado Theorems: Algebraic Approaches*, Cambridge University
  Press (2016), ISBN 978-1-107-12844-6.
- F. Ihringer, *Electron. J. Combin.* **26** (2019), doi:10.37236/7907.
- K. Metsch and D. Werner, *Maximal cocliques in the Kneser graph on plane-solid flags in PG(6,q)*,
  Innov. Incidence Geom. **18** (2020), 39–55, doi:10.2140/iig.2020.18.39.
- J. D'haeseleer, K. Metsch, and D. Werner, *On the chromatic number of two generalized Kneser
  graphs*, European J. Combin. **101** (2022), 103474, doi:10.1016/j.ejc.2021.103474.
- J. D'haeseleer, K. Metsch, and D. Werner, *On the chromatic number of some generalized Kneser
  graphs*, J. Combin. Des. **31** (2023), doi:10.1002/jcd.21875.
-/

public section

namespace PaperLib.ProjectiveFlag

/-! ### 1. Gaussian Binomial & Asymptotic Helpers -/

section GaussianBinomialHelpers

/-- Exact product identity relating the cardinalities of a point-star and a hyperplane-star of
$(n, n + 1)$-subspace flags in a $(2n + 1)$-dimensional vector space over $\mathbb{F}_q$
($q \ge 2$, $n \ge 1$):
$\binom{2n}{n}_q \binom{n}{n - 1}_q = \binom{2n}{n - 1}_q \binom{n + 1}{1}_q$. -/
theorem qBinom_two_mul_mul_pred_eq {q n : ℕ} (hq : 2 ≤ q) (hn : 1 ≤ n) :
    qBinom q (2 * n) n * qBinom q n (n - 1) =
      qBinom q (2 * n) (n - 1) * qBinom q (n + 1) 1 := by
  have hq1_pos : 0 < q - 1 := by omega
  have hqn_gt : 1 < q ^ n := one_lt_pow₀ (by omega) (by omega)
  have hqn_pos : 0 < q ^ n - 1 := Nat.sub_pos_of_lt hqn_gt
  apply Nat.eq_of_mul_eq_mul_right (Nat.mul_pos hq1_pos hqn_pos)
  have hstep := qBinom_mul_pow_sub_one q (2 * n) (n - 1)
  rw [show n - 1 + 1 = n by omega, show 2 * n - (n - 1) = n + 1 by omega] at hstep
  have hsucc := qBinom_succ_self_mul_sub_one q (n - 1)
  rw [show n - 1 + 1 = n by omega] at hsucc
  have hone := qBinom_one_right_mul_sub_one q (n + 1)
  calc qBinom q (2 * n) n * qBinom q n (n - 1) * ((q - 1) * (q ^ n - 1))
      = (qBinom q (2 * n) n * (q ^ n - 1)) * (qBinom q n (n - 1) * (q - 1)) := by ring
    _ = (qBinom q (2 * n) (n - 1) * (q ^ (n + 1) - 1)) * (q ^ n - 1) := by rw [hstep, hsucc]
    _ = qBinom q (2 * n) (n - 1) * (qBinom q (n + 1) 1 * (q - 1)) * (q ^ n - 1) := by
        rw [hone]
    _ = qBinom q (2 * n) (n - 1) * qBinom q (n + 1) 1 * ((q - 1) * (q ^ n - 1)) := by ring

/-- Upper bound `PaperLib.Combinatorics.SetFamily.ihringerBBSBound n q ≤ 4 * q ^ (n ^ 2 - n - 1)`
for $n \ge 3$ and $q \ge 10$, given the uniform Gaussian binomial upper bound
`qBinom q m r ≤ (101 / 100) * q ^ (r * (m - r))`. -/
theorem ihringerBBSBound_le_four_mul_pow {n q : ℕ} (hn : 3 ≤ n) (hq10 : 10 ≤ q)
    (hq_ub : ∀ m r : ℕ, r ≤ m → (qBinom q m r : ℝ) ≤ (101 / 100 : ℝ) * (q : ℝ) ^ (r * (m - r))) :
    (PaperLib.Combinatorics.SetFamily.ihringerBBSBound n q : ℝ) ≤
      4 * (q : ℝ) ^ (n ^ 2 - n - 1) := by
  rcases eq_or_lt_of_le hn with rfl | hn4
  · rw [PaperLib.Combinatorics.SetFamily.ihringerBBSBound_three]
    have hnat : q ^ 5 + 2 * q ^ 4 + 3 * q ^ 3 + 2 * q ^ 2 + q + 1 ≤ 4 * q ^ (3 ^ 2 - 3 - 1) := by
      have hq1 : 1 ≤ q := by omega
      have hq2 : q ≤ q ^ 2 := by nlinarith
      have hq3 : q ^ 2 ≤ q ^ 3 := by nlinarith
      have hq4 : q ^ 3 ≤ q ^ 4 := by nlinarith
      have hq5 : 10 * q ^ 4 ≤ q ^ 5 := by
        rw [show q ^ 5 = q * q ^ 4 by ring]
        exact Nat.mul_le_mul_right _ hq10
      have hsum : q ^ 5 + 2 * q ^ 4 + 3 * q ^ 3 + 2 * q ^ 2 + q + 1 ≤ 2 * q ^ 5 := by omega
      exact hsum.trans (by norm_num; omega)
    exact_mod_cast hnat
  · have hn4' : 4 ≤ n := hn4
    rw [PaperLib.Combinatorics.SetFamily.ihringerBBSBound_of_four_le hn4' q]
    simp only [Nat.cast_mul, Nat.cast_ofNat, qBinom_natCast]
    have h1 := hq_ub n 1 (by omega)
    have h2 := hq_ub (2 * n - 2) (n - 2) (by omega)
    have hq_nn : (0 : ℝ) ≤ q := Nat.cast_nonneg q
    have hpow1_nn : (0 : ℝ) ≤ (q : ℝ) ^ (1 * (n - 1)) := pow_nonneg hq_nn _
    have h2_nn : (0 : ℝ) ≤ qBinom (q : ℝ) (2 * n - 2) (n - 2) := qBinom_nonneg hq_nn _ _
    have hmul := mul_le_mul h1 h2 h2_nn (mul_nonneg (by norm_num) hpow1_nn)
    have hexp : 1 * (n - 1) + (n - 2) * (2 * n - 2 - (n - 2)) = n ^ 2 - n - 1 := by
      have hn2 : n ≤ n ^ 2 := by nlinarith
      have hn3 : 1 ≤ n ^ 2 - n := by zify [hn2]; nlinarith
      zify [show 1 ≤ n by omega, hn4', hn2, hn3,
        show n - 2 ≤ 2 * n - 2 by omega, show 2 ≤ 2 * n by omega, show 2 ≤ n by omega]
      ring
    calc (3 : ℝ) * qBinom (q : ℝ) n 1 * qBinom (q : ℝ) (2 * n - 2) (n - 2)
        = 3 * (qBinom (q : ℝ) n 1 * qBinom (q : ℝ) (2 * n - 2) (n - 2)) := by ring
      _ ≤ 3 * ((101 / 100 : ℝ) * (q : ℝ) ^ (1 * (n - 1)) *
            ((101 / 100 : ℝ) * (q : ℝ) ^ ((n - 2) * (2 * n - 2 - (n - 2))))) :=
          mul_le_mul_of_nonneg_left hmul (by norm_num)
      _ = (30603 / 10000 : ℝ) * (q : ℝ) ^ (n ^ 2 - n - 1) := by
          rw [← hexp, pow_add]; ring
      _ ≤ 4 * (q : ℝ) ^ (n ^ 2 - n - 1) :=
          mul_le_mul_of_nonneg_right (by norm_num) (pow_nonneg hq_nn _)

/-- Bernoulli lower bound $(999 / 1000) \le (q / (q + 1))^{n - 1}$ for $n \ge 1$ and
$1000 n \le q$. -/
theorem pow_div_add_one_ge_of_mul_le {q n : ℕ} (hn : 1 ≤ n) (hq : 1000 * n ≤ q) :
    (999 / 1000 : ℝ) ≤ ((q : ℝ) / ((q : ℝ) + 1)) ^ (n - 1) := by
  have hq1_pos : (0 : ℝ) < (q : ℝ) + 1 := by positivity
  have hdiv_le : (1 : ℝ) / ((q : ℝ) + 1) ≤ 1 := by rw [div_le_one hq1_pos]; linarith
  have hx_ge : (-2 : ℝ) ≤ -((1 : ℝ) / ((q : ℝ) + 1)) := by linarith
  have hbern := one_add_mul_le_pow hx_ge (n - 1)
  have h1 : (1 : ℝ) + -((1 : ℝ) / ((q : ℝ) + 1)) = (q : ℝ) / ((q : ℝ) + 1) := by
    field_simp [hq1_pos.ne']
    ring
  have hfrac : (999 / 1000 : ℝ) ≤ 1 + ((n - 1 : ℕ) : ℝ) * -((1 : ℝ) / ((q : ℝ) + 1)) := by
    have hqn_r : (1000 : ℝ) * n ≤ q := by exact_mod_cast hq
    have hnm1 : ((n - 1 : ℕ) : ℝ) ≤ n := by
      rw [Nat.cast_sub hn, Nat.cast_one]
      linarith
    have hle : ((n - 1 : ℕ) : ℝ) / ((q : ℝ) + 1) ≤ 1 / 1000 := by
      rw [div_le_div_iff₀ hq1_pos (by norm_num)]
      linarith
    have hneg : ((n - 1 : ℕ) : ℝ) * -((1 : ℝ) / ((q : ℝ) + 1)) =
        -(((n - 1 : ℕ) : ℝ) / ((q : ℝ) + 1)) := by ring
    linarith
  exact h1 ▸ hfrac.trans hbern

end GaussianBinomialHelpers

/-! ### 2. Maximal Coclique & Single-Color Flag Counting Bounds -/

section PointStarHyperplaneStar

variable {F V : Type*} [DivisionRing F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]

private lemma exists_le_and_finrank_eq_and_not_le {n : ℕ} (hn : 2 ≤ n)
    (hV : Module.finrank F V = 2 * n + 1) {P H : Submodule F V}
    (hP : Module.finrank F P = 1) (hH : Module.finrank F H = 2 * n) :
    ∃ A : Submodule F V, P ≤ A ∧ Module.finrank F A = n ∧ ¬ A ≤ H := by
  by_cases hPH : P ≤ H
  · have hlt : H < ⊤ := lt_top_iff_ne_top.mpr fun heq ↦ by
      have htop : Module.finrank F (⊤ : Submodule F V) = 2 * n := heq ▸ hH
      rw [finrank_top, hV] at htop
      omega
    obtain ⟨x, -, hxH⟩ := IsConcreteLE.not_le_iff_exists.mp (not_le_of_gt hlt)
    have hxP : x ∉ P := fun hx ↦ hxH (hPH hx)
    have hPx_dim : Module.finrank F ↥(P ⊔ F ∙ x) = 2 := by
      rw [Submodule.finrank_sup_span_singleton hxP, hP]
    obtain ⟨A, hPxA, hA, -⟩ := Submodule.exists_le_and_finrank_eq_and_disjoint
      (P := P ⊔ F ∙ x) (A := ⊥) (r := n) disjoint_bot_left (by omega)
      (by rw [finrank_bot, hV]; omega)
    refine ⟨A, le_sup_left.trans hPxA, hA, fun hAH ↦ hxH (hAH (hPxA ?_))⟩
    exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self x)
  · obtain ⟨A, hPA, hA, -⟩ := Submodule.exists_le_and_finrank_eq_and_disjoint
      (P := P) (A := ⊥) (r := n) disjoint_bot_left (by omega)
      (by rw [finrank_bot, hV]; omega)
    exact ⟨A, hPA, hA, fun hAH ↦ hPH (hPA.trans hAH)⟩

private lemma exists_hyperplane_subspace_disjoint {n : ℕ} (hn : 1 ≤ n)
    {H A : Submodule F V}
    (hH : Module.finrank F H = 2 * n) (hA : Module.finrank F A = n) (hAH : ¬ A ≤ H) :
    ∃ B' : Submodule F V, B' ≤ H ∧ Module.finrank F B' = n + 1 ∧ Disjoint A B' := by
  have hlt : A ⊓ H < A := lt_of_le_of_ne inf_le_left fun heq ↦ hAH (heq ▸ inf_le_right)
  have hinf_lt : Module.finrank F ↥(A ⊓ H) < n := hA ▸ Submodule.finrank_lt_finrank_of_lt hlt
  have : FiniteDimensional F H := Module.finite_of_finrank_pos (by omega)
  let AH : Submodule F H := (A ⊓ H).comap H.subtype
  have hAH_dim : Module.finrank F AH = Module.finrank F ↥(A ⊓ H) :=
    (Submodule.comapSubtypeEquivOfLe (inf_le_right : A ⊓ H ≤ H)).finrank_eq
  obtain ⟨B₀, hB₀, hB₀_inf⟩ := Submodule.exists_finrank_eq_add_and_inf_eq AH ⊥ bot_le
    (d := n + 1) (by rw [hH, hAH_dim]; omega)
  rw [finrank_bot, zero_add] at hB₀
  refine ⟨B₀.map H.subtype, Submodule.map_subtype_le H B₀,
    (Submodule.equivMapOfInjective H.subtype H.injective_subtype B₀).symm.finrank_eq.trans hB₀, ?_⟩
  rw [disjoint_iff, Submodule.eq_bot_iff]
  rintro x ⟨hxA, b, hbB₀, rfl⟩
  have hb_mem : b ∈ B₀ ⊓ AH := ⟨hbB₀, hxA, b.2⟩
  rw [hB₀_inf, Submodule.mem_bot] at hb_mem
  simp [hb_mem]

private lemma not_isIndepSet_of_flag_pair {n : ℕ} (hn : 1 ≤ n)
    (hV : Module.finrank F V = 2 * n + 1) {H A : Submodule F V}
    (hH : Module.finrank F H = 2 * n) (hA : Module.finrank F A = n) (hAH : ¬ A ≤ H)
    {ℱ : Set (Submodule.SubspaceFlag F V n (n + 1))}
    (hA_mem : ∀ B : Submodule F V, Module.finrank F B = n + 1 → A ≤ B →
      ∀ hAB : A ≤ B, ∀ hB : Module.finrank F B = n + 1,
        (⟨A, B, hA, hB, hAB⟩ : Submodule.SubspaceFlag F V n (n + 1)) ∈ ℱ)
    (hH_mem : ∀ f : Submodule.SubspaceFlag F V n (n + 1), f.upper ≤ H → f ∈ ℱ) :
    ¬ (SimpleGraph.subspaceFlagKneserGraph F V n (n + 1)).IsIndepSet ℱ := by
  intro hind
  obtain ⟨B, hAB, hB, -⟩ := Submodule.exists_le_and_finrank_eq_and_disjoint
    (P := A) (A := ⊥) (r := n + 1) disjoint_bot_left (by omega)
    (by rw [finrank_bot, hV]; omega)
  obtain ⟨B', hB'H, hB', hdisjAB'⟩ := exists_hyperplane_subspace_disjoint hn hH hA hAH
  have hBB'_dim : Module.finrank F ↥(B ⊓ B') = 1 :=
    (Submodule.finrank_inf_eq_one_of_disjoint hV hA hB hB' hAB hdisjAB').2
  obtain ⟨A', hA'B', hA', hdisjA'BB'⟩ :=
    Submodule.exists_le_finrank_and_disjoint_of_finrank_one hBB'_dim hB'
  have hdisjA'B : Disjoint A' B := by
    rw [disjoint_iff, Submodule.eq_bot_iff]
    intro x ⟨hxA', hxB⟩
    exact hdisjA'BB'.le_bot ⟨hxA', hxB, hA'B' hxA'⟩
  let f₁ : Submodule.SubspaceFlag F V n (n + 1) := ⟨A, B, hA, hB, hAB⟩
  let f₂ : Submodule.SubspaceFlag F V n (n + 1) := ⟨A', B', hA', hB', hA'B'⟩
  have hf₁ : f₁ ∈ ℱ := hA_mem B hB hAB hAB hB
  have hf₂ : f₂ ∈ ℱ := hH_mem f₂ hB'H
  have hadj : (SimpleGraph.subspaceFlagKneserGraph F V n (n + 1)).Adj f₁ f₂ :=
    (SimpleGraph.subspaceFlagKneserGraph_adj_iff_disjoint hn).mpr ⟨hdisjAB', hdisjA'B⟩
  exact hind hf₁ hf₂ hadj.ne hadj

/-- For $n \ge 2$ and $\dim_F V = 2n + 1$, no independent set in
`SimpleGraph.subspaceFlagKneserGraph F V n (n + 1)` can contain both the point-star on a
$1$-subspace $P$ and the hyperplane-star on a $2n$-subspace $H$. -/
theorem pointStar_and_hyperplaneStar_not_isIndepSet {n : ℕ} (hn : 2 ≤ n)
    (hV : Module.finrank F V = 2 * n + 1) {P H : Submodule F V}
    (hP : Module.finrank F P = 1) (hH : Module.finrank F H = 2 * n)
    {ℱ : Set (Submodule.SubspaceFlag F V n (n + 1))} :
    ¬ ((SimpleGraph.subspaceFlagKneserGraph F V n (n + 1)).IsIndepSet ℱ ∧
      (∀ f : Submodule.SubspaceFlag F V n (n + 1), P ≤ f.lower → f ∈ ℱ) ∧
      (∀ f : Submodule.SubspaceFlag F V n (n + 1), f.upper ≤ H → f ∈ ℱ)) := by
  rintro ⟨hind, hPmem, hHmem⟩
  obtain ⟨A, hPA, hA, hAH⟩ := exists_le_and_finrank_eq_and_not_le hn hV hP hH
  exact not_isIndepSet_of_flag_pair (by omega) hV hH hA hAH
    (fun _ _ _ _ _ ↦ hPmem _ hPA) hHmem hind

/-- When $P \not\le H$, the incompatibility of the point-star on $P$ and hyperplane-star on $H$
holds for every $n \ge 1$. -/
theorem pointStar_and_hyperplaneStar_not_isIndepSet_of_not_le {n : ℕ} (hn : 1 ≤ n)
    (hV : Module.finrank F V = 2 * n + 1) {P H : Submodule F V}
    (hP : Module.finrank F P = 1) (hH : Module.finrank F H = 2 * n) (hPH : ¬ P ≤ H)
    {ℱ : Set (Submodule.SubspaceFlag F V n (n + 1))} :
    ¬ ((SimpleGraph.subspaceFlagKneserGraph F V n (n + 1)).IsIndepSet ℱ ∧
      (∀ f : Submodule.SubspaceFlag F V n (n + 1), P ≤ f.lower → f ∈ ℱ) ∧
      (∀ f : Submodule.SubspaceFlag F V n (n + 1), f.upper ≤ H → f ∈ ℱ)) := by
  rintro ⟨hind, hPmem, hHmem⟩
  obtain ⟨A, hPA, hA, -⟩ := Submodule.exists_le_and_finrank_eq_and_disjoint
    (P := P) (A := ⊥) (r := n) disjoint_bot_left (by omega) (by rw [finrank_bot, hV]; omega)
  exact not_isIndepSet_of_flag_pair hn hV hH hA (fun hAH ↦ hPH (hPA.trans hAH))
    (fun _ _ _ _ _ ↦ hPmem _ hPA) hHmem hind

/-- Sharpness at $n = 1$: whenever $P \le H$ with $\dim_F P = 1$ and $\dim_F H = 2$, the union of
the point-star on $P$ and the hyperplane-star on $H$ is an independent set in
`SimpleGraph.subspaceFlagKneserGraph F V 1 2`. -/
theorem isIndepSet_pointStar_union_hyperplaneStar_one_of_le
    {P H : Submodule F V}
    (hP : Module.finrank F P = 1) (hH : Module.finrank F H = 2) (hPH : P ≤ H) :
    (SimpleGraph.subspaceFlagKneserGraph F V 1 2).IsIndepSet
      {f : Submodule.SubspaceFlag F V 1 2 | P ≤ f.lower ∨ f.upper ≤ H} := by
  rw [SimpleGraph.isIndepSet_subspaceFlagKneserGraph_iff_forall (by omega)]
  rintro f₁ (hP₁ | hH₁) f₂ (hP₂ | hH₂) ⟨h12, h21⟩
  · have hbot : P = ⊥ :=
      le_bot_iff.mp (h12.le_bot.trans' (le_inf hP₁ (hP₂.trans f₂.lower_le_upper)))
    rw [hbot, finrank_bot] at hP
    omega
  · have hB₂ : f₂.upper = H :=
      Submodule.eq_of_le_of_finrank_eq hH₂ (f₂.finrank_upper.trans hH.symm)
    have hbot : P = ⊥ := le_bot_iff.mp (h12.le_bot.trans' (le_inf hP₁ (hB₂ ▸ hPH)))
    rw [hbot, finrank_bot] at hP
    omega
  · have hB₁ : f₁.upper = H :=
      Submodule.eq_of_le_of_finrank_eq hH₁ (f₁.finrank_upper.trans hH.symm)
    have hbot : P = ⊥ := le_bot_iff.mp (h21.le_bot.trans' (le_inf hP₂ (hB₁ ▸ hPH)))
    rw [hbot, finrank_bot] at hP
    omega
  · have hB₁ : f₁.upper = H :=
      Submodule.eq_of_le_of_finrank_eq hH₁ (f₁.finrank_upper.trans hH.symm)
    have hB₂ : f₂.upper = H :=
      Submodule.eq_of_le_of_finrank_eq hH₂ (f₂.finrank_upper.trans hH.symm)
    have hbot : f₁.lower = ⊥ := le_bot_iff.mp
      (h12.le_bot.trans' (le_inf le_rfl (f₁.lower_le_upper.trans_eq (hB₁.trans hB₂.symm))))
    have hdim := f₁.finrank_lower
    rw [hbot, finrank_bot] at hdim
    omega

private lemma flag_upper_eq_sup_of_not_le {n : ℕ} {P : Submodule F V}
    (hP : Module.finrank F P = 1) {f : Submodule.SubspaceFlag F V n (n + 1)}
    (hfP : ¬ P ≤ f.lower) (hPf : P ≤ f.upper) :
    f.upper = f.lower ⊔ P := by
  have hle : f.lower ⊔ P ≤ f.upper := sup_le f.lower_le_upper hPf
  have hdim : Module.finrank F ↥(f.lower ⊔ P) = n + 1 := by
    rw [Submodule.finrank_sup_of_finrank_eq_one hP hfP, f.finrank_lower]
  exact (Submodule.eq_of_le_of_finrank_eq hle (hdim.trans f.finrank_upper.symm)).symm

end PointStarHyperplaneStar

section CocliqueCounting

variable {F V : Type*} [DivisionRing F] [Finite F] [AddCommGroup V] [Module F V]
  [FiniteDimensional F V]

private lemma natCard_split {α : Type*} [Finite α] (p : α → Prop) :
    Nat.card {x : α // p x} + Nat.card {x : α // ¬ p x} = Nat.card α := by
  classical
  rw [← Nat.card_sum]
  exact Nat.card_congr (Equiv.sumCompl p)

private lemma natCard_subspace_le_not_le_point {P U : Submodule F V} {m k : ℕ}
    (hPU : P ≤ U) (hP : Module.finrank F P = 1) (hU : Module.finrank F U = m)
    (hk : 1 ≤ k) (hkm : k ≤ m) :
    Nat.card {A : Submodule F V // A ≤ U ∧ Module.finrank F A = k ∧ ¬ P ≤ A} =
      Nat.card F ^ k * qBinom (Nat.card F) (m - 1) k := by
  have : Finite V := Module.finite_of_finite F
  let All := {A : Submodule F V // A ≤ U ∧ Module.finrank F A = k}
  have hsplit := natCard_split (fun A : All ↦ P ≤ A.1)
  have hin : Nat.card {A : All // P ≤ A.1} = qBinom (Nat.card F) (m - 1) (k - 1) := by
    have h1 : Nat.card {A : All // P ≤ A.1} =
        Nat.card {A : Submodule F V // P ≤ A ∧ A ≤ U ∧
          Module.finrank F A = Module.finrank F P + (k - 1)} :=
      Nat.card_congr
        { toFun := fun A ↦ ⟨A.1.1, A.2, A.1.2.1, by rw [A.1.2.2, hP]; omega⟩
          invFun := fun A ↦ ⟨⟨A.1, A.2.2.1, by rw [A.2.2.2, hP]; omega⟩, A.2.1⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
    rw [h1, Submodule.natCard_le_and_le_and_finrank_eq hPU (k - 1), hU, hP]
  have hout : Nat.card {A : All // ¬ P ≤ A.1} =
      Nat.card {A : Submodule F V // A ≤ U ∧ Module.finrank F A = k ∧ ¬ P ≤ A} :=
    Nat.card_congr
      { toFun := fun A ↦ ⟨A.1.1, A.1.2.1, A.1.2.2, A.2⟩
        invFun := fun A ↦ ⟨⟨A.1, A.2.1, A.2.2.1⟩, A.2.2.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  have hAll : Nat.card All = qBinom (Nat.card F) m k := by
    rw [Submodule.natCard_le_and_finrank_eq U k, hU]
  rw [hin, hout, hAll] at hsplit
  have hsub := qBinom_sub_pred (Nat.card F) hk (hk.trans hkm)
  omega

private lemma natCard_flag_upper_not_le_of_lower {n : ℕ}
    (hV : Module.finrank F V = 2 * n + 1) {H A : Submodule F V}
    (hH : Module.finrank F H = 2 * n) (hA : Module.finrank F A = n) (hAH : A ≤ H) :
    Nat.card {f : Submodule.SubspaceFlag F V n (n + 1) // f.lower = A ∧ ¬ f.upper ≤ H} =
      (Nat.card F) ^ n := by
  rw [← Submodule.natCard_finrank_succ_and_le_and_not_le hV hH hAH hA]
  exact Nat.card_congr
    { toFun := fun f ↦
        ⟨f.1.upper, f.1.finrank_upper, le_of_eq_of_le f.2.1.symm f.1.lower_le_upper, f.2.2⟩
      invFun := fun B ↦ ⟨⟨A, B.1, hA, B.2.1, B.2.2.1⟩, rfl, B.2.2.2⟩
      left_inv := fun ⟨_, hfA, _⟩ ↦ Subtype.ext (Submodule.SubspaceFlag.ext hfA.symm rfl)
      right_inv := fun _ ↦ rfl }

/-- Structural and counting theorem for maximal cocliques in
`SimpleGraph.subspaceFlagKneserGraph F V n (n + 1)` containing the point-star on $P$:
when $|\mathcal{F}| \le \binom{2n}{n-1}_q \binom{n+1}{1}_q + \mathrm{ihringerBBSBound}(n, q) q^n$,
every flag $f \in \mathcal{F}$ with $P \not\le f.\mathrm{lower}$ satisfies $P \le f.\mathrm{upper}$,
and the number of upper $(n+1)$-subspaces appearing among such flags is at most
$\mathrm{ihringerBBSBound}(n, q)$. -/
theorem natCard_upper_of_pointStar_maximal {n : ℕ} (hn : 1 ≤ n)
    (hV : Module.finrank F V = 2 * n + 1) {P : Submodule F V} (hP : Module.finrank F P = 1)
    {ℱ : Set (Submodule.SubspaceFlag F V n (n + 1))}
    (hmax : Maximal (SimpleGraph.subspaceFlagKneserGraph F V n (n + 1)).IsIndepSet ℱ)
    (hPmem : ∀ f : Submodule.SubspaceFlag F V n (n + 1), P ≤ f.lower → f ∈ ℱ)
    (hℱ_le : Nat.card ℱ ≤
      qBinom (Nat.card F) (2 * n) (n - 1) * qBinom (Nat.card F) (n + 1) 1 +
        PaperLib.Combinatorics.SetFamily.ihringerBBSBound n (Nat.card F) * Nat.card F ^ n) :
    (∀ f ∈ ℱ, ¬ P ≤ f.lower → P ≤ f.upper) ∧
      Nat.card {B : Submodule F V //
        P ≤ B ∧ Module.finrank F B = n + 1 ∧ ∃ f ∈ ℱ, ¬ P ≤ f.lower ∧ f.upper = B} ≤
        PaperLib.Combinatorics.SetFamily.ihringerBBSBound n (Nat.card F) := by
  have : Finite V := Module.finite_of_finite F
  have hPupper : ∀ f ∈ ℱ, ¬ P ≤ f.lower → P ≤ f.upper := by
    intro f hf _
    by_contra hnot
    have hdisjPf : Disjoint f.upper P := Submodule.disjoint_of_finrank_eq_one_of_not_le hP hnot
    obtain ⟨A', hPA', hA', hdisj_fA'⟩ := Submodule.exists_le_and_finrank_eq_and_disjoint hdisjPf
      (r := n) (by rw [hP]; exact hn) (by rw [f.finrank_upper, hV]; omega)
    have hdisj_fA'' : Disjoint f.lower A' := hdisj_fA'.mono_left f.lower_le_upper
    obtain ⟨B', hA'B', hB', hdisj_fB'⟩ := Submodule.exists_le_and_finrank_eq_and_disjoint
      hdisj_fA'' (r := n + 1) (by rw [hA']; exact Nat.le_succ n)
      (by rw [f.finrank_lower, hV]; omega)
    let g : Submodule.SubspaceFlag F V n (n + 1) := ⟨A', B', hA', hB', hA'B'⟩
    have hg : g ∈ ℱ := hPmem g hPA'
    have hadj : (SimpleGraph.subspaceFlagKneserGraph F V n (n + 1)).Adj f g :=
      (SimpleGraph.subspaceFlagKneserGraph_adj_iff_disjoint hn).mpr
        ⟨hdisj_fB', hdisj_fA'.symm⟩
    exact hmax.1 hf hg hadj.ne hadj
  refine ⟨hPupper, ?_⟩
  let ℬ_P := {B : Submodule F V //
    P ≤ B ∧ Module.finrank F B = n + 1 ∧ ∃ f ∈ ℱ, ¬ P ≤ f.lower ∧ f.upper = B}
  have hB_full : ∀ B : ℬ_P, ∀ A : Submodule F V, A ≤ B.1 → Module.finrank F A = n →
      ∀ hAB : A ≤ B.1, ∀ hA : Module.finrank F A = n,
        (⟨A, B.1, hA, B.2.2.1, hAB⟩ : Submodule.SubspaceFlag F V n (n + 1)) ∈ ℱ := by
    intro B A _ _ hAB hA
    by_cases hPA : P ≤ A
    · exact hPmem _ hPA
    · let x : Submodule.SubspaceFlag F V n (n + 1) := ⟨A, B.1, hA, B.2.2.1, hAB⟩
      have hx_ind : (SimpleGraph.subspaceFlagKneserGraph F V n (n + 1)).IsIndepSet
          (insert x ℱ) := by
        rw [SimpleGraph.isIndepSet_subspaceFlagKneserGraph_iff_forall hn]
        have hx_not_adj : ∀ g ∈ ℱ, ¬ (Disjoint x.lower g.upper ∧ Disjoint g.lower x.upper) := by
          intro g hg ⟨hxg, hgx⟩
          by_cases hPg : P ≤ g.lower
          · have hPbot : P = ⊥ :=
              le_bot_iff.mp (hgx.le_bot.trans' (le_inf hPg B.2.1))
            rw [hPbot, finrank_bot] at hP
            omega
          · have hPg_up : P ≤ g.upper := hPupper g hg hPg
            obtain ⟨f₀, hf₀, hPf₀, hf₀B⟩ := B.2.2.2
            have hneP : B.1 ⊓ g.upper ≠ P := by
              intro heq
              have h1 : Disjoint f₀.lower g.upper := by
                rw [disjoint_iff, Submodule.eq_bot_iff]
                intro v ⟨hvf, hvg⟩
                have hvP : v ∈ P := heq ▸ ⟨hf₀B ▸ f₀.lower_le_upper hvf, hvg⟩
                exact (Submodule.disjoint_of_finrank_eq_one_of_not_le hP hPf₀).le_bot ⟨hvf, hvP⟩
              have h2 : Disjoint g.lower f₀.upper := by
                rw [disjoint_iff, Submodule.eq_bot_iff]
                intro v ⟨hvg, hvf⟩
                have hvP : v ∈ P := heq ▸ ⟨hf₀B ▸ hvf, g.lower_le_upper hvg⟩
                exact (Submodule.disjoint_of_finrank_eq_one_of_not_le hP hPg).le_bot ⟨hvg, hvP⟩
              have hadj : (SimpleGraph.subspaceFlagKneserGraph F V n (n + 1)).Adj f₀ g :=
                (SimpleGraph.subspaceFlagKneserGraph_adj_iff_disjoint hn).mpr ⟨h1, h2⟩
              exact hmax.1 hf₀ hg hadj.ne hadj
            have hPle : P ≤ B.1 ⊓ g.upper := le_inf B.2.1 hPg_up
            have hlt : P < B.1 ⊓ g.upper := lt_of_le_of_ne hPle hneP.symm
            have hdim_inf : 2 ≤ Module.finrank F ↥(B.1 ⊓ g.upper) := by
              have := Submodule.finrank_lt_finrank_of_lt hlt
              omega
            have hdisj_sub : ¬ Disjoint (A.comap B.1.subtype)
                ((B.1 ⊓ g.upper).comap B.1.subtype) := by
              apply Submodule.not_disjoint_of_finrank_lt_add
              have h1 : Module.finrank F ↥(A.comap B.1.subtype) = n :=
                (Submodule.comapSubtypeEquivOfLe hAB).finrank_eq.trans hA
              have h2 : Module.finrank F ↥((B.1 ⊓ g.upper).comap B.1.subtype) =
                  Module.finrank F ↥(B.1 ⊓ g.upper) :=
                (Submodule.comapSubtypeEquivOfLe (inf_le_left : B.1 ⊓ g.upper ≤ B.1)).finrank_eq
              rw [h1, h2, B.2.2.1]
              omega
            rw [disjoint_iff, Submodule.eq_bot_iff] at hdisj_sub
            apply hdisj_sub
            rintro ⟨v, hvB⟩ ⟨hvA, hv_inf⟩
            have hv0 : v = 0 := hxg.le_bot ⟨hvA, hv_inf.2⟩
            exact Subtype.ext hv0
        intro u hu w hw
        rcases hu with rfl | hu <;> rcases hw with rfl | hw
        · intro ⟨h1, _⟩
          have hbot : x.lower = ⊥ :=
            le_bot_iff.mp (h1.le_bot.trans' (le_inf le_rfl x.lower_le_upper))
          have hdim := x.finrank_lower
          rw [hbot, finrank_bot] at hdim
          omega
        · exact hx_not_adj w hw
        · intro ⟨h1, h2⟩; exact hx_not_adj u hu ⟨h2, h1⟩
        · intro hdisj
          have hadj := (SimpleGraph.subspaceFlagKneserGraph_adj_iff_disjoint hn).mpr hdisj
          exact hmax.1 hu hw hadj.ne hadj
      exact hmax.2 hx_ind (Set.subset_insert x ℱ) (Set.mem_insert x ℱ)
  have hsplit := natCard_split (fun f : ℱ ↦ P ≤ f.1.lower)
  have hstar_eq : Nat.card {f : ℱ // P ≤ f.1.lower} =
      qBinom (Nat.card F) (2 * n) (n - 1) * qBinom (Nat.card F) (n + 1) 1 := by
    have h1 : Nat.card {f : ℱ // P ≤ f.1.lower} =
        Nat.card {f : Submodule.SubspaceFlag F V n (n + 1) // P ≤ f.lower} :=
      Nat.card_congr
        { toFun := fun f ↦ ⟨f.1.1, f.2⟩
          invFun := fun f ↦ ⟨⟨f.1, hPmem f.1 f.2⟩, f.2⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
    have hq2 : 2 ≤ Nat.card F := Nat.lt_iff_add_one_le.mp Finite.one_lt_card
    rw [h1, Submodule.SubspaceFlag.natCard_le_lower P (by rw [hP]; exact hn) (Nat.le_succ n),
      hV, hP, show 2 * n + 1 - 1 = 2 * n by omega, show n + 1 - 1 = n by omega,
      qBinom_two_mul_mul_pred_eq hq2 hn]
  have hnonstar_eq : Nat.card {f : ℱ // ¬ P ≤ f.1.lower} =
      Nat.card ℬ_P * Nat.card F ^ n := by
    let proj : {f : ℱ // ¬ P ≤ f.1.lower} → ℬ_P := fun f ↦
      ⟨f.1.1.upper, hPupper f.1.1 f.1.2 f.2, f.1.1.finrank_upper, f.1.1, f.1.2, f.2, rfl⟩
    cases nonempty_fintype ℬ_P
    rw [← Nat.card_congr (Equiv.sigmaFiberEquiv proj), Nat.card_sigma]
    have hfib : ∀ B : ℬ_P, Nat.card {f : {f : ℱ // ¬ P ≤ f.1.lower} // proj f = B} =
        Nat.card F ^ n := fun B ↦ by
      have hc := natCard_subspace_le_not_le_point B.2.1 hP B.2.2.1 hn (Nat.le_succ n)
      rw [Nat.add_sub_cancel, qBinom_self, mul_one] at hc
      rw [← hc]
      refine Nat.card_congr
        { toFun := fun f ↦ ⟨f.1.1.1.lower,
            f.1.1.1.lower_le_upper.trans_eq (congrArg Subtype.val f.2),
            f.1.1.1.finrank_lower, f.1.2⟩
          invFun := fun A ↦
            ⟨⟨⟨⟨A.1, B.1, A.2.2.1, B.2.2.1, A.2.1⟩, hB_full B A.1 A.2.1 A.2.2.1 A.2.1 A.2.2.1⟩,
              A.2.2.2⟩, rfl⟩
          left_inv := fun ⟨⟨⟨f, hf⟩, hPf⟩, hproj⟩ ↦ by
            have hB_eq : f.upper = B.1 := congrArg Subtype.val hproj
            exact Subtype.ext (Subtype.ext (Subtype.ext
              (Submodule.SubspaceFlag.ext rfl hB_eq.symm)))
          right_inv := fun _ ↦ rfl }
    simp_rw [hfib, Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, smul_eq_mul]
  rw [hstar_eq, hnonstar_eq] at hsplit
  have hpow_pos : 0 < Nat.card F ^ n := Nat.pow_pos (Nat.zero_lt_of_lt Finite.one_lt_card)
  have hmul : Nat.card ℬ_P * Nat.card F ^ n ≤
    PaperLib.Combinatorics.SetFamily.ihringerBBSBound n (Nat.card F) * Nat.card F ^ n := by
    omega
  exact Nat.le_of_mul_le_mul_right hmul hpow_pos

/-- Upper bound $\binom{2n - 1}{n}_q q^n$ on $(n, n+1)$-flags `(A, B)` satisfying
$P \not\le A$ and $P \le B \le H$, where $\dim_F P = 1$, $\dim_F H = 2n$, and $P \le H$. -/
theorem natCard_extra_case3_le {n : ℕ} (hn : 1 ≤ n)
    {P H : Submodule F V} (hP : Module.finrank F P = 1)
    (hH : Module.finrank F H = 2 * n) (hPH : P ≤ H) :
    Nat.card {f : Submodule.SubspaceFlag F V n (n + 1) //
        ¬ P ≤ f.lower ∧ P ≤ f.upper ∧ f.upper ≤ H} ≤
      qBinom (Nat.card F) (2 * n - 1) n * Nat.card F ^ n := by
  have : Finite V := Module.finite_of_finite F
  have hc := natCard_subspace_le_not_le_point hPH hP hH hn (by omega : n ≤ 2 * n)
  rw [mul_comm] at hc
  rw [← hc]
  refine Nat.card_le_card_of_injective
    (fun f ↦ ⟨f.1.lower, f.1.lower_le_upper.trans f.2.2.2, f.1.finrank_lower, f.2.1⟩) ?_
  intro f₁ f₂ h
  have hlow : f₁.1.lower = f₂.1.lower := congrArg Subtype.val h
  have hup₁ := flag_upper_eq_sup_of_not_le hP f₁.2.1 f₁.2.2.1
  have hup₂ := flag_upper_eq_sup_of_not_le hP f₂.2.1 f₂.2.2.1
  exact Subtype.ext (Submodule.SubspaceFlag.ext hlow (by rw [hup₁, hup₂, hlow]))

/-- Upper bound $\binom{2n - 1}{n - 1}_q q^n$ on $(n, n+1)$-flags `(A, B)` in a
$(2n+1)$-dimensional space $V$ satisfying $P \not\le A$ and $L \le B$, where
$\dim_F P = 1$, $\dim_F L = 2$, and $P \le L$. -/
theorem natCard_extra_case4_le {n : ℕ} (hn : 1 ≤ n)
    (hV : Module.finrank F V = 2 * n + 1) {P L : Submodule F V}
    (hP : Module.finrank F P = 1) (hL : Module.finrank F L = 2) (hPL : P ≤ L) :
    Nat.card {f : Submodule.SubspaceFlag F V n (n + 1) // ¬ P ≤ f.lower ∧ L ≤ f.upper} ≤
      qBinom (Nat.card F) (2 * n - 1) (n - 1) * Nat.card F ^ n := by
  have : Finite V := Module.finite_of_finite F
  let Uppers := {B : Submodule F V // L ≤ B ∧ B ≤ ⊤ ∧ Module.finrank F B = n + 1}
  let Target := {f : Submodule.SubspaceFlag F V n (n + 1) // ¬ P ≤ f.lower ∧ L ≤ f.upper}
  let toUpper : Target → Uppers := fun f ↦ ⟨f.1.upper, f.2.2, le_top, f.1.finrank_upper⟩
  cases nonempty_fintype Uppers
  have hUppers : Nat.card Uppers = qBinom (Nat.card F) (2 * n - 1) (n - 1) := by
    have h1 : Nat.card Uppers =
        Nat.card {B : Submodule F V // L ≤ B ∧ B ≤ ⊤ ∧
          Module.finrank F B = Module.finrank F L + (n - 1)} :=
      Nat.card_congr (Equiv.subtypeEquivRight fun B ↦
        and_congr_right fun _ ↦ and_congr_right fun _ ↦ by
          rw [hL, show 2 + (n - 1) = n + 1 by omega])
    rw [h1, Submodule.natCard_le_and_le_and_finrank_eq (le_top : L ≤ ⊤) (n - 1),
      finrank_top, hV, hL, show 2 * n + 1 - 2 = 2 * n - 1 by omega]
  rw [← Nat.card_congr (Equiv.sigmaFiberEquiv toUpper), Nat.card_sigma, ← hUppers,
    Nat.card_eq_fintype_card (α := Uppers), ← Finset.card_univ, ← smul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_le_sum fun B _ ↦ le_of_eq ?_
  have hc := natCard_subspace_le_not_le_point (hPL.trans B.2.1) hP B.2.2.2 hn (Nat.le_succ n)
  rw [Nat.add_sub_cancel, qBinom_self, mul_one] at hc
  rw [← hc]
  exact Nat.card_congr
    { toFun := fun ⟨f, hB⟩ ↦
        ⟨f.1.lower, f.1.lower_le_upper.trans_eq (congrArg Subtype.val hB),
          f.1.finrank_lower, f.2.1⟩
      invFun := fun A ↦ ⟨⟨⟨A.1, B.1, A.2.2.1, B.2.2.2, A.2.1⟩, A.2.2.2, B.2.1⟩, rfl⟩
      left_inv := fun ⟨⟨f, _, _⟩, hB⟩ ↦ Subtype.ext (Subtype.ext
        (Submodule.SubspaceFlag.ext rfl (congrArg Subtype.val hB).symm))
      right_inv := fun _ ↦ rfl }

/-- Upper bound $\binom{2n - 1}{n - 1}_q q^n$ on $(n, n+1)$-flags `(A, B)` in a
$(2n+1)$-dimensional space $V$ satisfying $B \not\le H$, $P \le A$, and $A \le H$, where
$\dim_F H = 2n$, $\dim_F P = 1$, and $P \le H$. -/
theorem natCard_extra_case1_le {n : ℕ} (hn : 1 ≤ n)
    (hV : Module.finrank F V = 2 * n + 1) {H P : Submodule F V}
    (hH : Module.finrank F H = 2 * n) (hP : Module.finrank F P = 1) (hPH : P ≤ H) :
    Nat.card {f : Submodule.SubspaceFlag F V n (n + 1) //
        ¬ f.upper ≤ H ∧ P ≤ f.lower ∧ f.lower ≤ H} ≤
      qBinom (Nat.card F) (2 * n - 1) (n - 1) * Nat.card F ^ n := by
  have : Finite V := Module.finite_of_finite F
  let Lowers := {A : Submodule F V // P ≤ A ∧ A ≤ H ∧ Module.finrank F A = n}
  let Target := {f : Submodule.SubspaceFlag F V n (n + 1) //
    ¬ f.upper ≤ H ∧ P ≤ f.lower ∧ f.lower ≤ H}
  let toLower : Target → Lowers := fun f ↦ ⟨f.1.lower, f.2.2.1, f.2.2.2, f.1.finrank_lower⟩
  cases nonempty_fintype Lowers
  have hLowers : Nat.card Lowers = qBinom (Nat.card F) (2 * n - 1) (n - 1) := by
    have h1 : Nat.card Lowers =
        Nat.card {A : Submodule F V // P ≤ A ∧ A ≤ H ∧
          Module.finrank F A = Module.finrank F P + (n - 1)} :=
      Nat.card_congr (Equiv.subtypeEquivRight fun A ↦
        and_congr_right fun _ ↦ and_congr_right fun _ ↦ by
          rw [hP, show 1 + (n - 1) = n by omega])
    rw [h1, Submodule.natCard_le_and_le_and_finrank_eq hPH (n - 1), hH, hP]
  rw [← Nat.card_congr (Equiv.sigmaFiberEquiv toLower), Nat.card_sigma, ← hLowers,
    Nat.card_eq_fintype_card (α := Lowers), ← Finset.card_univ, ← smul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_le_sum fun A _ ↦ le_of_eq ?_
  rw [← natCard_flag_upper_not_le_of_lower hV hH A.2.2.2 A.2.2.1]
  exact Nat.card_congr
    { toFun := fun ⟨f, hA⟩ ↦ ⟨f.1, congrArg Subtype.val hA, f.2.1⟩
      invFun := fun f ↦ ⟨⟨f.1, f.2.2, f.2.1.symm ▸ A.2.1, f.2.1.symm ▸ A.2.2.1⟩, Subtype.ext f.2.1⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

/-- Upper bound $\binom{2n - 1}{n}_q q^n$ on $(n, n+1)$-flags `(A, B)` in a
$(2n+1)$-dimensional space $V$ satisfying $B \not\le H$ and $A \le X$, where
$\dim_F H = 2n$, $\dim_F X = 2n - 1$, and $X \le H$. -/
theorem natCard_extra_case2_le {n : ℕ}
    (hV : Module.finrank F V = 2 * n + 1) {H X : Submodule F V}
    (hH : Module.finrank F H = 2 * n) (hX : Module.finrank F X = 2 * n - 1) (hXH : X ≤ H) :
    Nat.card {f : Submodule.SubspaceFlag F V n (n + 1) // ¬ f.upper ≤ H ∧ f.lower ≤ X} ≤
      qBinom (Nat.card F) (2 * n - 1) n * Nat.card F ^ n := by
  have : Finite V := Module.finite_of_finite F
  let Lowers := {A : Submodule F V // A ≤ X ∧ Module.finrank F A = n}
  let Target := {f : Submodule.SubspaceFlag F V n (n + 1) // ¬ f.upper ≤ H ∧ f.lower ≤ X}
  let toLower : Target → Lowers := fun f ↦ ⟨f.1.lower, f.2.2, f.1.finrank_lower⟩
  cases nonempty_fintype Lowers
  have hLowers : Nat.card Lowers = qBinom (Nat.card F) (2 * n - 1) n := by
    rw [Submodule.natCard_le_and_finrank_eq X n, hX]
  rw [← Nat.card_congr (Equiv.sigmaFiberEquiv toLower), Nat.card_sigma, ← hLowers,
    Nat.card_eq_fintype_card (α := Lowers), ← Finset.card_univ, ← smul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_le_sum fun A _ ↦ le_of_eq ?_
  rw [← natCard_flag_upper_not_le_of_lower hV hH A.2.2 (A.2.1.trans hXH)]
  exact Nat.card_congr
    { toFun := fun ⟨f, hA⟩ ↦ ⟨f.1, congrArg Subtype.val hA, f.2.1⟩
      invFun := fun f ↦ ⟨⟨f.1, f.2.2, f.2.1.symm ▸ A.2.1⟩, Subtype.ext f.2.1⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

/-- If $\mathcal{F}$ contains the hyperplane-star on a $2n$-subspace $H$ and
$|\mathcal{F}| \le \binom{2n}{n - 1}_q \binom{n + 1}{1}_q + \mathrm{ihringerBBSBound}(n, q) q^n$,
then at most $\mathrm{ihringerBBSBound}(n, q) q^n$ flags in $\mathcal{F}$ have upper subspace
not contained in $H$. -/
theorem natCard_extra_case5H_le {n : ℕ} (hn : 1 ≤ n)
    {H : Submodule F V} (hH : Module.finrank F H = 2 * n)
    {ℱ : Set (Submodule.SubspaceFlag F V n (n + 1))}
    (hHmem : ∀ f : Submodule.SubspaceFlag F V n (n + 1), f.upper ≤ H → f ∈ ℱ)
    (hℱ_le : Nat.card ℱ ≤
      qBinom (Nat.card F) (2 * n) (n - 1) * qBinom (Nat.card F) (n + 1) 1 +
        PaperLib.Combinatorics.SetFamily.ihringerBBSBound n (Nat.card F) * Nat.card F ^ n) :
    Nat.card {f : Submodule.SubspaceFlag F V n (n + 1) // f ∈ ℱ ∧ ¬ f.upper ≤ H} ≤
      PaperLib.Combinatorics.SetFamily.ihringerBBSBound n (Nat.card F) * Nat.card F ^ n := by
  have hsplit := natCard_split (fun f : ℱ ↦ f.1.upper ≤ H)
  have hstar : Nat.card {f : ℱ // f.1.upper ≤ H} =
      qBinom (Nat.card F) (2 * n) (n - 1) * qBinom (Nat.card F) (n + 1) 1 := by
    have h1 : Nat.card {f : ℱ // f.1.upper ≤ H} =
        Nat.card {f : Submodule.SubspaceFlag F V n (n + 1) // f.upper ≤ H} :=
      Nat.card_congr
        { toFun := fun f ↦ ⟨f.1.1, f.2⟩
          invFun := fun f ↦ ⟨⟨f.1, hHmem f.1 f.2⟩, f.2⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
    rw [h1, Submodule.SubspaceFlag.natCard_upper_le H n (n + 1), hH,
      ← qBinom_symm (Nat.card F) (show n + 1 ≤ 2 * n by omega),
      ← qBinom_symm (Nat.card F) (show n ≤ n + 1 by omega),
      show 2 * n - (n + 1) = n - 1 by omega, show n + 1 - n = 1 by omega]
  have hcompl : Nat.card {f : ℱ // ¬ f.1.upper ≤ H} =
      Nat.card {f : Submodule.SubspaceFlag F V n (n + 1) // f ∈ ℱ ∧ ¬ f.upper ≤ H} :=
    Nat.card_congr
      { toFun := fun f ↦ ⟨f.1.1, f.1.2, f.2⟩
        invFun := fun f ↦ ⟨⟨f.1, f.2.1⟩, f.2.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  rw [hstar, hcompl] at hsplit
  omega

end CocliqueCounting

/-! ### 3. Spectral / Bipartite Avoiding-Flag & Cauchy–Schwarz Slice Bounds -/

section SpectralAndAvoidingBounds

variable {F V : Type*} [DivisionRing F] [Finite F] [AddCommGroup V] [Module F V]
  [FiniteDimensional F V]

/-- Quantitative Bose–Burton lower bound on $n$-subspaces avoiding a point family $\mathcal{P}$
of cardinality $|\mathcal{P}| < \binom{n + 2}{1}_q$ in a $(2n + 1)$-dimensional vector space $V$. -/
theorem natCard_avoiding_subspaces_ge {n : ℕ} (hn : 1 ≤ n)
    (hV : Module.finrank F V = 2 * n + 1) (Pset : Set (Submodule F V))
    (hPset : ∀ P ∈ Pset, Module.finrank F P = 1)
    (hcard : Nat.card Pset < qBinom (Nat.card F) (n + 2) 1) :
    ((qBinom (Nat.card F) (n + 2) 1 - Nat.card Pset : ℕ) : ℝ) *
        (Nat.card F : ℝ) ^ (n ^ 2 + n - 2) ≤
      ((Nat.card F : ℝ) + 1) ^ (n - 1) *
        (Nat.card {A : Submodule F V // Module.finrank F A = n ∧ ∀ P ∈ Pset, ¬ P ≤ A} : ℝ) := by
  have hbound := Submodule.pow_add_one_mul_natCard_disjoint_ge (k := n) (S := Pset) hn
    (by omega) hPset (by rw [hV, show 2 * n + 1 - n + 1 = n + 2 by omega]; exact hcard)
  rw [hV, show 2 * n + 1 - n + 1 = n + 2 by omega] at hbound
  have hexp' : (n + 2) * (n - 1) = n ^ 2 + n - 2 := by
    have hn2 : 2 ≤ n ^ 2 + n := by nlinarith
    zify [hn, hn2]
    ring
  rw [hexp'] at hbound
  exact_mod_cast hbound

/-- Projective dual quantitative Bose–Burton lower bound on $(n + 1)$-subspaces not contained in
any hyperplane of a family $\mathcal{H}$ of cardinality $|\mathcal{H}| < \binom{n + 2}{1}_q$ in a
$(2n + 1)$-dimensional vector space $V$. -/
theorem natCard_avoiding_hyperplanes_ge {n : ℕ} (hn : 1 ≤ n)
    (hV : Module.finrank F V = 2 * n + 1) (ℋ : Set (Submodule F V))
    (hℋ : ∀ H ∈ ℋ, Module.finrank F H = 2 * n)
    (hcard : Nat.card ℋ < qBinom (Nat.card F) (n + 2) 1) :
    ((qBinom (Nat.card F) (n + 2) 1 - Nat.card ℋ : ℕ) : ℝ) *
        (Nat.card F : ℝ) ^ (n ^ 2 + n - 2) ≤
      ((Nat.card F : ℝ) + 1) ^ (n - 1) *
        (Nat.card {B : Submodule F V // Module.finrank F B = n + 1 ∧ ∀ H ∈ ℋ, ¬ B ≤ H} : ℝ) := by
  let Pset : Set (Submodule F (Module.Dual F V)) := Submodule.dualAnnihilator '' ℋ
  have hVdual : Module.finrank F (Module.Dual F V) = 2 * n + 1 := by
    rw [Subspace.dual_finrank_eq, hV]
  have hPset : ∀ P ∈ Pset, Module.finrank F P = 1 := by
    rintro _ ⟨H, hH, rfl⟩
    have hadd := Subspace.finrank_add_finrank_dualAnnihilator_eq H
    have hHdim := hℋ H hH
    omega
  have hPcard : Nat.card Pset = Nat.card ℋ :=
    Nat.card_image_of_injective (fun (_ _ : Submodule F V) h ↦ Subspace.dualAnnihilator_inj.mp h) ℋ
  have hdual := natCard_avoiding_subspaces_ge (V := Module.Dual F V) hn hVdual Pset hPset
    (hPcard ▸ hcard)
  have hcongr :
      Nat.card {A : Submodule F (Module.Dual F V) //
          Module.finrank F A = n ∧ ∀ P ∈ Pset, ¬ P ≤ A} =
        Nat.card {B : Submodule F V // Module.finrank F B = n + 1 ∧ ∀ H ∈ ℋ, ¬ B ≤ H} :=
    Nat.card_congr
      { toFun := fun A ↦
          ⟨A.1.dualCoannihilator,
            by have hadd := Subspace.finrank_add_finrank_dualCoannihilator_eq A.1
               have hA := A.2.1; omega,
            fun H hH hle ↦ A.2.2 H.dualAnnihilator ⟨H, hH, rfl⟩ (by
              rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := A.1)]
              exact Subspace.dualAnnihilator_le_dualAnnihilator_iff.mpr hle)⟩
        invFun := fun B ↦
          ⟨B.1.dualAnnihilator,
            by have hadd := Subspace.finrank_add_finrank_dualAnnihilator_eq B.1
               have hB := B.2.1; omega,
            by rintro _ ⟨H, hH, rfl⟩ hle
               exact B.2.2 H hH (Subspace.dualAnnihilator_le_dualAnnihilator_iff.mp hle)⟩
        left_inv := fun _ ↦ Subtype.ext Subspace.dualCoannihilator_dualAnnihilator_eq
        right_inv := fun _ ↦ Subtype.ext Subspace.dualAnnihilator_dualCoannihilator_eq }
  rwa [hPcard, hcongr] at hdual

omit [FiniteDimensional F V] in
private lemma natCard_flag_pairs_eq_incl_pairs {n : ℕ}
    {𝒜 ℬ : Set (Submodule F V)} (h𝒜 : ∀ A ∈ 𝒜, Module.finrank F A = n)
    (hℬ : ∀ B ∈ ℬ, Module.finrank F B = n + 1) :
    Nat.card {f : Submodule.SubspaceFlag F V n (n + 1) // f.lower ∈ 𝒜 ∧ f.upper ∈ ℬ} =
      Nat.card {p : 𝒜 × ℬ // p.1.1 ≤ p.2.1} :=
  Nat.card_congr
    { toFun := fun f ↦ ⟨(⟨f.1.lower, f.2.1⟩, ⟨f.1.upper, f.2.2⟩), f.1.lower_le_upper⟩
      invFun := fun p ↦
        ⟨⟨p.1.1.1, p.1.2.1, h𝒜 p.1.1.1 p.1.1.2, hℬ p.1.2.1 p.1.2.2, p.2⟩,
          p.1.1.2, p.1.2.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

/-- Bipartite expander-mixing lower bound for $(n, n+1)$-flags `(A, B)` with $A \in \mathcal{A}$
and $B \in \mathcal{B}$ in a $(2n + 1)$-dimensional space $V$. -/
theorem natCard_flag_pairs_lower_bound {n : ℕ} (hV : Module.finrank F V = 2 * n + 1)
    {𝒜 ℬ : Set (Submodule F V)} (h𝒜 : ∀ A ∈ 𝒜, Module.finrank F A = n)
    (hℬ : ∀ B ∈ ℬ, Module.finrank F B = n + 1) :
    (qBinom (Nat.card F) (n + 1) 1 : ℝ) * (Nat.card 𝒜 : ℝ) * (Nat.card ℬ : ℝ) /
        (qBinom (Nat.card F) (2 * n + 1) n : ℝ) -
      Real.sqrt ((Nat.card F : ℝ) * (qBinom (Nat.card F) n 1 : ℝ) ^ 2 *
        (Nat.card 𝒜 : ℝ) * (Nat.card ℬ : ℝ)) ≤
      (Nat.card {f : Submodule.SubspaceFlag F V n (n + 1) // f.lower ∈ 𝒜 ∧ f.upper ∈ ℬ} : ℝ) := by
  have hmix := PaperLib.Submodule.abs_natCard_incl_sub_le (k := n) (F := F) (V := V)
    (by omega) (by omega) h𝒜 hℬ
  rw [hV, show 2 * n + 1 - n - 1 = n by omega, ← natCard_flag_pairs_eq_incl_pairs h𝒜 hℬ] at hmix
  have hsq : (Nat.card F : ℝ) * (qBinom (Nat.card F) n 1 : ℝ) *
      (qBinom (Nat.card F) n 1 : ℝ) * (Nat.card 𝒜 : ℝ) * (Nat.card ℬ : ℝ) =
      (Nat.card F : ℝ) * (qBinom (Nat.card F) n 1 : ℝ) ^ 2 *
      (Nat.card 𝒜 : ℝ) * (Nat.card ℬ : ℝ) := by ring
  rw [hsq] at hmix
  linarith [(abs_sub_le_iff.mp hmix).2]

/-- Complementary bipartite expander-mixing lower bound for $(n, n+1)$-flags `(A, B)` with
$A \in \mathcal{A}$ and $B \in \mathcal{B}$ in terms of the complement
$\{B \mid \dim_F B = n + 1 \wedge B \notin \mathcal{B}\}$. -/
theorem natCard_flag_pairs_compl_lower_bound {n : ℕ} (hV : Module.finrank F V = 2 * n + 1)
    {𝒜 ℬ : Set (Submodule F V)} (h𝒜 : ∀ A ∈ 𝒜, Module.finrank F A = n) :
    (qBinom (Nat.card F) (n + 1) 1 : ℝ) * (Nat.card 𝒜 : ℝ) -
      ((qBinom (Nat.card F) (n + 1) 1 : ℝ) * (Nat.card 𝒜 : ℝ) *
        (Nat.card {B : Submodule F V // Module.finrank F B = n + 1 ∧ B ∉ ℬ} : ℝ) /
        (qBinom (Nat.card F) (2 * n + 1) n : ℝ) +
      Real.sqrt ((Nat.card F : ℝ) * (qBinom (Nat.card F) n 1 : ℝ) ^ 2 *
        (Nat.card 𝒜 : ℝ) *
        (Nat.card {B : Submodule F V // Module.finrank F B = n + 1 ∧ B ∉ ℬ} : ℝ))) ≤
      (Nat.card {f : Submodule.SubspaceFlag F V n (n + 1) // f.lower ∈ 𝒜 ∧ f.upper ∈ ℬ} : ℝ) := by
  have : Finite V := Module.finite_of_finite F
  let ℬc : Set (Submodule F V) := {B : Submodule F V | Module.finrank F B = n + 1 ∧ B ∉ ℬ}
  have hℬc : ∀ B ∈ ℬc, Module.finrank F B = n + 1 := fun _ hB ↦ hB.1
  have hℬc_card : Nat.card ℬc =
      Nat.card {B : Submodule F V // Module.finrank F B = n + 1 ∧ B ∉ ℬ} := rfl
  have htot : Nat.card {f : Submodule.SubspaceFlag F V n (n + 1) // f.lower ∈ 𝒜} =
      Nat.card 𝒜 * qBinom (Nat.card F) (n + 1) 1 := by
    let proj : {f : Submodule.SubspaceFlag F V n (n + 1) // f.lower ∈ 𝒜} → ↥𝒜 :=
      fun f ↦ ⟨f.1.lower, f.2⟩
    cases nonempty_fintype ↥𝒜
    rw [← Nat.card_congr (Equiv.sigmaFiberEquiv proj), Nat.card_sigma]
    have hfib : ∀ A : ↥𝒜,
        Nat.card {f : {f : Submodule.SubspaceFlag F V n (n + 1) // f.lower ∈ 𝒜} // proj f = A} =
          qBinom (Nat.card F) (n + 1) 1 := fun A ↦ by
      have hlo := Submodule.SubspaceFlag.natCard_lower_eq (F := F) (V := V) (r := n) (s := n + 1)
        (h𝒜 A.1 A.2) (Nat.le_succ n)
      rw [hV, show 2 * n + 1 - n = n + 1 by omega, show n + 1 - n = 1 by omega] at hlo
      rw [← hlo]
      exact Nat.card_congr
        { toFun := fun ⟨f, hA⟩ ↦ ⟨f.1, congrArg Subtype.val hA⟩
          invFun := fun f ↦ ⟨⟨f.1, Eq.mpr (congrArg (· ∈ 𝒜) f.2) A.2⟩, Subtype.ext f.2⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
    simp_rw [hfib, Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, smul_eq_mul]
  have hsplit := natCard_split (fun f : {f : Submodule.SubspaceFlag F V n (n + 1) // f.lower ∈ 𝒜} ↦
    f.1.upper ∈ ℬ)
  have hin : Nat.card {f : {f : Submodule.SubspaceFlag F V n (n + 1) // f.lower ∈ 𝒜} //
        f.1.upper ∈ ℬ} =
      Nat.card {f : Submodule.SubspaceFlag F V n (n + 1) // f.lower ∈ 𝒜 ∧ f.upper ∈ ℬ} :=
    Nat.card_congr
      { toFun := fun f ↦ ⟨f.1.1, f.1.2, f.2⟩
        invFun := fun f ↦ ⟨⟨f.1, f.2.1⟩, f.2.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  have hout : Nat.card {f : {f : Submodule.SubspaceFlag F V n (n + 1) // f.lower ∈ 𝒜} //
        f.1.upper ∉ ℬ} =
      Nat.card {p : 𝒜 × ℬc // p.1.1 ≤ p.2.1} := by
    rw [← natCard_flag_pairs_eq_incl_pairs h𝒜 hℬc]
    exact Nat.card_congr
      { toFun := fun f ↦ ⟨f.1.1, f.1.2, f.1.1.finrank_upper, f.2⟩
        invFun := fun f ↦ ⟨⟨f.1, f.2.1⟩, f.2.2.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  rw [hin, hout, htot] at hsplit
  have hmix := PaperLib.Submodule.abs_natCard_incl_sub_le (k := n) (F := F) (V := V)
    (by omega) (by omega) h𝒜 hℬc
  rw [hV, show 2 * n + 1 - n - 1 = n by omega, hℬc_card] at hmix
  have hsq : (Nat.card F : ℝ) * (qBinom (Nat.card F) n 1 : ℝ) *
      (qBinom (Nat.card F) n 1 : ℝ) * (Nat.card 𝒜 : ℝ) *
      (Nat.card {B : Submodule F V // Module.finrank F B = n + 1 ∧ B ∉ ℬ} : ℝ) =
      (Nat.card F : ℝ) * (qBinom (Nat.card F) n 1 : ℝ) ^ 2 *
      (Nat.card 𝒜 : ℝ) *
      (Nat.card {B : Submodule F V // Module.finrank F B = n + 1 ∧ B ∉ ℬ} : ℝ) := by ring
  rw [hsq] at hmix
  have hcompl_ub : (Nat.card {p : 𝒜 × ℬc // p.1.1 ≤ p.2.1} : ℝ) ≤
      (qBinom (Nat.card F) (n + 1) 1 : ℝ) * (Nat.card 𝒜 : ℝ) *
        (Nat.card {B : Submodule F V // Module.finrank F B = n + 1 ∧ B ∉ ℬ} : ℝ) /
        (qBinom (Nat.card F) (2 * n + 1) n : ℝ) +
      Real.sqrt ((Nat.card F : ℝ) * (qBinom (Nat.card F) n 1 : ℝ) ^ 2 *
        (Nat.card 𝒜 : ℝ) *
        (Nat.card {B : Submodule F V // Module.finrank F B = n + 1 ∧ B ∉ ℬ} : ℝ)) := by
    linarith [(abs_sub_le_iff.mp hmix).1]
  have hsplit_r : (Nat.card {f : Submodule.SubspaceFlag F V n (n + 1) //
        f.lower ∈ 𝒜 ∧ f.upper ∈ ℬ} : ℝ) +
      (Nat.card {p : 𝒜 × ℬc // p.1.1 ≤ p.2.1} : ℝ) =
      (Nat.card 𝒜 : ℝ) * (qBinom (Nat.card F) (n + 1) 1 : ℝ) := by
    have h := congrArg (Nat.cast (R := ℝ)) hsplit
    simpa [qBinom_natCast] using h
  linarith

/-- Cauchy–Schwarz and second-moment upper bound on the number of $(n, n+1)$-flags `(A, B)` with
$A \in \mathcal{A}$ and $B \in \mathcal{S}$ in a $(2n + 1)$-dimensional vector space $V$. -/
theorem natCard_flag_pairs_in_sliceSet_le {n : ℕ} (hV : Module.finrank F V = 2 * n + 1)
    {𝒜 𝒮 : Set (Submodule F V)} (h𝒜 : ∀ A ∈ 𝒜, Module.finrank F A = n)
    (h𝒮 : ∀ B ∈ 𝒮, Module.finrank F B = n + 1) :
    (Nat.card {f : Submodule.SubspaceFlag F V n (n + 1) // f.lower ∈ 𝒜 ∧ f.upper ∈ 𝒮} : ℝ) ^ 2 ≤
      (Nat.card 𝒮 : ℝ) *
        ((qBinom (Nat.card F) (n + 1) 1 : ℝ) ^ 2 * (Nat.card 𝒜 : ℝ) ^ 2 /
          (qBinom (Nat.card F) (2 * n + 1) n : ℝ) +
        (Nat.card F : ℝ) * (qBinom (Nat.card F) n 1 : ℝ) ^ 2 * (Nat.card 𝒜 : ℝ)) := by
  classical
  let Target := {f : Submodule.SubspaceFlag F V n (n + 1) // f.lower ∈ 𝒜 ∧ f.upper ∈ 𝒮}
  let toSlice : Target → Grassmann.Slice F V (n + 1) := fun f ↦ ⟨f.1.upper, f.1.finrank_upper⟩
  have hsum_nat : Nat.card Target = ∑ B : Grassmann.Slice F V (n + 1),
      if B.1 ∈ 𝒮 then Nat.card {A : Submodule F V // A ∈ 𝒜 ∧ A ≤ B.1} else 0 := by
    rw [← Nat.card_congr (Equiv.sigmaFiberEquiv toSlice), Nat.card_sigma]
    refine Finset.sum_congr rfl fun B _ ↦ ?_
    by_cases hB : B.1 ∈ 𝒮
    · simp only [hB, ↓reduceIte]
      exact Nat.card_congr
        { toFun := fun ⟨f, hfB⟩ ↦
            ⟨f.1.lower, f.2.1, f.1.lower_le_upper.trans_eq (congrArg Subtype.val hfB)⟩
          invFun := fun A ↦
            ⟨⟨⟨A.1, B.1, h𝒜 A.1 A.2.1, B.2, A.2.2⟩, A.2.1, hB⟩, rfl⟩
          left_inv := fun ⟨⟨f, _, _⟩, hfB⟩ ↦ Subtype.ext (Subtype.ext
            (Submodule.SubspaceFlag.ext rfl (congrArg Subtype.val hfB).symm))
          right_inv := fun _ ↦ rfl }
    · simp only [hB, ↓reduceIte]
      have hempty : IsEmpty {f : Target // toSlice f = B} := ⟨fun ⟨f, hfB⟩ ↦
        hB (congrArg Subtype.val hfB ▸ f.2.2)⟩
      exact Nat.card_of_isEmpty
  have hsum_real : (Nat.card Target : ℝ) = ∑ B : Grassmann.Slice F V (n + 1),
      (if B.1 ∈ 𝒮 then (1 : ℝ) else 0) *
        (Nat.card {A : Submodule F V // A ∈ 𝒜 ∧ A ≤ B.1} : ℝ) := by
    rw [hsum_nat, Nat.cast_sum]
    refine Finset.sum_congr rfl fun B _ ↦ ?_
    by_cases hB : B.1 ∈ 𝒮 <;> simp [hB]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Grassmann.Slice F V (n + 1)))
    (fun B ↦ if B.1 ∈ 𝒮 then (1 : ℝ) else 0)
    (fun B ↦ (Nat.card {A : Submodule F V // A ∈ 𝒜 ∧ A ≤ B.1} : ℝ))
  have hS_sq : (∑ B : Grassmann.Slice F V (n + 1), (if B.1 ∈ 𝒮 then (1 : ℝ) else 0) ^ 2) =
      (Nat.card 𝒮 : ℝ) := by
    have hterm : ∀ B : Grassmann.Slice F V (n + 1),
        (if B.1 ∈ 𝒮 then (1 : ℝ) else 0) ^ 2 = if B.1 ∈ 𝒮 then (1 : ℝ) else 0 := fun B ↦ by
      by_cases hB : B.1 ∈ 𝒮 <;> simp [hB]
    simp_rw [hterm, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one,
      ← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
    exact congrArg Nat.cast (Nat.card_congr
      { toFun := fun B ↦ ⟨B.1.1, B.2⟩
        invFun := fun B ↦ ⟨⟨B.1, h𝒮 B.1 B.2⟩, B.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl })
  have h2nd := PaperLib.Submodule.sum_sq_subspaceDeg_succ_le (k := n) (F := F) (V := V)
    (by omega) (by omega) h𝒜
  rw [hV, show 2 * n + 1 - n = n + 1 by omega, show n + 1 - 1 = n by omega] at h2nd
  have h2nd' : ∑ B : Grassmann.Slice F V (n + 1),
      (Nat.card {A : Submodule F V // A ∈ 𝒜 ∧ A ≤ B.1} : ℝ) ^ 2 ≤
      (qBinom (Nat.card F) (n + 1) 1 : ℝ) ^ 2 * (Nat.card 𝒜 : ℝ) ^ 2 /
        (qBinom (Nat.card F) (2 * n + 1) n : ℝ) +
      (Nat.card F : ℝ) * (qBinom (Nat.card F) n 1 : ℝ) ^ 2 * (Nat.card 𝒜 : ℝ) := by
    calc ∑ B : Grassmann.Slice F V (n + 1),
          (Nat.card {A : Submodule F V // A ∈ 𝒜 ∧ A ≤ B.1} : ℝ) ^ 2
        ≤ (qBinom (Nat.card F) (n + 1) 1 : ℝ) * (qBinom (Nat.card F) (n + 1) 1 : ℝ) *
            (Nat.card 𝒜 : ℝ) ^ 2 / (qBinom (Nat.card F) (2 * n + 1) n : ℝ) +
          (Nat.card F : ℝ) * (qBinom (Nat.card F) n 1 : ℝ) *
            (qBinom (Nat.card F) n 1 : ℝ) * (Nat.card 𝒜 : ℝ) := h2nd
      _ = _ := by ring
  rw [hsum_real]
  rw [hS_sq] at hcs
  exact hcs.trans (mul_le_mul_of_nonneg_left h2nd' (Nat.cast_nonneg _))

end SpectralAndAvoidingBounds

/-! ### 4. Dense Ambient Subspace `S₀` Intersection & Pair-Counting Bounds -/

section DenseAmbientSubspaceBounds

variable {F V : Type*} [DivisionRing F] [Finite F] [AddCommGroup V] [Module F V]
  [FiniteDimensional F V]

private lemma natCard_subspace_inter_le_hyperplane {n : ℕ} (hn : 1 ≤ n)
    (hV : Module.finrank F V = 2 * n + 1) {S₀ H : Submodule F V}
    (hS₀ : Module.finrank F S₀ = n + 2) (hH : Module.finrank F H = 2 * n)
    (𝒯 : Set (Submodule F V)) (h𝒯 : ∀ R ∈ 𝒯, Module.finrank F R = 1 ∧ R ≤ S₀) :
    Nat.card {A : Submodule F V // Module.finrank F A = n ∧ A ⊓ S₀ ∈ 𝒯 ∧ A ≤ H} ≤
      Nat.card 𝒯 * (Nat.card F) ^ (n ^ 2 - n) := by
  have : Finite V := Module.finite_of_finite F
  let Target := {A : Submodule F V // Module.finrank F A = n ∧ A ⊓ S₀ ∈ 𝒯 ∧ A ≤ H}
  let toT : Target → ↥𝒯 := fun A ↦ ⟨A.1 ⊓ S₀, A.2.2.1⟩
  cases nonempty_fintype ↥𝒯
  rw [← Nat.card_congr (Equiv.sigmaFiberEquiv toT), Nat.card_sigma,
    Nat.card_eq_fintype_card (α := ↥𝒯), ← Finset.card_univ, ← smul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_le_sum fun R _ ↦ ?_
  have hR1 : Module.finrank F R.1 = 1 := (h𝒯 R.1 R.2).1
  have hRS₀ : R.1 ≤ S₀ := (h𝒯 R.1 R.2).2
  by_cases hRH : R.1 ≤ H
  · by_cases hS₀H : S₀ ≤ H
    · have hempty : IsEmpty {A : Target // toT A = R} := ⟨fun ⟨A, hAR⟩ ↦ by
        have hReq : A.1 ⊓ S₀ = R.1 := congrArg Subtype.val hAR
        have hsup_le : Module.finrank F ↥(A.1 ⊔ S₀) ≤ Module.finrank F H :=
          Submodule.finrank_mono (sup_le A.2.2.2 hS₀H)
        have hgrass := Submodule.finrank_sup_add_finrank_inf_eq A.1 S₀
        rw [A.2.1, hS₀, hReq, hR1] at hgrass
        omega⟩
      rw [Nat.card_of_isEmpty]
      exact Nat.zero_le _
    · have htop : S₀ ⊔ H = ⊤ := by
        have hlt : H < S₀ ⊔ H := lt_of_le_of_ne le_sup_right fun heq ↦ hS₀H (heq ▸ le_sup_left)
        have hdim_gt : 2 * n < Module.finrank F ↥(S₀ ⊔ H) :=
          hH ▸ Submodule.finrank_lt_finrank_of_lt hlt
        have hdim_le : Module.finrank F ↥(S₀ ⊔ H) ≤ 2 * n + 1 :=
          hV ▸ Submodule.finrank_le (S₀ ⊔ H)
        exact Submodule.eq_top_of_finrank_eq (by rw [hV]; omega)
      have hS₀H_dim : Module.finrank F ↥(S₀ ⊓ H) = n + 1 := by
        have hgrass := Submodule.finrank_sup_add_finrank_inf_eq S₀ H
        rw [htop, finrank_top, hV, hS₀, hH] at hgrass
        omega
      have : FiniteDimensional F H := Module.finite_of_finrank_pos (by omega)
      let S₀' : Submodule F H := (S₀ ⊓ H).comap H.subtype
      let R' : Submodule F H := R.1.comap H.subtype
      have hS₀'_dim : Module.finrank F S₀' = n + 1 :=
        (Submodule.comapSubtypeEquivOfLe (inf_le_right : S₀ ⊓ H ≤ H)).finrank_eq.trans hS₀H_dim
      have hR'_dim : Module.finrank F R' = 1 :=
        (Submodule.comapSubtypeEquivOfLe hRH).finrank_eq.trans hR1
      have hRS₀' : R' ≤ S₀' := Submodule.comap_mono (le_inf hRS₀ hRH)
      have hcnt := Submodule.natCard_finrank_eq_add_and_inf_eq S₀' R' hRS₀' (n - 1)
      have hexp : n * (n - 1) = n ^ 2 - n := by
        have hn2 : n ≤ n ^ 2 := by nlinarith
        zify [hn, hn2]; ring
      rw [hH, hS₀'_dim, hR'_dim, show 2 * n - (n + 1) = n - 1 by omega,
        show n + 1 - 1 = n by omega, qBinom_self, one_mul, hexp] at hcnt
      have hinf_eq : ∀ A' : Submodule F H, A' ⊓ S₀' = R' → A'.map H.subtype ⊓ S₀ = R.1 := by
        intro A' hA'
        ext x
        constructor
        · rintro ⟨⟨y, hyA', rfl⟩, hxS₀⟩
          have hy_inf : y ∈ A' ⊓ S₀' := ⟨hyA', hxS₀, y.2⟩
          rw [hA'] at hy_inf
          exact hy_inf
        · intro hxR
          refine ⟨⟨⟨x, hRH hxR⟩, ?_, rfl⟩, hRS₀ hxR⟩
          have hxR' : (⟨x, hRH hxR⟩ : H) ∈ R' := hxR
          rw [← hA'] at hxR'
          exact hxR'.1
      refine le_of_eq (Eq.trans ?_ hcnt)
      refine Nat.card_congr
        { toFun := fun ⟨A, hAR⟩ ↦
            ⟨A.1.comap H.subtype,
              by rw [(Submodule.comapSubtypeEquivOfLe A.2.2.2).finrank_eq, A.2.1]; omega,
              by ext ⟨x, hxH⟩
                 have hReq : A.1 ⊓ S₀ = R.1 := congrArg Subtype.val hAR
                 simp [S₀', R', ← hReq]⟩
          invFun := fun A' ↦
            ⟨⟨A'.1.map H.subtype,
                (Submodule.equivMapOfInjective H.subtype H.injective_subtype
                  A'.1).symm.finrank_eq.trans (by rw [A'.2.1]; omega),
                (hinf_eq A'.1 A'.2.2).symm ▸ R.2,
                Submodule.map_subtype_le H A'.1⟩,
              Subtype.ext (hinf_eq A'.1 A'.2.2)⟩
          left_inv := fun ⟨A, _⟩ ↦ Subtype.ext (Subtype.ext
            (Submodule.map_comap_eq_of_le (by simpa using A.2.2.2)))
          right_inv := fun A' ↦ Subtype.ext
            (Submodule.comap_map_eq_of_injective H.injective_subtype A'.1) }
  · have hempty : IsEmpty {A : Target // toT A = R} := ⟨fun ⟨A, hAR⟩ ↦
      hRH (congrArg Subtype.val hAR ▸ inf_le_left.trans A.2.2.2)⟩
    rw [Nat.card_of_isEmpty]
    exact Nat.zero_le _

/-- Upper bound $|\mathcal{T}| \binom{n}{1}_q q^{n^2 - n}$ on $(n, n+1)$-flags `(A, B)` in a
$(2n+1)$-dimensional space $V$ satisfying $A \sqcap S_0 \in \mathcal{T}$ and $B \le H$, where
$\dim_F S_0 = n + 2$, $\dim_F H = 2n$, $n \ge 3$, and $\mathcal{T}$ consists of $1$-dimensional
subspaces of $S_0$. -/
theorem natCard_flag_inter_subspace_le_hyperplane {n : ℕ} (hn : 3 ≤ n)
    (hV : Module.finrank F V = 2 * n + 1) {S₀ H : Submodule F V}
    (hS₀ : Module.finrank F S₀ = n + 2) (hH : Module.finrank F H = 2 * n)
    (𝒯 : Set (Submodule F V)) (h𝒯 : ∀ R ∈ 𝒯, Module.finrank F R = 1 ∧ R ≤ S₀) :
    Nat.card {f : Submodule.SubspaceFlag F V n (n + 1) // f.lower ⊓ S₀ ∈ 𝒯 ∧ f.upper ≤ H} ≤
      Nat.card 𝒯 * qBinom (Nat.card F) n 1 * (Nat.card F) ^ (n ^ 2 - n) := by
  have : Finite V := Module.finite_of_finite F
  let Lowers := {A : Submodule F V // Module.finrank F A = n ∧ A ⊓ S₀ ∈ 𝒯 ∧ A ≤ H}
  let Target := {f : Submodule.SubspaceFlag F V n (n + 1) // f.lower ⊓ S₀ ∈ 𝒯 ∧ f.upper ≤ H}
  let toLower : Target → Lowers :=
    fun f ↦ ⟨f.1.lower, f.1.finrank_lower, f.2.1, f.1.lower_le_upper.trans f.2.2⟩
  cases nonempty_fintype Lowers
  have hfib : ∀ A : Lowers, Nat.card {f : Target // toLower f = A} = qBinom (Nat.card F) n 1 := by
    intro A
    have hc := Submodule.natCard_le_and_le_and_finrank_eq A.2.2.2 1
    rw [hH, A.2.1, show 2 * n - n = n by omega] at hc
    rw [← hc]
    exact Nat.card_congr
      { toFun := fun ⟨f, hfA⟩ ↦
          ⟨f.1.upper, congrArg Subtype.val hfA ▸ f.1.lower_le_upper, f.2.2, f.1.finrank_upper⟩
        invFun := fun B ↦
          ⟨⟨⟨A.1, B.1, A.2.1, B.2.2.2, B.2.1⟩, A.2.2.1, B.2.2.1⟩, rfl⟩
        left_inv := fun ⟨⟨f, _, _⟩, hfA⟩ ↦ Subtype.ext (Subtype.ext
          (Submodule.SubspaceFlag.ext (congrArg Subtype.val hfA).symm rfl))
        right_inv := fun _ ↦ rfl }
  rw [← Nat.card_congr (Equiv.sigmaFiberEquiv toLower), Nat.card_sigma]
  simp_rw [hfib, Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, smul_eq_mul]
  have hLowers := natCard_subspace_inter_le_hyperplane (by omega) hV hS₀ hH 𝒯 h𝒯
  calc Nat.card Lowers * qBinom (Nat.card F) n 1
      ≤ (Nat.card 𝒯 * (Nat.card F) ^ (n ^ 2 - n)) * qBinom (Nat.card F) n 1 :=
        Nat.mul_le_mul_right _ hLowers
    _ = Nat.card 𝒯 * qBinom (Nat.card F) n 1 * (Nat.card F) ^ (n ^ 2 - n) := by ring

/-- Upper bound $|\mathcal{T}| q^{n^2 - n}$ on $(n, n+1)$-flags `(A, B)` in a
$(2n+1)$-dimensional space $V$ satisfying $A \sqcap S_0 \in \mathcal{T}$ and $P \le B \le H$,
where $\dim_F S_0 = n + 2$, $\dim_F P = 1$, $P \le S_0$, $\dim_F H = 2n$, and $\mathcal{T}$
consists of $1$-dimensional subspaces of $S_0$ other than $P$. -/
theorem natCard_flag_inter_subspace_case3_le {n : ℕ} (hn : 3 ≤ n)
    (hV : Module.finrank F V = 2 * n + 1) {S₀ P H : Submodule F V}
    (hS₀ : Module.finrank F S₀ = n + 2) (hP : Module.finrank F P = 1) (hPS₀ : P ≤ S₀)
    (hH : Module.finrank F H = 2 * n) (𝒯 : Set (Submodule F V))
    (h𝒯 : ∀ R ∈ 𝒯, Module.finrank F R = 1 ∧ R ≤ S₀ ∧ R ∉ ({P} : Set _)) :
    Nat.card {f : Submodule.SubspaceFlag F V n (n + 1) //
        f.lower ⊓ S₀ ∈ 𝒯 ∧ P ≤ f.upper ∧ f.upper ≤ H} ≤
      Nat.card 𝒯 * (Nat.card F) ^ (n ^ 2 - n) := by
  have : Finite V := Module.finite_of_finite F
  have hLowers := natCard_subspace_inter_le_hyperplane (by omega) hV hS₀ hH 𝒯
    (fun R hR ↦ ⟨(h𝒯 R hR).1, (h𝒯 R hR).2.1⟩)
  refine le_trans (Nat.card_le_card_of_injective
    (fun f ↦ ⟨f.1.lower, f.1.finrank_lower, f.2.1, f.1.lower_le_upper.trans f.2.2.2⟩) ?_)
    hLowers
  intro f₁ f₂ h
  have hlow : f₁.1.lower = f₂.1.lower := congrArg Subtype.val h
  have hnotP : ∀ f : {f : Submodule.SubspaceFlag F V n (n + 1) //
      f.lower ⊓ S₀ ∈ 𝒯 ∧ P ≤ f.upper ∧ f.upper ≤ H}, ¬ P ≤ f.1.lower := by
    intro f hPf
    have hR := h𝒯 (f.1.lower ⊓ S₀) f.2.1
    have hPR : P ≤ f.1.lower ⊓ S₀ := le_inf hPf hPS₀
    exact hR.2.2 (Set.mem_singleton_iff.mpr
      (Submodule.eq_of_le_of_finrank_eq hPR (hP.trans hR.1.symm)).symm)
  have hup₁ := flag_upper_eq_sup_of_not_le hP (hnotP f₁) f₁.2.2.1
  have hup₂ := flag_upper_eq_sup_of_not_le hP (hnotP f₂) f₂.2.2.1
  exact Subtype.ext (Submodule.SubspaceFlag.ext hlow (by rw [hup₁, hup₂, hlow]))

/-- Upper bound $|\mathcal{T}| \binom{2n - 2}{n - 2}_q \binom{n + 1}{1}_q$ on $(n, n+1)$-flags
`(A, B)` in a $(2n + 1)$-dimensional space $V$ satisfying $A \sqcap S_0 \in \mathcal{T}$,
$\dim_F(B \sqcap S_0) = 2$, and $L \le B$, where $\dim_F S_0 = n + 2$, $\dim_F P = 1$,
$P \le S_0$, $\dim_F L = 2$, $P \le L$, $L \not\le S_0$, and $\mathcal{T}$ consists of
$1$-dimensional subspaces of $S_0$ other than $P$. -/
theorem natCard_flag_inter_subspace_case4_out_le {n : ℕ} (hn : 3 ≤ n)
    (hV : Module.finrank F V = 2 * n + 1) {S₀ P L : Submodule F V}
    (hS₀ : Module.finrank F S₀ = n + 2) (hP : Module.finrank F P = 1) (hPS₀ : P ≤ S₀)
    (hL : Module.finrank F L = 2) (hPL : P ≤ L) (hLS₀ : ¬ L ≤ S₀)
    (𝒯 : Set (Submodule F V)) (h𝒯 : ∀ R ∈ 𝒯, Module.finrank F R = 1 ∧ R ≤ S₀ ∧ R ≠ P) :
    Nat.card {f : Submodule.SubspaceFlag F V n (n + 1) //
        f.lower ⊓ S₀ ∈ 𝒯 ∧ Module.finrank F ↥(f.upper ⊓ S₀) = 2 ∧ L ≤ f.upper} ≤
      Nat.card 𝒯 * qBinom (Nat.card F) (2 * n - 2) (n - 2) * qBinom (Nat.card F) (n + 1) 1 := by
  have : Finite V := Module.finite_of_finite F
  have hLS₀_eq : L ⊓ S₀ = P := by
    have hlt : L ⊓ S₀ < L := lt_of_le_of_ne inf_le_left fun heq ↦ hLS₀ (heq ▸ inf_le_right)
    have hdim_lt : Module.finrank F ↥(L ⊓ S₀) < 2 := hL ▸ Submodule.finrank_lt_finrank_of_lt hlt
    have hPle : P ≤ L ⊓ S₀ := le_inf hPL hPS₀
    have hdim_ge : 1 ≤ Module.finrank F ↥(L ⊓ S₀) := hP ▸ Submodule.finrank_mono hPle
    exact (Submodule.eq_of_le_of_finrank_eq hPle (by omega)).symm
  let Target := {f : Submodule.SubspaceFlag F V n (n + 1) //
    f.lower ⊓ S₀ ∈ 𝒯 ∧ Module.finrank F ↥(f.upper ⊓ S₀) = 2 ∧ L ≤ f.upper}
  let Bound := Σ R : ↥𝒯, {f : Submodule.SubspaceFlag F V n (n + 1) // (R.1 ⊔ P) ⊔ L ≤ f.upper}
  have hinj : Nat.card Target ≤ Nat.card Bound := by
    refine Nat.card_le_card_of_injective (fun f ↦
      ⟨⟨f.1.lower ⊓ S₀, f.2.1⟩,
        ⟨f.1, sup_le (sup_le (inf_le_left.trans f.1.lower_le_upper) (hPL.trans f.2.2.2))
          f.2.2.2⟩⟩) ?_
    intro f₁ f₂ h
    exact Subtype.ext (congrArg (fun x : Bound ↦ x.2.1) h)
  cases nonempty_fintype ↥𝒯
  have hBound : Nat.card Bound =
      Nat.card 𝒯 * qBinom (Nat.card F) (2 * n - 2) (n - 2) * qBinom (Nat.card F) (n + 1) 1 := by
    rw [Nat.card_sigma]
    have hfib : ∀ R : ↥𝒯,
        Nat.card {f : Submodule.SubspaceFlag F V n (n + 1) // (R.1 ⊔ P) ⊔ L ≤ f.upper} =
          qBinom (Nat.card F) (2 * n - 2) (n - 2) * qBinom (Nat.card F) (n + 1) 1 := by
      intro R
      have hR := h𝒯 R.1 R.2
      have hnotPR : ¬ P ≤ R.1 := fun hle ↦
        hR.2.2 (Submodule.eq_of_le_of_finrank_eq hle (hP.trans hR.1.symm)).symm
      have hRP_dim : Module.finrank F ↥(R.1 ⊔ P) = 2 := by
        rw [Submodule.finrank_sup_of_finrank_eq_one hP hnotPR, hR.1]
      have hRPL_inf : (R.1 ⊔ P) ⊓ L = P := by
        refine le_antisymm ?_ (le_inf le_sup_right hPL)
        have h1 : (R.1 ⊔ P) ⊓ L ≤ S₀ ⊓ L := inf_le_inf_right L (sup_le hR.2.1 hPS₀)
        rwa [inf_comm S₀ L, hLS₀_eq] at h1
      have hRPL_dim : Module.finrank F ↥((R.1 ⊔ P) ⊔ L) = 3 := by
        have hgrass := Submodule.finrank_sup_add_finrank_inf_eq (R.1 ⊔ P) L
        rw [hRP_dim, hL, hRPL_inf, hP] at hgrass
        omega
      let Uppers := {B : Submodule F V // (R.1 ⊔ P) ⊔ L ≤ B ∧ B ≤ ⊤ ∧ Module.finrank F B = n + 1}
      cases nonempty_fintype Uppers
      have hUppers : Nat.card Uppers = qBinom (Nat.card F) (2 * n - 2) (n - 2) := by
        have h1 : Nat.card Uppers =
            Nat.card {B : Submodule F V // (R.1 ⊔ P) ⊔ L ≤ B ∧ B ≤ ⊤ ∧
              Module.finrank F B = Module.finrank F ↥((R.1 ⊔ P) ⊔ L) + (n - 2)} :=
          Nat.card_congr (Equiv.subtypeEquivRight fun B ↦ by
            rw [hRPL_dim, show 3 + (n - 2) = n + 1 by omega])
        rw [h1, Submodule.natCard_le_and_le_and_finrank_eq (le_top : (R.1 ⊔ P) ⊔ L ≤ ⊤) (n - 2),
          finrank_top, hV, hRPL_dim, show 2 * n + 1 - 3 = 2 * n - 2 by omega]
      let toU : {f : Submodule.SubspaceFlag F V n (n + 1) // (R.1 ⊔ P) ⊔ L ≤ f.upper} → Uppers :=
        fun f ↦ ⟨f.1.upper, f.2, le_top, f.1.finrank_upper⟩
      rw [← Nat.card_congr (Equiv.sigmaFiberEquiv toU), Nat.card_sigma]
      have hfibB : ∀ B : Uppers,
          Nat.card {f : {f : Submodule.SubspaceFlag F V n (n + 1) // (R.1 ⊔ P) ⊔ L ≤ f.upper} //
            toU f = B} = qBinom (Nat.card F) (n + 1) 1 := fun B ↦ by
        have hup := Submodule.SubspaceFlag.natCard_upper_eq (F := F) (V := V) (r := n) (s := n + 1)
          B.2.2.2
        rw [← qBinom_symm (Nat.card F) (by omega : n ≤ n + 1), show n + 1 - n = 1 by omega] at hup
        rw [← hup]
        exact Nat.card_congr
          { toFun := fun ⟨f, hfB⟩ ↦ ⟨f.1, congrArg Subtype.val hfB⟩
            invFun := fun f ↦ ⟨⟨f.1, Eq.mpr (congrArg ((R.1 ⊔ P) ⊔ L ≤ ·) f.2) B.2.1⟩,
              Subtype.ext f.2⟩
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl }
      simp_rw [hfibB, Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card,
        smul_eq_mul, hUppers]
    simp_rw [hfib, Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, smul_eq_mul]
    ring
  exact hinj.trans_eq hBound

/-- Point–line incidence lower bound inside an $(n + 2)$-dimensional subspace $S_0 \le V$:
for any set $\mathcal{T}$ of $1$-dimensional subspaces of $S_0$ and any set $\mathcal{L}$ of
$2$-dimensional subspaces of $S_0$, at least
$|\mathcal{T}| \binom{n + 1}{1}_q - |\mathcal{L}| - |\mathcal{T}|^2$ incident pairs $(R, M)$
with $R \in \mathcal{T}$ and $M \le S_0$ of dimension $2$ satisfy $M \notin \mathcal{L}$. -/
theorem natCard_goodPointLinePairs_ge {n : ℕ} {S₀ : Submodule F V}
    (hS₀ : Module.finrank F S₀ = n + 2)
    (𝒯 : Set (Submodule F V)) (h𝒯 : ∀ R ∈ 𝒯, Module.finrank F R = 1 ∧ R ≤ S₀)
    (ℒ : Set (Submodule F V)) (hℒ : ∀ L ∈ ℒ, Module.finrank F L = 2 ∧ L ≤ S₀) :
    Nat.card 𝒯 * qBinom (Nat.card F) (n + 1) 1 ≤
      Nat.card {p : 𝒯 × {M : Submodule F V // Module.finrank F M = 2 ∧ M ≤ S₀} //
          p.1.1 ≤ p.2.1 ∧ p.2.1 ∉ ℒ} +
        Nat.card ℒ + Nat.card 𝒯 * Nat.card 𝒯 := by
  have : Finite V := Module.finite_of_finite F
  let LinesS₀ := {M : Submodule F V // Module.finrank F M = 2 ∧ M ≤ S₀}
  let AllPairs := {p : ↥𝒯 × LinesS₀ // p.1.1 ≤ p.2.1}
  cases nonempty_fintype ↥𝒯
  cases nonempty_fintype ↥ℒ
  have hAll_eq : Nat.card AllPairs = Nat.card 𝒯 * qBinom (Nat.card F) (n + 1) 1 := by
    let toT : AllPairs → ↥𝒯 := fun p ↦ p.1.1
    rw [← Nat.card_congr (Equiv.sigmaFiberEquiv toT), Nat.card_sigma]
    have hfib : ∀ R : ↥𝒯, Nat.card {p : AllPairs // toT p = R} =
        qBinom (Nat.card F) (n + 1) 1 := fun R ↦ by
      have hc := Submodule.natCard_le_and_le_and_finrank_eq (h𝒯 R.1 R.2).2 1
      rw [hS₀, (h𝒯 R.1 R.2).1, show n + 2 - 1 = n + 1 by omega] at hc
      rw [← hc]
      exact Nat.card_congr
        { toFun := fun ⟨p, hpR⟩ ↦
            ⟨p.1.2.1, congrArg Subtype.val hpR ▸ p.2, p.1.2.2.2, p.1.2.2.1⟩
          invFun := fun M ↦
            ⟨⟨(R, ⟨M.1, M.2.2.2, M.2.2.1⟩), M.2.1⟩, rfl⟩
          left_inv := fun ⟨⟨(R', M), hpM⟩, hpR⟩ ↦ by
            have hReq : R' = R := hpR
            subst hReq; rfl
          right_inv := fun _ ↦ rfl }
    simp_rw [hfib, Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, smul_eq_mul]
  have hsplit := natCard_split (fun p : AllPairs ↦ p.1.2.1 ∉ ℒ)
  have hgood_eq : Nat.card {p : AllPairs // p.1.2.1 ∉ ℒ} =
      Nat.card {p : 𝒯 × {M : Submodule F V // Module.finrank F M = 2 ∧ M ≤ S₀} //
        p.1.1 ≤ p.2.1 ∧ p.2.1 ∉ ℒ} :=
    Nat.card_congr
      { toFun := fun p ↦ ⟨p.1.1, p.1.2, p.2⟩
        invFun := fun p ↦ ⟨⟨p.1, p.2.1⟩, p.2.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  have hbad_eq : Nat.card {p : AllPairs // ¬ p.1.2.1 ∉ ℒ} =
      ∑ L : ↥ℒ, Nat.card {R : ↥𝒯 // R.1 ≤ L.1} := by
    let toL : {p : AllPairs // ¬ p.1.2.1 ∉ ℒ} → ↥ℒ := fun p ↦ ⟨p.1.1.2.1, not_not.mp p.2⟩
    rw [← Nat.card_congr (Equiv.sigmaFiberEquiv toL), Nat.card_sigma]
    refine Finset.sum_congr rfl fun L _ ↦ Nat.card_congr
      { toFun := fun ⟨p, hpL⟩ ↦ ⟨p.1.1.1, p.1.2.trans_eq (congrArg Subtype.val hpL)⟩
        invFun := fun R ↦
          ⟨⟨⟨(R.1, ⟨L.1, hℒ L.1 L.2⟩), R.2⟩, not_not.mpr L.2⟩, rfl⟩
        left_inv := fun ⟨⟨⟨⟨_, _⟩, _⟩, _⟩, hpL⟩ ↦
          Subtype.ext (Subtype.ext (Subtype.ext (Prod.ext rfl (Subtype.ext
            (congrArg Subtype.val hpL).symm))))
        right_inv := fun _ ↦ rfl }
  have hL_bound : ∑ L : ↥ℒ, Nat.card {R : ↥𝒯 // R.1 ≤ L.1} ≤
      Nat.card ℒ + ∑ L : ↥ℒ, Nat.card {R : ↥𝒯 // R.1 ≤ L.1} *
        (Nat.card {R : ↥𝒯 // R.1 ≤ L.1} - 1) := by
    calc ∑ L : ↥ℒ, Nat.card {R : ↥𝒯 // R.1 ≤ L.1}
        ≤ ∑ L : ↥ℒ, (1 + Nat.card {R : ↥𝒯 // R.1 ≤ L.1} *
            (Nat.card {R : ↥𝒯 // R.1 ≤ L.1} - 1)) := by
          refine Finset.sum_le_sum fun L _ ↦ ?_
          rcases Nat.card {R : ↥𝒯 // R.1 ≤ L.1} with _ | _ | c
          · omega
          · omega
          · have hle : c + 2 ≤ 1 + (c + 2) * (c + 1) := by nlinarith
            exact hle
      _ = Nat.card ℒ + ∑ L : ↥ℒ, Nat.card {R : ↥𝒯 // R.1 ≤ L.1} *
            (Nat.card {R : ↥𝒯 // R.1 ≤ L.1} - 1) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
            ← Nat.card_eq_fintype_card, smul_eq_mul, mul_one]
  have hpairs_le : ∑ L : ↥ℒ, Nat.card {R : ↥𝒯 // R.1 ≤ L.1} *
      (Nat.card {R : ↥𝒯 // R.1 ≤ L.1} - 1) ≤ Nat.card 𝒯 * Nat.card 𝒯 := by
    classical
    have hfib_eq : ∀ L : ↥ℒ,
        Nat.card {R : ↥𝒯 // R.1 ≤ L.1} * (Nat.card {R : ↥𝒯 // R.1 ≤ L.1} - 1) =
          Nat.card {q : ↥𝒯 × ↥𝒯 // q.1 ≠ q.2 ∧ q.1.1 ≤ L.1 ∧ q.2.1 ≤ L.1} := fun L ↦ by
      let TL := {R : ↥𝒯 // R.1 ≤ L.1}
      have hcard : Nat.card {q : TL × TL // q.1 ≠ q.2} = Nat.card TL * (Nat.card TL - 1) := by
        rw [Nat.card_eq_fintype_card, Fintype.card_subtype,
          show (Finset.univ.filter (fun q : TL × TL ↦ q.1 ≠ q.2)) =
            (Finset.univ (α := TL)).offDiag by ext q; simp [Finset.mem_offDiag],
          Finset.offDiag_card, Finset.card_univ, ← Nat.card_eq_fintype_card, Nat.mul_sub_one]
      rw [← hcard]
      exact Nat.card_congr
        { toFun := fun q ↦ ⟨(q.1.1.1, q.1.2.1), fun h ↦ q.2 (Subtype.ext h), q.1.1.2, q.1.2.2⟩
          invFun := fun q ↦ ⟨(⟨q.1.1, q.2.2.1⟩, ⟨q.1.2, q.2.2.2⟩), fun h ↦
            q.2.1 (congrArg (fun x : TL ↦ x.1) h)⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
    simp_rw [hfib_eq]
    rw [← Nat.card_sigma, ← Nat.card_prod]
    refine Nat.card_le_card_of_injective (fun p ↦ p.2.1) ?_
    rintro ⟨L₁, ⟨⟨R₁, R₂⟩, hne, h1L₁, h2L₁⟩⟩ ⟨L₂, ⟨⟨R₁', R₂'⟩, _, h1L₂, h2L₂⟩⟩ h
    obtain rfl : R₁ = R₁' := congrArg Prod.fst h
    obtain rfl : R₂ = R₂' := congrArg Prod.snd h
    have hRne : R₁.1 ≠ R₂.1 := fun heq ↦ hne (Subtype.ext heq)
    have hR₁dim := (h𝒯 R₁.1 R₁.2).1
    have hR₂dim := (h𝒯 R₂.1 R₂.2).1
    have hnot : ¬ R₂.1 ≤ R₁.1 := fun hle ↦
      hRne (Submodule.eq_of_le_of_finrank_eq hle (hR₂dim.trans hR₁dim.symm)).symm
    have hsup_dim : Module.finrank F ↥(R₁.1 ⊔ R₂.1) = 2 := by
      rw [Submodule.finrank_sup_of_finrank_eq_one hR₂dim hnot, hR₁dim]
    have hL₁_eq : R₁.1 ⊔ R₂.1 = L₁.1 :=
      Submodule.eq_of_le_of_finrank_eq (sup_le h1L₁ h2L₁) (hsup_dim.trans (hℒ L₁.1 L₁.2).1.symm)
    have hL₂_eq : R₁.1 ⊔ R₂.1 = L₂.1 :=
      Submodule.eq_of_le_of_finrank_eq (sup_le h1L₂ h2L₂) (hsup_dim.trans (hℒ L₂.1 L₂.2).1.symm)
    obtain rfl : L₁ = L₂ := Subtype.ext (hL₁_eq.symm.trans hL₂_eq)
    rfl
  rw [hAll_eq, hgood_eq, hbad_eq] at hsplit
  omega

end DenseAmbientSubspaceBounds

end PaperLib.ProjectiveFlag

end
