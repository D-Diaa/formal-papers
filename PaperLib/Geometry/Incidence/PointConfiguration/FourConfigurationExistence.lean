module

public import PaperLib.Geometry.Incidence.PointConfiguration.Basic

import PaperLib.Geometry.HyperplaneArrangement.Melchior
import PaperLib.Geometry.Incidence.PointConfiguration.AlgebraicFourConfigs
import PaperLib.Geometry.Incidence.PointConfiguration.BokowskiSchewe16
import PaperLib.Geometry.Incidence.PointConfiguration.BokowskiSchewe17
import PaperLib.Geometry.Incidence.PointConfiguration.Gluing
import PaperLib.Geometry.Incidence.PointConfiguration.QuadraticFourConfigs
import PaperLib.Geometry.Incidence.PointConfiguration.RegularPolygonFamily

/-!
# Existence and Nonexistence Thresholds for Geometric `(n_4)` Configurations

Reusable classification theorems, unconditional Melchior nonexistence (`13 ≤ n ≤ 15`),
sharpness witnesses over `ZMod 3` and `∅`, constructive `(n_4)` existence for all
`n ≥ 18` (`n ≠ 19, 23`), and unconditional Bokowski–Schewe nonexistence (`n = 16, 17`)
for geometric `(n_4)` configurations in `ℙ ℝ (Fin 3 → ℝ)`, all proved under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Base cases, sharpness witnesses, and constructive existence**:
   * `isGeomConfig_zero_four_empty`: `(∅, ∅)` is a vacuous `(0_4)` configuration over any field,
     marking the `1 ≤ n` boundary of nonexistence.
   * `isGeomConfig_pg2_finiteField`, `isGeomConfig_pg2_zmodPrime`,
     `isSelfPolarConfig_pg2_finiteField`, `exists_isGeomConfig_thirteen_four_zmodThree`: the finite
     projective plane `PG(2, q)` is a self-polar `((q² + q + 1)_{q+1})` configuration over any
     finite field `K` of cardinality `q`, yielding a concrete `(13_4)` configuration over `ZMod 3`
     (showing why real coefficients are essential for nonexistence at `n = 13`).
   * `not_exists_isGeomConfig_four_real_of_thirteen_le_le_fifteen`: unconditional proof over `ℝ`
     that no geometric `(n_4)` configuration exists for `13 ≤ n ≤ 15`, via Melchior's inequality
     (`melchior_inequality_projPoints`) and pair counting.
   * `grunbaum_bokowski_cuntz_exists_isGeomConfig_four_real`: constructive proof under standard
     Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) that a geometric `(n_4)`
     configuration exists in `ℙ ℝ (Fin 3 → ℝ)` for every `n ≥ 18` with `n ≠ 19` and `n ≠ 23`,
     combining the regular-polygon families (`RegularPolygonFamily`), quadratic-field
     realizations (`QuadraticFourConfigs`), cubic/quintic realizations (`AlgebraicFourConfigs`),
     self-dual `(2n - 1)_4` doubling (`35`), golden cross-ratio gluing (`37`), and additive
     gluing (`Gluing`).
   * `exists_isGeomConfig_four_real_of_exists_twentyThree`: given a `(23_4)` configuration over
     `ℝ`, a real geometric `(n_4)` configuration exists for every `n` with `n = 18 ∨ 20 ≤ n`.
2. **Bokowski–Schewe `(16_4)` and `(17_4)` nonexistence and spectrum reduction**:
   * `bokowski_schewe_not_exists_isGeomConfig_four_real`: unconditional nonexistence for
     `n = 16, 17` over `ℝ` (Bokowski–Schewe 2005, 2013), proved via `BokowskiSchewe16` and
     `BokowskiSchewe17`.
   * `not_exists_isGeomConfig_four_real_of_le_seventeen`,
     `exists_isGeomConfig_four_real_iff_of_exists_twentyThree` (for `1 ≤ n` with `n ≠ 19`; the
     existence of a real geometric `(19_4)` configuration remains open).

## Main results

* `Projectivization.isGeomConfig_zero_four_empty`
* `Projectivization.isGeomConfig_pg2_finiteField`,
  `Projectivization.isSelfPolarConfig_pg2_finiteField`,
  `Projectivization.isGeomConfig_pg2_zmodPrime`,
  `Projectivization.exists_isGeomConfig_thirteen_four_zmodThree`
* `Projectivization.not_exists_isGeomConfig_four_real_of_thirteen_le_le_fifteen`
* `Projectivization.grunbaum_bokowski_cuntz_exists_isGeomConfig_four_real`,
  `Projectivization.exists_isGeomConfig_four_real_of_exists_twentyThree`
* `Projectivization.bokowski_schewe_not_exists_isGeomConfig_four_real`
* `Projectivization.not_exists_isGeomConfig_four_real_of_le_seventeen`,
  `Projectivization.exists_isGeomConfig_four_real_iff_of_exists_twentyThree`

## References

* B. Grünbaum and J. F. Rigby, *The real configuration (21_4)* (1990), J. London Math. Soc. (2) 41,
  336-346.
* J. Bokowski and L. Schewe, *There are no realizable 15_4- and 16_4-configurations* (2005),
  Rev. Roumaine Math. Pures Appl. 50, 483-493.
* B. Grünbaum, *Configurations of Points and Lines* (2009), Graduate Studies in Mathematics 103.
* J. Bokowski and L. Schewe, *On the finite set of missing geometric configurations (n_4)* (2013),
  Comput. Geom. 46, 532-540.
* J. Bokowski and V. Pilaud, *Quasi-configurations: building blocks for point-line configurations*
  (2016), Ars Math. Contemp. 10, 99-112.
* M. Cuntz, *(22_4) and (26_4) configurations of lines* (2018), Ars Math. Contemp. 14, 157-163.
-/

public section

open Finset PaperLib.PointConfiguration
open scoped LinearAlgebra.Projectivization Projectivization

namespace Projectivization

/-! ### 1. Base Cases (under standard Lean axioms), Finite-Field Sharpness, and Melchior Bound (`13
  ≤ n ≤ 15`) -/

section BaseAndMelchior

/-- **Empty base case**: `(∅, ∅)` satisfies `IsGeomConfig 0 4` over every field `K`, showing
why `1 ≤ n` is needed in `(n_4)` nonexistence theorems. -/
theorem isGeomConfig_zero_four_empty (K : Type*) [Field K] :
    IsGeomConfig 0 4 (∅ : Finset (ℙ K (Fin 3 → K))) ∅ := by
  classical
  exact isGeomConfig_iff.mpr ⟨Finset.card_empty, Finset.card_empty,
    fun _ hp ↦ False.elim (Finset.notMem_empty _ hp),
    fun _ hl ↦ False.elim (Finset.notMem_empty _ hl)⟩

/-- **Finite projective plane `PG(2, K)`**: over any finite field `K` of cardinality `q`,
`(univ, univ)` in `ℙ K (Fin 3 → K)` is a geometric `((q² + q + 1)_{q + 1})` configuration. -/
theorem isGeomConfig_pg2_finiteField {K : Type*} [Field K] [Fintype K] [DecidableEq K] :
    IsGeomConfig (Fintype.card K ^ 2 + Fintype.card K + 1) (Fintype.card K + 1)
      (Finset.univ : Finset (ℙ K (Fin 3 → K))) Finset.univ := by
  let q := Fintype.card K
  have hq_nat : Nat.card K = q := Nat.card_eq_fintype_card
  have hq2 : 2 ≤ q := Fintype.one_lt_card
  have hq1_pos : 0 < q - 1 := Nat.sub_pos_of_lt hq2
  have hcard : (Finset.univ : Finset (ℙ K (Fin 3 → K))).card = q ^ 2 + q + 1 := by
    have hmul := sub_one_mul_card_eq_pow_finrank_sub_one (F := K) (V := Fin 3 → K)
    rw [hq_nat, Module.finrank_fin_fun] at hmul
    have hpow : q ^ 3 - 1 = (q - 1) * (q ^ 2 + q + 1) := by
      zify [Nat.one_le_pow 3 q (by omega : 0 < q), Nat.le_of_lt hq2]
      ring
    rw [hpow] at hmul
    have hcard_nat : Nat.card (ℙ K (Fin 3 → K)) = q ^ 2 + q + 1 :=
      Nat.eq_of_mul_eq_mul_left hq1_pos hmul
    rw [Finset.card_univ, Fintype.card_eq_nat_card, hcard_nat]
  have hdeg : ∀ a : ℙ K (Fin 3 → K),
      #{p ∈ (Finset.univ : Finset (ℙ K (Fin 3 → K))) | p.orthogonal a} = q + 1 := fun a ↦ by
    have hmul := Subspace.sub_one_mul_card_eq_pow_finrank_sub_one
      (F := K) (V := Fin 3 → K) (dualLine a)
    rw [hq_nat, finrank_submodule_dualLine] at hmul
    have hpow : q ^ 2 - 1 = (q - 1) * (q + 1) := by
      zify [Nat.one_le_pow 2 q (by omega : 0 < q), Nat.le_of_lt hq2]
      ring
    rw [hpow] at hmul
    have hcardL : Nat.card (dualLine a : Set (ℙ K (Fin 3 → K))) = q + 1 :=
      Nat.eq_of_mul_eq_mul_left hq1_pos hmul
    exact (Fintype.card_subtype _).symm.trans (Fintype.card_eq_nat_card.trans ((Nat.card_congr
      ⟨fun p ↦ ⟨p.1, mem_dualLine_iff.mpr p.2⟩, fun p ↦ ⟨p.1, mem_dualLine_iff.mp p.2⟩,
       fun _ ↦ Subtype.ext rfl, fun _ ↦ Subtype.ext rfl⟩).trans hcardL))
  exact isGeomConfig_iff.mpr ⟨hcard, hcard,
    fun p _ ↦ by simpa only [orthogonal_comm] using hdeg p, fun l _ ↦ hdeg l⟩

/-- Over any finite field `K`, `PG(2, K)` is self-polar via `1 : GL (Fin 3) K`. -/
theorem isSelfPolarConfig_pg2_finiteField {K : Type*} [Field K] [Fintype K] [DecidableEq K] :
    IsSelfPolarConfig (Finset.univ : Finset (ℙ K (Fin 3 → K))) Finset.univ :=
  ⟨1, isPolarMatrixFor_iff.mpr ⟨by simp, by ext p; simp⟩⟩

/-- Prime-field specialization: `PG(2, ZMod p)` is a `((p² + p + 1)_{p + 1})` configuration. -/
theorem isGeomConfig_pg2_zmodPrime {p : ℕ} [Fact p.Prime] :
    IsGeomConfig (p ^ 2 + p + 1) (p + 1)
      (Finset.univ : Finset (ℙ (ZMod p) (Fin 3 → ZMod p))) Finset.univ := by
  simpa [ZMod.card p] using isGeomConfig_pg2_finiteField (K := ZMod p)

/-- **Characteristic-zero sharpness at `n = 13`**: over `ZMod 3`, `PG(2, 3)` is a self-polar
geometric `(13_4)` configuration, showing that `ℝ` cannot be relaxed to arbitrary fields in
nonexistence for `13 ≤ n ≤ 15`. -/
theorem exists_isGeomConfig_thirteen_four_zmodThree :
    ∃ (_ : Fact (Nat.Prime 3)),
      IsGeomConfig 13 4 (Finset.univ : Finset (ℙ (ZMod 3) (Fin 3 → ZMod 3))) Finset.univ ∧
      IsSelfPolarConfig (Finset.univ : Finset (ℙ (ZMod 3) (Fin 3 → ZMod 3))) Finset.univ := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  exact ⟨⟨Nat.prime_three⟩,
    by simpa using isGeomConfig_pg2_zmodPrime (p := 3),
    isSelfPolarConfig_pg2_finiteField (K := ZMod 3)⟩

private lemma determinedProjLines_mem_of_two_le {P : Finset (ℙ ℝ (Fin 3 → ℝ))}
    {H : Projectivization.Subspace ℝ (Fin 3 → ℝ)} (hH : Module.finrank ℝ H.submodule = 2)
    (h2 : 2 ≤ projPointCount P H) : H ∈ determinedProjLines P := by
  classical
  rw [projPointCount_def] at h2
  obtain ⟨p, q, hp, hq, hpq⟩ := Finset.one_lt_card_iff.mp (by omega : 1 < (P.filter (· ∈ H)).card)
  simp only [Finset.mem_filter] at hp hq
  rw [determinedProjLines_def, Finset.mem_image]
  exact ⟨(p, q), Finset.mem_offDiag.mpr ⟨hp.1, hq.1, hpq⟩,
    (existsUnique_line_of_ne hpq).unique ⟨finrank_submodule_joinLine_eq_two_iff.mpr hpq,
      mem_joinLine_left p q, mem_joinLine_right p q⟩ ⟨hH, hp.2, hq.2⟩⟩

private lemma card_offDiag_filter_line (P : Finset (ℙ ℝ (Fin 3 → ℝ)))
    (H : Projectivization.Subspace ℝ (Fin 3 → ℝ))
    [DecidablePred fun p : ℙ ℝ (Fin 3 → ℝ) ↦ p ∈ H] :
    (P.offDiag.filter fun pq : ℙ ℝ (Fin 3 → ℝ) × ℙ ℝ (Fin 3 → ℝ) ↦
        pq.1 ∈ H ∧ pq.2 ∈ H).card =
      projPointCount P H * (projPointCount P H - 1) := by
  have hEq : (P.offDiag.filter fun pq : ℙ ℝ (Fin 3 → ℝ) × ℙ ℝ (Fin 3 → ℝ) ↦
      pq.1 ∈ H ∧ pq.2 ∈ H) = (P.filter fun p ↦ p ∈ H).offDiag := by
    ext ⟨p, q⟩
    simp only [Finset.mem_filter, Finset.mem_offDiag]
    tauto
  rw [hEq, Finset.offDiag_card, projPointCount_def]
  cases m : (P.filter fun p ↦ p ∈ H).card with
  | zero => simp
  | succ k => rw [Nat.mul_succ]; simp

private lemma finrank_two_of_mem_determinedProjLines {P : Finset (ℙ ℝ (Fin 3 → ℝ))}
    {H : Projectivization.Subspace ℝ (Fin 3 → ℝ)} (hH : H ∈ determinedProjLines P) :
    Module.finrank ℝ H.submodule = 2 := by
  classical
  rw [determinedProjLines_def, Finset.mem_image] at hH
  rcases hH with ⟨⟨p, q⟩, hpq, rfl⟩
  exact finrank_submodule_joinLine_eq_two_iff.mpr (Finset.mem_offDiag.mp hpq).2.2

private lemma melchior_three_add_t4_le_t2 {S : Finset (ℙ ℝ (Fin 3 → ℝ))}
    (h4 : 4 ≤ S.card) (hnc : ¬ IsCollinear (S : Set (ℙ ℝ (Fin 3 → ℝ)))) :
    3 + projLineMultiplicityCount S 4 ≤ projLineMultiplicityCount S 2 := by
  let f : ℕ → ℤ := fun k ↦ (3 - (k : ℤ)) * (projLineMultiplicityCount S k : ℤ)
  have hmel : (3 : ℤ) ≤ ∑ k ∈ Finset.Icc 2 S.card, f k := melchior_inequality_projPoints hnc
  have hsub24 : ({2, 4} : Finset ℕ) ⊆ Finset.Icc 2 S.card := by
    intro k hk; simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rw [Finset.mem_Icc]; rcases hk with rfl | rfl <;> omega
  have hrest_le : ∀ k ∈ Finset.Icc 2 S.card \ ({2, 4} : Finset ℕ), f k ≤ 0 := by
    intro k hk
    rw [Finset.mem_sdiff, Finset.mem_Icc] at hk
    have hk2 : k ≠ 2 := fun h ↦ hk.2 (by simp [h])
    have hk4 : k ≠ 4 := fun h ↦ hk.2 (by simp [h])
    have hk3 : 3 ≤ k := by omega
    dsimp [f]
    exact mul_nonpos_of_nonpos_of_nonneg (by omega) (Int.natCast_nonneg _)
  have hsplit := Finset.sum_sdiff hsub24 (f := f)
  have hsum_le : ∑ k ∈ Finset.Icc 2 S.card, f k ≤ f 2 + f 4 := by
    have hnonpos := Finset.sum_nonpos hrest_le
    have h24 : ∑ k ∈ ({2, 4} : Finset ℕ), f k = f 2 + f 4 := by
      rw [Finset.sum_pair (by decide)]
    linarith
  have hval : f 2 + f 4 =
      (projLineMultiplicityCount S 2 : ℤ) - (projLineMultiplicityCount S 4 : ℤ) := by
    dsimp [f]; ring
  omega

/-- **Unconditional Melchior bound (`13 ≤ n ≤ 15`)**: in `ℙ ℝ (Fin 3 → ℝ)`, no geometric `(n_4)`
configuration exists for `13 ≤ n ≤ 15`. Proved from `melchior_inequality_projPoints` and
ordered-pair disjointness on determined lines. -/
theorem not_exists_isGeomConfig_four_real_of_thirteen_le_le_fifteen
    {n : ℕ} (hn13 : 13 ≤ n) (hn15 : n ≤ 15) :
    ¬ ∃ P L : Finset (ℙ ℝ (Fin 3 → ℝ)), IsGeomConfig n 4 P L := by
  classical
  rintro ⟨P, L, hcfg⟩
  have hn1 : 1 ≤ n := by omega
  obtain ⟨f, hfP, hgp⟩ := hcfg.exists_inGeneralPosition_three (by decide) hn1
  have hnc : ¬ IsCollinear (P : Set (ℙ ℝ (Fin 3 → ℝ))) := fun hcol ↦ by
    have hsub : ({f 0, f 1, f 2} : Set (ℙ ℝ (Fin 3 → ℝ))) ⊆ P := fun _ hx ↦ by
      rcases hx with rfl | rfl | rfl <;> exact Finset.mem_coe.mpr (hfP _)
    exact (inGeneralPosition_three_iff_not_collinear_triple.mp hgp).2 0 1 2
      (by decide) (by decide) (by decide) (isCollinear_subset _ _ hsub hcol)
  obtain ⟨hP, hL, _, hdegL⟩ := isGeomConfig_iff.mp hcfg
  have hn_le_t4 : n ≤ projLineMultiplicityCount P 4 := by
    let D4 := (determinedProjLines P).filter fun H ↦ projPointCount P H = 4
    have hsub : L.image dualLine ⊆ D4 := by
      intro H hH; rcases Finset.mem_image.mp hH with ⟨l, hl, rfl⟩
      have hcnt : projPointCount P (dualLine l) = 4 := by
        rw [projPointCount_def]
        exact (congrArg Finset.card (Finset.filter_congr fun p _ ↦
          mem_dualLine_iff)).trans (hdegL l hl)
      exact Finset.mem_filter.mpr
        ⟨determinedProjLines_mem_of_two_le (finrank_submodule_dualLine l) (by omega), hcnt⟩
    calc n = L.card := hL.symm
      _ = (L.image dualLine).card := (Finset.card_image_of_injective L dualLine_injective).symm
      _ ≤ D4.card := Finset.card_le_card hsub
      _ = projLineMultiplicityCount P 4 := (projLineMultiplicityCount_def P 4).symm
  have ht2_lower : 3 + n ≤ projLineMultiplicityCount P 2 := by
    have hmel := melchior_three_add_t4_le_t2 (by omega : 4 ≤ P.card) hnc
    omega
  let D2 := (determinedProjLines P).filter fun H ↦ projPointCount P H = 2
  let D4 := (determinedProjLines P).filter fun H ↦ projPointCount P H = 4
  let pairs : Projectivization.Subspace ℝ (Fin 3 → ℝ) →
      Finset (ℙ ℝ (Fin 3 → ℝ) × ℙ ℝ (Fin 3 → ℝ)) :=
    fun H ↦ P.offDiag.filter fun pq ↦ pq.1 ∈ H ∧ pq.2 ∈ H
  have hdisj_all :
      (↑(D2 ∪ D4) : Set (Projectivization.Subspace ℝ (Fin 3 → ℝ))).PairwiseDisjoint pairs := by
    intro H₁ h1 H₂ h2 hne
    refine Finset.disjoint_left.mpr fun ⟨p, q⟩ hpq₁ hpq₂ ↦ hne ?_
    simp only [pairs, Finset.mem_filter, Finset.mem_offDiag] at hpq₁ hpq₂
    have hdet1 : H₁ ∈ determinedProjLines P := by
      rcases Finset.mem_union.mp h1 with h | h <;> exact (Finset.mem_filter.mp h).1
    have hdet2 : H₂ ∈ determinedProjLines P := by
      rcases Finset.mem_union.mp h2 with h | h <;> exact (Finset.mem_filter.mp h).1
    have huniq := existsUnique_line_of_ne hpq₁.1.2.2
    exact (huniq.unique ⟨finrank_two_of_mem_determinedProjLines hdet1, hpq₁.2⟩
      ⟨finrank_two_of_mem_determinedProjLines hdet2, hpq₂.2⟩)
  have hdisj24 : Disjoint D2 D4 := Finset.disjoint_left.mpr fun H h2 h4 ↦ by
    have c2 := (Finset.mem_filter.mp h2).2
    have c4 := (Finset.mem_filter.mp h4).2
    omega
  have hbi_sub : (D2 ∪ D4).biUnion pairs ⊆ P.offDiag :=
    Finset.biUnion_subset.mpr fun _ _ ↦ Finset.filter_subset _ _
  have hsum_ub : ∑ H ∈ D2, (pairs H).card + ∑ H ∈ D4, (pairs H).card ≤ n * (n - 1) := by
    calc ∑ H ∈ D2, (pairs H).card + ∑ H ∈ D4, (pairs H).card
        = ∑ H ∈ D2 ∪ D4, (pairs H).card := (Finset.sum_union hdisj24).symm
      _ = ((D2 ∪ D4).biUnion pairs).card := (Finset.card_biUnion hdisj_all).symm
      _ ≤ P.offDiag.card := Finset.card_le_card hbi_sub
      _ = n * (n - 1) := by
        rw [Finset.offDiag_card, hP]
        cases n with
        | zero => simp at hn13
        | succ m => rw [Nat.mul_succ]; simp
  have hsum2 : ∑ H ∈ D2, (pairs H).card = 2 * projLineMultiplicityCount P 2 := by
    rw [projLineMultiplicityCount_def]
    calc ∑ H ∈ D2, (pairs H).card
        = ∑ _ ∈ D2, 2 := Finset.sum_congr rfl fun H hH ↦ by
          rw [card_offDiag_filter_line, (Finset.mem_filter.mp hH).2]
      _ = 2 * D2.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have hsum4 : ∑ H ∈ D4, (pairs H).card = 12 * projLineMultiplicityCount P 4 := by
    rw [projLineMultiplicityCount_def]
    calc ∑ H ∈ D4, (pairs H).card
        = ∑ _ ∈ D4, 12 := Finset.sum_congr rfl fun H hH ↦ by
          rw [card_offDiag_filter_line, (Finset.mem_filter.mp hH).2]
      _ = 12 * D4.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  rw [hsum2, hsum4] at hsum_ub
  have hfinal : 2 * (3 + n) + 12 * n ≤ n * (n - 1) := by nlinarith
  interval_cases n <;> norm_num at hfinal

private lemma exists_isGeomConfig_thirtyFive_four_real :
    ∃ P L : Finset (ℙ ℝ (Fin 3 → ℝ)), IsGeomConfig 35 4 P L := by
  obtain ⟨P, L, h18⟩ := exists_isGeomConfig_eighteen_four_real
  obtain ⟨P', L', h35⟩ := exists_isGeomConfig_two_mul_sub_one (by decide : 1 ≤ 18) h18
  exact ⟨P', L', h35⟩

private lemma exists_isGeomConfig_thirtySeven_four_real :
    ∃ P L : Finset (ℙ ℝ (Fin 3 → ℝ)), IsGeomConfig 37 4 P L := by
  obtain ⟨P₁, p₀, ℓ, h₁, -, hp₀, hℓ_inj, hℓ_mem, hcr₁⟩ :=
    exists_isGeomConfig_eighteen_four_real_crossRatio_phi
  obtain ⟨P₂, L₂, m₀, q, h₂, hm₀, hq_inj, hq_mem, hcr₂⟩ :=
    exists_isGeomConfig_twenty_four_real_crossRatio_phi
  obtain ⟨P', L', h37⟩ := exists_isGeomConfig_add_sub_one_of_crossRatio h₁ h₂ hp₀ hℓ_inj hℓ_mem
    hm₀ hq_inj hq_mem (hcr₁.trans hcr₂.symm)
  exact ⟨P', L', h37⟩

private lemma exists_isGeomConfig_add_four_real {n₁ n₂ : ℕ}
    (h₁ : ∃ P L : Finset (ℙ ℝ (Fin 3 → ℝ)), IsGeomConfig n₁ 4 P L)
    (h₂ : ∃ P L : Finset (ℙ ℝ (Fin 3 → ℝ)), IsGeomConfig n₂ 4 P L) :
    ∃ P L : Finset (ℙ ℝ (Fin 3 → ℝ)), IsGeomConfig (n₁ + n₂) 4 P L := by
  obtain ⟨_, _, c₁⟩ := h₁
  obtain ⟨_, _, c₂⟩ := h₂
  exact exists_isGeomConfig_add_pair c₁ c₂

/-- **Grünbaum–Bokowski–Cuntz `(n_4)` Existence Theorem** (proved under standard Lean axioms):
for every integer `n ≥ 18` with `n ≠ 19` and `n ≠ 23`, a geometric `(n_4)` configuration exists
in `ℙ ℝ (Fin 3 → ℝ)`
(B. Grünbaum and J. F. Rigby, *J. London Math. Soc.* (2) 41 (1990), pp. 336–346;
B. Grünbaum, *European J. Combin.* 29 (2008), pp. 1910–1918, and *Configurations of Points and
Lines*, Graduate Studies in Mathematics 103, American Mathematical Society, 2009;
J. Bokowski and L. Schewe, *Computational Geometry* 46 (2013), pp. 532–540;
J. Bokowski and V. Pilaud, *Ars Math. Contemp.* 10 (2016), pp. 99–112;
M. Cuntz, *Ars Math. Contemp.* 14 (2018), pp. 157–163). -/
theorem grunbaum_bokowski_cuntz_exists_isGeomConfig_four_real
    {n : ℕ} (hn18 : 18 ≤ n) (hn19 : n ≠ 19) (hn23 : n ≠ 23) :
    ∃ P L : Finset (ℙ ℝ (Fin 3 → ℝ)), IsGeomConfig n 4 P L := by
  by_cases h42 : 42 ≤ n
  · have ih := grunbaum_bokowski_cuntz_exists_isGeomConfig_four_real
      (n := n - 18) (by omega) (by omega) (by omega)
    obtain ⟨P, L, hadd⟩ :=
      exists_isGeomConfig_add_four_real exists_isGeomConfig_eighteen_four_real ih
    rw [show 18 + (n - 18) = n by omega] at hadd
    exact ⟨P, L, hadd⟩
  · interval_cases n
    · exact exists_isGeomConfig_eighteen_four_real
    · exact absurd rfl hn19
    · exact exists_isGeomConfig_four_mul_four_real (m := 5) (by decide)
    · exact exists_isGeomConfig_three_mul_four_real (m := 7) (by decide)
    · exact exists_isGeomConfig_twentyTwo_four_real
    · exact absurd rfl hn23
    · exact exists_isGeomConfig_three_mul_four_real (m := 8) (by decide)
    · exact exists_isGeomConfig_twentyFive_four_real
    · exact exists_isGeomConfig_twentySix_four_real
    · exact exists_isGeomConfig_three_mul_four_real (m := 9) (by decide)
    · exact exists_isGeomConfig_four_mul_four_real (m := 7) (by decide)
    · exact exists_isGeomConfig_twentyNine_four_real
    · exact exists_isGeomConfig_three_mul_four_real (m := 10) (by decide)
    · exact exists_isGeomConfig_thirtyOne_four_real
    · exact exists_isGeomConfig_four_mul_four_real (m := 8) (by decide)
    · exact exists_isGeomConfig_three_mul_four_real (m := 11) (by decide)
    · exact exists_isGeomConfig_thirtyFour_four_real
    · exact exists_isGeomConfig_thirtyFive_four_real
    · exact exists_isGeomConfig_three_mul_four_real (m := 12) (by decide)
    · exact exists_isGeomConfig_thirtySeven_four_real
    · exact exists_isGeomConfig_add_four_real exists_isGeomConfig_eighteen_four_real
        (exists_isGeomConfig_four_mul_four_real (m := 5) (by decide))
    · exact exists_isGeomConfig_add_four_real exists_isGeomConfig_eighteen_four_real
        (exists_isGeomConfig_three_mul_four_real (m := 7) (by decide))
    · exact exists_isGeomConfig_add_four_real exists_isGeomConfig_eighteen_four_real
        exists_isGeomConfig_twentyTwo_four_real
    · exact exists_isGeomConfig_add_four_real
        (exists_isGeomConfig_four_mul_four_real (m := 5) (by decide))
        (exists_isGeomConfig_three_mul_four_real (m := 7) (by decide))
termination_by n

/-- **Existence for `n = 18` and all `n ≥ 20` given `(23_4)`** (proved under standard Lean
axioms): given a real geometric `(23_4)` configuration, a geometric `(n_4)` configuration exists
in `ℙ ℝ (Fin 3 → ℝ)` for every integer `n` satisfying `n = 18 ∨ 20 ≤ n`. -/
theorem exists_isGeomConfig_four_real_of_exists_twentyThree
    (h23 : ∃ P L : Finset (ℙ ℝ (Fin 3 → ℝ)), IsGeomConfig 23 4 P L)
    {n : ℕ} (hn : n = 18 ∨ 20 ≤ n) :
    ∃ P L : Finset (ℙ ℝ (Fin 3 → ℝ)), IsGeomConfig n 4 P L := by
  by_cases hn23 : n = 23
  · exact hn23 ▸ h23
  · exact grunbaum_bokowski_cuntz_exists_isGeomConfig_four_real (by omega) (by omega) hn23

example : ∃ P L : Finset (ℙ ℝ (Fin 3 → ℝ)), IsGeomConfig 18 4 P L :=
  grunbaum_bokowski_cuntz_exists_isGeomConfig_four_real (by decide) (by decide) (by decide)

example : (16 = 16 ∨ 16 = 17) ∧ (17 = 16 ∨ 17 = 17) ∧
    (1 ≤ 18 ∧ 18 ≠ 19 ∧ (18 = 18 ∨ 20 ≤ 18)) ∧
    (1 ≤ 20 ∧ 20 ≠ 19 ∧ (20 = 18 ∨ 20 ≤ 20)) := by
  decide

end BaseAndMelchior

/-! ### 2. Bokowski–Schewe `(16_4)`/`(17_4)` Nonexistence and `(n_4)` Spectrum (`n ≠ 19`) -/

section Pillars

/-- **Bokowski–Schewe `(16_4)` and `(17_4)` Nonexistence Theorem**: no geometric `(n_4)`
configuration exists in `ℙ ℝ (Fin 3 → ℝ)` for `n = 16` or `n = 17`
(J. Bokowski and L. Schewe, *Rev. Roumaine Math. Pures Appl.* 50 (2005), pp. 483–493;
B. Grünbaum, *Configurations of Points and Lines*, Graduate Studies in Mathematics 103,
American Mathematical Society, 2009; J. Bokowski and L. Schewe, *Computational Geometry:
Theory and Applications* (Elsevier) 46 (2013), pp. 532–540). -/
theorem bokowski_schewe_not_exists_isGeomConfig_four_real
    {n : ℕ} (hn : n = 16 ∨ n = 17) :
    ¬ ∃ P L : Finset (ℙ ℝ (Fin 3 → ℝ)), IsGeomConfig n 4 P L := by
  rcases hn with rfl | rfl
  · exact not_exists_isGeomConfig_sixteen_four_real
  · exact not_exists_isGeomConfig_seventeen_four_real

/-- **Nonexistence for `1 ≤ n ≤ 17`** in `ℙ ℝ (Fin 3 → ℝ)`: combines counting (`1 ≤ n ≤ 12`),
Melchior's inequality (`13 ≤ n ≤ 15`), and `bokowski_schewe_not_exists_isGeomConfig_four_real`
(`n = 16, 17`). -/
theorem not_exists_isGeomConfig_four_real_of_le_seventeen
    {n : ℕ} (hn1 : 1 ≤ n) (hn17 : n ≤ 17) :
    ¬ ∃ P L : Finset (ℙ ℝ (Fin 3 → ℝ)), IsGeomConfig n 4 P L := by
  by_cases h12 : n ≤ 12
  · exact not_exists_isGeomConfig_four_of_le_twelve hn1 h12
  · by_cases h15 : n ≤ 15
    · exact not_exists_isGeomConfig_four_real_of_thirteen_le_le_fifteen (by omega) h15
    · exact bokowski_schewe_not_exists_isGeomConfig_four_real (by omega)

/-- **Reduction of the `(n_4)` existence spectrum (`n ≠ 19`) to `n = 23`**: given a real
geometric `(23_4)` configuration, for every integer `n ≥ 1` with `n ≠ 19`, a geometric `(n_4)`
configuration exists in `ℙ ℝ (Fin 3 → ℝ)` if and only if `n = 18 ∨ 20 ≤ n`. Whether a real
geometric `(19_4)` configuration exists remains open. -/
theorem exists_isGeomConfig_four_real_iff_of_exists_twentyThree
    (h23 : ∃ P L : Finset (ℙ ℝ (Fin 3 → ℝ)), IsGeomConfig 23 4 P L)
    {n : ℕ} (hn1 : 1 ≤ n) (hn19 : n ≠ 19) :
    (∃ P L : Finset (ℙ ℝ (Fin 3 → ℝ)), IsGeomConfig n 4 P L) ↔ n = 18 ∨ 20 ≤ n := by
  refine ⟨fun hex ↦ ?_, exists_isGeomConfig_four_real_of_exists_twentyThree h23⟩
  by_contra h
  exact not_exists_isGeomConfig_four_real_of_le_seventeen hn1 (by omega) hex

end Pillars

end Projectivization
