module

public import PaperLib.Data.Int.ArithmeticProgressionCover
public import PaperLib.Data.Int.ChineseRemainder
public import Mathlib.Data.Int.Interval

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.GCDMonoid.FinsetLemmas
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Filter
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Set.Pairwise.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

/-!
# Finite Chinese Remainder Theorem, Arithmetic-Progression Intersections, and Covering Density

This module bridges the finite-family non-coprime Chinese Remainder Theorem
(`PaperLib.Data.Int.ChineseRemainder`) with the theory of two-sided arithmetic progressions and
covering systems of `ℤ` (`PaperLib.Data.Int.ArithmeticProgressionCover` and
`PaperLib.Data.Int.CoveringSystem`), proving all results under standard Lean axioms.

## Main results

1. **Finite Helly property and CRT intersection bridge**:
   - `PaperLib.Data.Int.congruenceClass_disjoint_iff_set`,
     `PaperLib.Data.Int.mem_finsetInter_covers_iff`,
     `PaperLib.Data.Int.finsetInter_covers_nonempty_iff_pairwise_modEq_gcd`,
     `PaperLib.Data.Int.finsetInter_covers_nonempty_iff_pairwise_not_disjoint`:
     a finite intersection of congruence classes is nonempty if and only if every pair is
     compatible modulo the greatest common divisor of their moduli (equivalently, pairwise
     nondisjoint).
   - `PaperLib.Data.Int.helly_arithProg_finset`,
     `PaperLib.Data.Int.isArithProg_finsetInter_covers_iff`,
     `PaperLib.Data.Int.isArithProg_finsetInter_iff`:
     the finite Helly property for two-sided arithmetic progressions in `ℤ` (including degenerate
     singletons with step `0`).
   - `PaperLib.Data.Int.arithProg_finsetInter_chineseRemainderFinset_iff`:
     a finite intersection of positive-modulus congruence classes is an arithmetic progression if
     and only if pairwise gcd-compatibility holds, in which case it equals the progression anchored
     at `Int.chineseRemainderFinset` with step equal to the finset `lcm`.

2. **Canonical `[0, lcm)` window characterization**:
   - `PaperLib.Data.Int.chineseRemainderFinset_canonicalIco_lcm_simp`:
     the set of simultaneous solutions in `Finset.Ico 0 (s.lcm m)` is the singleton
     `{(Int.chineseRemainderFinset s m hm v hcompat).1}`.
   - Coherence lemmas across subsets and insertions (`chineseRemainderFinset_eq_of_subset_modEq`,
     `chineseRemainderFinset_insert_modEq`) and cardinality counting in `[0, lcm)`.

3. **Distributivity of `Nat.gcd` over `Finset.lcm` and coprime splitting**:
   - `PaperLib.Data.Int.gcdFinsetLcm_distributive_coprimeSplit_simp`:
     for coprime `b₁, b₂`, `Nat.gcd (b₁ * b₂) (s.lcm f)` splits as the product of the two
     distributed finset `lcm`s.
   - Coprimality characterizations (`coprime_finsetLcm_left_iff`, `coprime_finsetLcm_right_iff`),
     coprime-component pruning (`gcd_finsetLcm_union_of_coprime_left`,
     `gcd_finsetLcm_filter_not_coprime`), and `finsetLcm_eq_prod_of_pairwise_coprime`.

4. **Periodic `lcm`-window counting, quantitative rational density, and exact-cover criteria**:
   - Exact counts over intervals of length divisible by `m` (`card_filter_covers_Ico_eq_of_dvd`,
     `card_filter_covers_Ico_mul_lcm`), general `N / m` vs `N / m + 1` bounds
     (`card_filter_covers_Ico_bounds`), and strict rational density error `< 1 / N`
     (`rationalDensity_covers_Ico_err_lt`) and `< s.card / N` for pairwise disjoint families
     (`disjointUnion_rationalDensity_Ico_err_lt`).
   - `PaperLib.Data.Int.coveringSystem_reciprocalModulusSum_ge_one`:
     every finite positive-modulus covering system satisfies `1 ≤ ∑ i ∈ s, 1 / m_i`.
   - `PaperLib.Data.Int.disjointArithProgCover_lcmDensity_exact_one`:
     a covering system is pairwise disjoint if and only if `∑ i ∈ s, 1 / m_i = 1`, with list
     equivalences (`listCoveringSystem_sum_inv_moduli_eq_one_iff_pairwise_disjoint`) and
     Crittenden–Vanden Eynden finite-prefix bridges (`coversAllInt_finset_of_covers_Icc_two_pow`,
     `coveringSystem_reciprocalModulusSum_ge_one_of_covers_Icc_two_pow`,
     `disjointArithProgCover_lcmDensity_exact_one_of_covers_Icc_two_pow`).

## References

* G. H. Hardy, E. M. Wright, D. R. Heath-Brown, and J. H. Silverman, *An Introduction to the
  Theory of Numbers*, 6th ed., Oxford University Press, 2008, DOI
  `10.1093/oso/9780199219858.001.0001`, ISBN `978-0-19-921986-5`.
* K. Ireland and M. Rosen, *A Classical Introduction to Modern Number Theory*, 2nd ed., Graduate
  Texts in Mathematics 84, Springer-Verlag, New York, 1990, DOI `10.1007/978-1-4757-2103-4`, ISBN
  `0-387-97329-X`.
-/

public section

namespace PaperLib.Data.Int

/-! ### Private auxiliary helpers -/

private lemma finset_lcm_dvd_iff_forall_dvd {ι : Type*} (s : Finset ι) (m : ι → ℕ) (n : ℕ) :
    s.lcm m ∣ n ↔ ∀ i ∈ s, m i ∣ n :=
  ⟨fun h _ hi ↦ dvd_trans (Finset.dvd_lcm hi) h, fun h ↦ Finset.lcm_dvd h⟩

private lemma modEq_finset_lcm_iff_forall_modEq {ι : Type*} (s : Finset ι) (m : ι → ℕ)
    (x y : ℤ) :
    x ≡ y [ZMOD ((s.lcm m : ℕ) : ℤ)] ↔ ∀ i ∈ s, x ≡ y [ZMOD (m i : ℤ)] := by
  simp only [Int.modEq_iff_dvd, Int.natCast_dvd]
  exact finset_lcm_dvd_iff_forall_dvd s m (y - x).natAbs

private lemma finset_card_biUnion_eq_sum_iff {ι α : Type*} [DecidableEq α]
    (s : Finset ι) (F : ι → Finset α) :
    (s.biUnion F).card = ∑ i ∈ s, (F i).card ↔
      (s : Set ι).Pairwise fun i j ↦ Disjoint (F i) (F j) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s has ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert has]
    have hle_biU : (s.biUnion F).card ≤ ∑ i ∈ s, (F i).card := Finset.card_biUnion_le
    have hcard_union : (F a ∪ s.biUnion F).card + (F a ∩ s.biUnion F).card =
        (F a).card + (s.biUnion F).card := Finset.card_union_add_card_inter (F a) (s.biUnion F)
    constructor
    · intro heq
      have hinter0 : (F a ∩ s.biUnion F).card = 0 := by omega
      have hbiU_eq : (s.biUnion F).card = ∑ i ∈ s, (F i).card := by omega
      have hdisj_a : Disjoint (F a) (s.biUnion F) :=
        Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp hinter0)
      rw [Finset.coe_insert, Set.pairwise_insert]
      refine ⟨ih.mp hbiU_eq, fun b hb _ ↦ ?_⟩
      have hdisj_ab : Disjoint (F a) (F b) :=
        hdisj_a.mono_right (Finset.subset_biUnion_of_mem F hb)
      exact ⟨hdisj_ab, hdisj_ab.symm⟩
    · intro hpair
      rw [Finset.coe_insert, Set.pairwise_insert] at hpair
      have hdisj_a : Disjoint (F a) (s.biUnion F) := by
        rw [Finset.disjoint_biUnion_right]
        intro b hb
        exact (hpair.2 b hb (fun h ↦ has (h ▸ hb))).1
      rw [Finset.card_union_of_disjoint hdisj_a, ih.mpr hpair.1]

private lemma shifted_residue_mem_Ico {a z : ℤ} {M : ℕ} (hM : 0 < M) :
    a + (z - a) % (M : ℤ) ∈ Finset.Ico a (a + (M : ℤ)) := by
  have hM' : (0 : ℤ) < (M : ℤ) := Nat.cast_pos.mpr hM
  rw [Finset.mem_Ico]
  exact ⟨by linarith [Int.emod_nonneg (z - a) hM'.ne'],
    by linarith [Int.emod_lt_of_pos (z - a) hM']⟩

private lemma shifted_residue_covers_iff {c : Int.CongruenceClass} {M : ℕ}
    (hdvd : c.modulus ∣ M) (a z : ℤ) :
    c.Covers (a + (z - a) % (M : ℤ)) ↔ c.Covers z := by
  have hmodM : a + (z - a) % (M : ℤ) ≡ z [ZMOD (M : ℤ)] := by
    have h1 : (z - a) % (M : ℤ) ≡ z - a [ZMOD (M : ℤ)] := Int.mod_modEq (z - a) (M : ℤ)
    simpa [add_sub_cancel] using h1.add_left a
  have hmod : a + (z - a) % (M : ℤ) ≡ z [ZMOD (c.modulus : ℤ)] :=
    hmodM.of_dvd (Int.natCast_dvd_natCast.mpr hdvd)
  simp only [Int.CongruenceClass.covers_iff]
  exact ⟨hmod.symm.trans, hmod.trans⟩

private lemma finset_Ico_filter_biUnion_eq {ι : Type*} (s : Finset ι)
    (c : ι → Int.CongruenceClass) (a b : ℤ) :
    (Finset.Ico a b).filter (fun z ↦ ∃ i ∈ s, (c i).Covers z) =
      s.biUnion fun i ↦ (Finset.Ico a b).filter fun z ↦ (c i).Covers z := by
  ext z
  simp only [Finset.mem_filter, Finset.mem_biUnion]
  exact ⟨fun ⟨hz, i, hi, hc⟩ ↦ ⟨i, hi, hz, hc⟩, fun ⟨i, hi, hz, hc⟩ ↦ ⟨hz, i, hi, hc⟩⟩

private lemma rat_div_lcm_eq_inv {m L : ℕ} (hm : 0 < m) (hL : 0 < L) (hdvd : m ∣ L) :
    ((L / m : ℕ) : ℚ) / (L : ℚ) = (1 : ℚ) / (m : ℚ) := by
  have hm' : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hL' : (L : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hL.ne'
  have hmul : (L / m : ℕ) * m = L := Nat.div_mul_cancel hdvd
  have hmulQ : ((L / m : ℕ) : ℚ) * (m : ℚ) = (L : ℚ) := by exact_mod_cast hmul
  field_simp [hm', hL']
  linarith

/-! ### Section 1: Congruence-class intersections, finite Helly property, and CRT bridge -/

section FinsetCRTArithProgBridge

variable {ι : Type*}

/-- Two `Int.CongruenceClass`es are disjoint in the sense of `Int.CongruenceClass.Disjoint` if and
only if their covered integer subsets are set-theoretically disjoint. -/
theorem congruenceClass_disjoint_iff_set (c₁ c₂ : Int.CongruenceClass) :
    c₁.Disjoint c₂ ↔ Disjoint {z : ℤ | c₁.Covers z} {z : ℤ | c₂.Covers z} := by
  rw [Int.CongruenceClass.disjoint_iff, Set.disjoint_left]
  exact ⟨fun h z h1 h2 ↦ h z ⟨h1, h2⟩, fun h z ⟨h1, h2⟩ ↦ h h1 h2⟩

/-- Membership in a finite intersection of covered sets of congruence classes is equivalent to
being covered by every class in the finset. -/
theorem mem_finsetInter_covers_iff (s : Finset ι) (c : ι → Int.CongruenceClass) (z : ℤ) :
    z ∈ (⋂ i ∈ s, {w : ℤ | (c i).Covers w}) ↔ ∀ i ∈ s, (c i).Covers z := by
  simp only [Set.mem_iInter, Set.mem_ofPred_eq]

/-- A finite intersection of congruence classes in `ℤ` is nonempty if and only if every pair of
distinct classes in the family has congruent residues modulo the gcd of their moduli. -/
theorem finsetInter_covers_nonempty_iff_pairwise_modEq_gcd (s : Finset ι)
    (c : ι → Int.CongruenceClass) :
    (⋂ i ∈ s, {z : ℤ | (c i).Covers z}).Nonempty ↔
      ∀ i ∈ s, ∀ j ∈ s, i ≠ j →
        (c i).residue ≡ (c j).residue [ZMOD (Nat.gcd (c i).modulus (c j).modulus : ℤ)] := by
  simpa only [Set.Nonempty, Set.mem_iInter, Set.mem_ofPred_eq, Int.CongruenceClass.covers_iff]
    using Int.exists_forall_modEq_iff_pairwise_modEq_gcd s
      (fun i ↦ (c i).modulus) (fun i ↦ (c i).residue)

/-- A finite intersection of congruence classes in `ℤ` is nonempty if and only if no two distinct
classes in the family are disjoint. -/
theorem finsetInter_covers_nonempty_iff_pairwise_not_disjoint (s : Finset ι)
    (c : ι → Int.CongruenceClass) :
    (⋂ i ∈ s, {z : ℤ | (c i).Covers z}).Nonempty ↔
      ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ¬ (c i).Disjoint (c j) := by
  rw [finsetInter_covers_nonempty_iff_pairwise_modEq_gcd]
  refine forall₅_congr fun i _ j _ _ ↦ ?_
  rw [Int.CongruenceClass.disjoint_iff_not_modEq_gcd, not_not]

/-- **Finite Helly property for two-sided arithmetic progressions in `ℤ`.**
If a finite family of arithmetic progressions (including degenerate singletons with step `0`) is
pairwise intersecting, then the entire family has a common integer point. -/
theorem helly_arithProg_finset (s : Finset ι) (A : ι → Set ℤ)
    (hA : ∀ i ∈ s, Int.IsArithProg (A i))
    (hpair : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → (A i ∩ A j).Nonempty) :
    (⋂ i ∈ s, A i).Nonempty := by
  classical
  let c : ι → Int.CongruenceClass := fun i ↦
    if hi : i ∈ s then Classical.choose (hA i hi).exists_congruenceClass else ⟨0, 1⟩
  have hc : ∀ i ∈ s, A i = {z : ℤ | (c i).Covers z} := fun i hi ↦ by
    simp only [c, hi, ↓reduceDIte]
    exact Classical.choose_spec (hA i hi).exists_congruenceClass
  have hEq : (⋂ i ∈ s, A i) = ⋂ i ∈ s, {z : ℤ | (c i).Covers z} := by
    ext z
    simp only [Set.mem_iInter]
    exact forall₂_congr fun i hi ↦ by rw [hc i hi]
  rw [hEq, finsetInter_covers_nonempty_iff_pairwise_not_disjoint]
  intro i hi j hj hij hdisj
  obtain ⟨z, hzi, hzj⟩ := hpair i hi j hj hij
  rw [hc i hi] at hzi
  rw [hc j hj] at hzj
  exact (Int.CongruenceClass.disjoint_iff (c i) (c j)).mp hdisj z ⟨hzi, hzj⟩

/-- For a compatible finite family of positive-modulus congruence classes, their intersection equals
the single congruence class anchored at `Int.chineseRemainderFinset` modulo the finset `lcm`. -/
theorem finsetInter_covers_eq_setOf_covers_chineseRemainderFinset (s : Finset ι)
    (c : ι → Int.CongruenceClass) (hm : ∀ i ∈ s, 0 < (c i).modulus)
    (hcompat : ∀ i ∈ s, ∀ j ∈ s, i ≠ j →
      (c i).residue ≡ (c j).residue [ZMOD (Nat.gcd (c i).modulus (c j).modulus : ℤ)]) :
    (⋂ i ∈ s, {z : ℤ | (c i).Covers z}) =
      {z : ℤ | (Int.CongruenceClass.mk
        (Int.chineseRemainderFinset s (fun i ↦ (c i).modulus) hm
          (fun i ↦ (c i).residue) hcompat).1
        (s.lcm fun i ↦ (c i).modulus)).Covers z} := by
  set x₀ := (Int.chineseRemainderFinset s (fun i ↦ (c i).modulus) hm
    (fun i ↦ (c i).residue) hcompat).1
  have hx₀ : ∀ i ∈ s, x₀ ≡ (c i).residue [ZMOD ((c i).modulus : ℤ)] :=
    (Int.chineseRemainderFinset_spec s (fun i ↦ (c i).modulus) hm
      (fun i ↦ (c i).residue) hcompat).2.2
  ext z
  simp only [Set.mem_iInter, Set.mem_ofPred_eq, Int.CongruenceClass.covers_iff]
  rw [modEq_finset_lcm_iff_forall_modEq]
  exact forall₂_congr fun i hi ↦ ⟨fun hz ↦ hz.trans (hx₀ i hi).symm, fun hz ↦ hz.trans (hx₀ i hi)⟩

/-- Explicit arithmetic-progression form of a compatible finite intersection of positive-modulus
congruence classes via `Int.chineseRemainderFinset` and `Finset.lcm`. -/
theorem finsetInter_covers_eq_arithProg_chineseRemainderFinset (s : Finset ι)
    (c : ι → Int.CongruenceClass) (hm : ∀ i ∈ s, 0 < (c i).modulus)
    (hcompat : ∀ i ∈ s, ∀ j ∈ s, i ≠ j →
      (c i).residue ≡ (c j).residue [ZMOD (Nat.gcd (c i).modulus (c j).modulus : ℤ)]) :
    (⋂ i ∈ s, {z : ℤ | (c i).Covers z}) =
      {z : ℤ | ∃ t : ℤ, z =
        (Int.chineseRemainderFinset s (fun i ↦ (c i).modulus) hm
          (fun i ↦ (c i).residue) hcompat).1 +
          ((s.lcm fun i ↦ (c i).modulus : ℕ) : ℤ) * t} := by
  rw [finsetInter_covers_eq_setOf_covers_chineseRemainderFinset s c hm hcompat]
  ext z
  simp only [Set.mem_ofPred_eq, Int.CongruenceClass.covers_iff]
  rw [Int.modEq_comm, Int.modEq_iff_dvd]
  exact ⟨fun ⟨t, ht⟩ ↦ ⟨t, by linarith⟩, fun ⟨t, ht⟩ ↦ ⟨t, by linarith⟩⟩

/-- **Unified CRT–Arithmetic-Progression Intersection Theorem.**
For a finite family of positive-modulus congruence classes, their intersection is an arithmetic
progression in `ℤ` if and only if the family is pairwise gcd-compatible and the intersection equals
the arithmetic progression `{x₀ + L * t | t ∈ ℤ}` with `x₀ = Int.chineseRemainderFinset ...` and
`L = s.lcm (fun i ↦ (c i).modulus)`. -/
theorem arithProg_finsetInter_chineseRemainderFinset_iff (s : Finset ι)
    (c : ι → Int.CongruenceClass) (hm : ∀ i ∈ s, 0 < (c i).modulus) :
    Int.IsArithProg (⋂ i ∈ s, {z : ℤ | (c i).Covers z}) ↔
      ∃ hcompat : ∀ i ∈ s, ∀ j ∈ s, i ≠ j →
        (c i).residue ≡ (c j).residue [ZMOD (Nat.gcd (c i).modulus (c j).modulus : ℤ)],
        (⋂ i ∈ s, {z : ℤ | (c i).Covers z}) =
          {z : ℤ | ∃ t : ℤ, z =
            (Int.chineseRemainderFinset s (fun i ↦ (c i).modulus) hm
              (fun i ↦ (c i).residue) hcompat).1 +
              ((s.lcm fun i ↦ (c i).modulus : ℕ) : ℤ) * t} := by
  constructor
  · intro hAP
    have hcompat := (finsetInter_covers_nonempty_iff_pairwise_modEq_gcd s c).mp hAP.nonempty
    exact ⟨hcompat, finsetInter_covers_eq_arithProg_chineseRemainderFinset s c hm hcompat⟩
  · rintro ⟨hcompat, hEq⟩
    exact Int.isArithProg_iff.mpr ⟨_, _, hEq⟩

/-- A finite intersection of arbitrary congruence classes (allowing modulus `0`) is an arithmetic
progression if and only if it is nonempty. -/
theorem isArithProg_finsetInter_covers_iff (s : Finset ι) (c : ι → Int.CongruenceClass) :
    Int.IsArithProg (⋂ i ∈ s, {z : ℤ | (c i).Covers z}) ↔
      (⋂ i ∈ s, {z : ℤ | (c i).Covers z}).Nonempty := by
  refine ⟨Int.IsArithProg.nonempty, fun ⟨x₀, hx₀⟩ ↦ ?_⟩
  rw [mem_finsetInter_covers_iff] at hx₀
  have hEq : (⋂ i ∈ s, {z : ℤ | (c i).Covers z}) =
      {z : ℤ | (Int.CongruenceClass.mk x₀ (s.lcm fun i ↦ (c i).modulus)).Covers z} := by
    ext z
    simp only [Set.mem_iInter, Set.mem_ofPred_eq, Int.CongruenceClass.covers_iff]
    rw [modEq_finset_lcm_iff_forall_modEq]
    exact forall₂_congr fun i hi ↦ ⟨fun hz ↦ hz.trans (hx₀ i hi).symm, fun hz ↦ hz.trans (hx₀ i hi)⟩
  rw [hEq]
  exact Int.CongruenceClass.isArithProg_setOf_covers _

/-- A finite intersection of arithmetic progressions in `ℤ` is itself an arithmetic progression if
and only if the progressions are pairwise intersecting. -/
theorem isArithProg_finsetInter_iff (s : Finset ι) (A : ι → Set ℤ)
    (hA : ∀ i ∈ s, Int.IsArithProg (A i)) :
    Int.IsArithProg (⋂ i ∈ s, A i) ↔
      ∀ i ∈ s, ∀ j ∈ s, i ≠ j → (A i ∩ A j).Nonempty := by
  classical
  constructor
  · intro hAP i hi j hj _
    obtain ⟨z, hz⟩ := hAP.nonempty
    rw [Set.mem_iInter₂] at hz
    exact ⟨z, hz i hi, hz j hj⟩
  · intro hpair
    let c : ι → Int.CongruenceClass := fun i ↦
      if hi : i ∈ s then Classical.choose (hA i hi).exists_congruenceClass else ⟨0, 1⟩
    have hc : ∀ i ∈ s, A i = {z : ℤ | (c i).Covers z} := fun i hi ↦ by
      simp only [c, hi, ↓reduceDIte]
      exact Classical.choose_spec (hA i hi).exists_congruenceClass
    have hEq : (⋂ i ∈ s, A i) = ⋂ i ∈ s, {z : ℤ | (c i).Covers z} := by
      ext z
      simp only [Set.mem_iInter]
      exact forall₂_congr fun i hi ↦ by rw [hc i hi]
    rw [hEq, isArithProg_finsetInter_covers_iff, ← hEq]
    exact helly_arithProg_finset s A hA hpair

end FinsetCRTArithProgBridge

/-! ### Section 2: Canonical `Finset.Ico 0 L` CRT Characterization -/

section CanonicalIcoCRT

variable {ι : Type*}

/-- The canonical CRT solution produced by `Int.chineseRemainderFinset` is nonnegative. -/
@[simp]
theorem chineseRemainderFinset_nonneg (s : Finset ι) (m : ι → ℕ) (hm : ∀ i ∈ s, 0 < m i)
    (v : ι → ℤ)
    (hcompat : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → v i ≡ v j [ZMOD (Nat.gcd (m i) (m j) : ℤ)]) :
    0 ≤ (Int.chineseRemainderFinset s m hm v hcompat).1 :=
  (Int.chineseRemainderFinset_spec s m hm v hcompat).1

/-- The canonical CRT solution produced by `Int.chineseRemainderFinset` is strictly less than
`s.lcm m`. -/
@[simp]
theorem chineseRemainderFinset_lt_lcm (s : Finset ι) (m : ι → ℕ) (hm : ∀ i ∈ s, 0 < m i)
    (v : ι → ℤ)
    (hcompat : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → v i ≡ v j [ZMOD (Nat.gcd (m i) (m j) : ℤ)]) :
    (Int.chineseRemainderFinset s m hm v hcompat).1 < ((s.lcm m : ℕ) : ℤ) :=
  (Int.chineseRemainderFinset_spec s m hm v hcompat).2.1

/-- The canonical CRT solution belongs to the half-open interval `Finset.Ico 0 (s.lcm m)`. -/
theorem chineseRemainderFinset_mem_Ico (s : Finset ι) (m : ι → ℕ) (hm : ∀ i ∈ s, 0 < m i)
    (v : ι → ℤ)
    (hcompat : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → v i ≡ v j [ZMOD (Nat.gcd (m i) (m j) : ℤ)]) :
    (Int.chineseRemainderFinset s m hm v hcompat).1 ∈ Finset.Ico (0 : ℤ) ((s.lcm m : ℕ) : ℤ) :=
  Finset.mem_Ico.mpr ⟨chineseRemainderFinset_nonneg s m hm v hcompat,
    chineseRemainderFinset_lt_lcm s m hm v hcompat⟩

/-- Reducing the canonical CRT solution modulo `s.lcm m` leaves it unchanged. -/
@[simp, grind =]
theorem chineseRemainderFinset_emod_lcm (s : Finset ι) (m : ι → ℕ) (hm : ∀ i ∈ s, 0 < m i)
    (v : ι → ℤ)
    (hcompat : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → v i ≡ v j [ZMOD (Nat.gcd (m i) (m j) : ℤ)]) :
    (Int.chineseRemainderFinset s m hm v hcompat).1 % ((s.lcm m : ℕ) : ℤ) =
      (Int.chineseRemainderFinset s m hm v hcompat).1 :=
  Int.emod_eq_of_lt (chineseRemainderFinset_nonneg s m hm v hcompat)
    (chineseRemainderFinset_lt_lcm s m hm v hcompat)

/-- **Canonical `[0, lcm)` singleton characterization.**
Filtering `Finset.Ico 0 (s.lcm m)` by a compatible finite system of congruences yields the
singleton `{(Int.chineseRemainderFinset s m hm v hcompat).1}`. -/
@[scoped simp, scoped grind =_]
theorem chineseRemainderFinset_canonicalIco_lcm_simp (s : Finset ι) (m : ι → ℕ)
    (hm : ∀ i ∈ s, 0 < m i) (v : ι → ℤ)
    (hcompat : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → v i ≡ v j [ZMOD (Nat.gcd (m i) (m j) : ℤ)]) :
    (Finset.Ico (0 : ℤ) ((s.lcm m : ℕ) : ℤ)).filter
        (fun x ↦ ∀ i ∈ s, x ≡ v i [ZMOD (m i : ℤ)]) =
      {(Int.chineseRemainderFinset s m hm v hcompat).1} := by
  ext x
  simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_singleton]
  constructor
  · rintro ⟨⟨hx0, hxL⟩, hmod⟩
    exact Int.eq_chineseRemainderFinset hm hcompat hx0 hxL hmod
  · rintro rfl
    have hspec := Int.chineseRemainderFinset_spec s m hm v hcompat
    exact ⟨⟨hspec.1, hspec.2.1⟩, hspec.2.2⟩

/-- **Subset coherence of `Int.chineseRemainderFinset`.**
For `t ⊆ s`, reducing the canonical CRT solution on `s` modulo `t.lcm m` recovers the canonical
CRT solution on `t` (and hence the two solutions are congruent modulo `t.lcm m`). -/
theorem chineseRemainderFinset_eq_of_subset_modEq {s t : Finset ι} (hts : t ⊆ s)
    (m : ι → ℕ) (hm : ∀ i ∈ s, 0 < m i) (v : ι → ℤ)
    (hcompat : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → v i ≡ v j [ZMOD (Nat.gcd (m i) (m j) : ℤ)]) :
    let hmt : ∀ i ∈ t, 0 < m i := fun i hi ↦ hm i (hts hi)
    let hct : ∀ i ∈ t, ∀ j ∈ t, i ≠ j → v i ≡ v j [ZMOD (Nat.gcd (m i) (m j) : ℤ)] :=
      fun i hi j hj hij ↦ hcompat i (hts hi) j (hts hj) hij
    (Int.chineseRemainderFinset s m hm v hcompat).1 % ((t.lcm m : ℕ) : ℤ) =
        (Int.chineseRemainderFinset t m hmt v hct).1 ∧
      (Int.chineseRemainderFinset s m hm v hcompat).1 ≡
        (Int.chineseRemainderFinset t m hmt v hct).1 [ZMOD ((t.lcm m : ℕ) : ℤ)] := by
  intro hmt hct
  set xs := (Int.chineseRemainderFinset s m hm v hcompat).1
  set Lt : ℤ := ((t.lcm m : ℕ) : ℤ)
  have hLt_pos : (0 : ℤ) < Lt := Nat.cast_pos.mpr (Int.finset_lcm_pos hmt)
  have hmod_rem : ∀ i ∈ t, xs % Lt ≡ v i [ZMOD (m i : ℤ)] := by
    intro i hi
    have hdvd : (m i : ℤ) ∣ Lt := Int.natCast_dvd_natCast.mpr (Finset.dvd_lcm hi)
    exact ((Int.mod_modEq xs Lt).of_dvd hdvd).trans
      ((Int.chineseRemainderFinset_spec s m hm v hcompat).2.2 i (hts hi))
  have heq : xs % Lt = (Int.chineseRemainderFinset t m hmt v hct).1 :=
    Int.eq_chineseRemainderFinset hmt hct (Int.emod_nonneg xs hLt_pos.ne')
      (Int.emod_lt_of_pos xs hLt_pos) hmod_rem
  exact ⟨heq, by rw [← heq]; exact (Int.mod_modEq xs Lt).symm⟩

/-- **Insertion coherence of `Int.chineseRemainderFinset`.**
Adding a new index `a` yields a canonical CRT solution congruent to the previous solution modulo
`s.lcm m` and congruent to `v a` modulo `m a`. -/
theorem chineseRemainderFinset_insert_modEq [DecidableEq ι] (a : ι) (s : Finset ι)
    (m : ι → ℕ) (hm : ∀ i ∈ insert a s, 0 < m i) (v : ι → ℤ)
    (hcompat : ∀ i ∈ insert a s, ∀ j ∈ insert a s, i ≠ j →
      v i ≡ v j [ZMOD (Nat.gcd (m i) (m j) : ℤ)]) :
    let hms : ∀ i ∈ s, 0 < m i := fun i hi ↦ hm i (Finset.mem_insert_of_mem hi)
    let hcs : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → v i ≡ v j [ZMOD (Nat.gcd (m i) (m j) : ℤ)] :=
      fun i hi j hj hij ↦
        hcompat i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj) hij
    (Int.chineseRemainderFinset (insert a s) m hm v hcompat).1 ≡
        (Int.chineseRemainderFinset s m hms v hcs).1 [ZMOD ((s.lcm m : ℕ) : ℤ)] ∧
      (Int.chineseRemainderFinset (insert a s) m hm v hcompat).1 ≡
        v a [ZMOD (m a : ℤ)] := by
  intro hms hcs
  refine ⟨(chineseRemainderFinset_eq_of_subset_modEq
      (Finset.subset_insert a s) m hm v hcompat).2, ?_⟩
  exact (Int.chineseRemainderFinset_spec (insert a s) m hm v hcompat).2.2 a
    (Finset.mem_insert_self a s)

/-- A compatible finite family of positive-modulus congruence classes has exactly `1` common
element in the canonical period window `Finset.Ico 0 (s.lcm fun i ↦ (c i).modulus)`. -/
theorem card_filter_finsetInter_covers_Ico_lcm (s : Finset ι) (c : ι → Int.CongruenceClass)
    (hm : ∀ i ∈ s, 0 < (c i).modulus)
    (hcompat : ∀ i ∈ s, ∀ j ∈ s, i ≠ j →
      (c i).residue ≡ (c j).residue [ZMOD (Nat.gcd (c i).modulus (c j).modulus : ℤ)]) :
    ((Finset.Ico (0 : ℤ) ((s.lcm fun i ↦ (c i).modulus : ℕ) : ℤ)).filter
        fun z ↦ ∀ i ∈ s, (c i).Covers z).card = 1 := by
  have hfilt : (Finset.Ico (0 : ℤ) ((s.lcm fun i ↦ (c i).modulus : ℕ) : ℤ)).filter
      (fun z ↦ ∀ i ∈ s, (c i).Covers z) =
      {(Int.chineseRemainderFinset s (fun i ↦ (c i).modulus) hm
        (fun i ↦ (c i).residue) hcompat).1} := by
    simpa only [Int.CongruenceClass.covers_iff] using
      chineseRemainderFinset_canonicalIco_lcm_simp s (fun i ↦ (c i).modulus) hm
        (fun i ↦ (c i).residue) hcompat
  rw [hfilt, Finset.card_singleton]

/-- An incompatible finite family of congruence classes has `0` common elements in
`Finset.Ico 0 (s.lcm fun i ↦ (c i).modulus)`. -/
theorem card_filter_finsetInter_covers_Ico_lcm_eq_zero (s : Finset ι)
    (c : ι → Int.CongruenceClass)
    (hincompat : ¬ ∀ i ∈ s, ∀ j ∈ s, i ≠ j →
      (c i).residue ≡ (c j).residue [ZMOD (Nat.gcd (c i).modulus (c j).modulus : ℤ)]) :
    ((Finset.Ico (0 : ℤ) ((s.lcm fun i ↦ (c i).modulus : ℕ) : ℤ)).filter
        fun z ↦ ∀ i ∈ s, (c i).Covers z).card = 0 := by
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro z _ hz
  exact hincompat ((finsetInter_covers_nonempty_iff_pairwise_modEq_gcd s c).mp
    ⟨z, (mem_finsetInter_covers_iff s c z).mpr hz⟩)

end CanonicalIcoCRT

/-! ### Section 3: Distributivity of `Nat.gcd` over `Finset.lcm` and Coprime Splitting -/

section GcdFinsetLcmSplitting

variable {ι : Type*}

/-- **Coprime-splitting distributivity of `Nat.gcd` over `Finset.lcm`.**
When `b₁` and `b₂` are coprime, `Nat.gcd (b₁ * b₂) (s.lcm f)` splits into the product of the two
distributed finset `lcm`s. -/
@[scoped simp, scoped grind =]
theorem gcdFinsetLcm_distributive_coprimeSplit_simp {b₁ b₂ : ℕ} (hcop : Nat.gcd b₁ b₂ = 1)
    (s : Finset ι) (f : ι → ℕ) :
    Nat.gcd (b₁ * b₂) (s.lcm f) =
      s.lcm (fun i ↦ Nat.gcd b₁ (f i)) * s.lcm (fun i ↦ Nat.gcd b₂ (f i)) := by
  rw [Nat.gcd_comm, Nat.Coprime.gcd_mul _ hcop, Nat.gcd_comm _ b₁, Nat.gcd_comm _ b₂,
    Nat.gcd_finset_lcm, Nat.gcd_finset_lcm]

/-- A natural number `b` is coprime to `s.lcm f` if and only if `b` is coprime to every `f i` for
`i ∈ s`. -/
theorem coprime_finsetLcm_left_iff (b : ℕ) (s : Finset ι) (f : ι → ℕ) :
    Nat.Coprime b (s.lcm f) ↔ ∀ i ∈ s, Nat.Coprime b (f i) := by
  simp only [Nat.Coprime]
  rw [Nat.gcd_finset_lcm]
  constructor
  · intro h i hi
    exact Nat.eq_one_of_dvd_one (h ▸ Finset.dvd_lcm hi)
  · intro h
    exact Nat.eq_one_of_dvd_one (Finset.lcm_dvd fun i hi ↦ by rw [h i hi])

/-- `s.lcm f` is coprime to `b` if and only if every `f i` (`i ∈ s`) is coprime to `b`. -/
theorem coprime_finsetLcm_right_iff (b : ℕ) (s : Finset ι) (f : ι → ℕ) :
    Nat.Coprime (s.lcm f) b ↔ ∀ i ∈ s, Nat.Coprime (f i) b := by
  simpa only [Nat.coprime_comm] using coprime_finsetLcm_left_iff b s f

/-- Elements whose values are coprime to `b` do not affect `Nat.gcd b ((s ∪ t).lcm f)`. -/
theorem gcd_finsetLcm_union_of_coprime_left [DecidableEq ι] (b : ℕ) (s t : Finset ι) (f : ι → ℕ)
    (hcop : ∀ i ∈ t, Nat.Coprime b (f i)) :
    Nat.gcd b ((s ∪ t).lcm f) = Nat.gcd b (s.lcm f) := by
  rw [Nat.gcd_finset_lcm, Finset.lcm_union, ← Nat.gcd_finset_lcm]
  have ht1 : t.lcm (fun i ↦ Nat.gcd b (f i)) = 1 := by
    rw [← Nat.gcd_finset_lcm]
    exact (coprime_finsetLcm_left_iff b t f).mpr hcop
  change Nat.lcm (Nat.gcd b (s.lcm f)) (t.lcm fun i ↦ Nat.gcd b (f i)) = Nat.gcd b (s.lcm f)
  rw [ht1, Nat.lcm_one_right]

/-- Only indices `i ∈ s` with `¬ Nat.Coprime b (f i)` contribute to `Nat.gcd b (s.lcm f)`. -/
theorem gcd_finsetLcm_filter_not_coprime (b : ℕ) (s : Finset ι) (f : ι → ℕ) :
    Nat.gcd b (s.lcm f) =
      Nat.gcd b ((s.filter fun i ↦ ¬ Nat.Coprime b (f i)).lcm f) := by
  classical
  have hunion : s = (s.filter fun i ↦ ¬ Nat.Coprime b (f i)) ∪
      (s.filter fun i ↦ Nat.Coprime b (f i)) := by
    ext i
    simp only [Finset.mem_union, Finset.mem_filter]
    exact ⟨fun hi ↦ if h : Nat.Coprime b (f i) then Or.inr ⟨hi, h⟩ else Or.inl ⟨hi, h⟩,
      fun h ↦ h.elim And.left And.left⟩
  conv_lhs => rw [hunion]
  exact gcd_finsetLcm_union_of_coprime_left b _ _ f fun i hi ↦ (Finset.mem_filter.mp hi).2

/-- If `f` takes pairwise coprime values on `s`, then `s.lcm f = ∏ i ∈ s, f i`. -/
theorem finsetLcm_eq_prod_of_pairwise_coprime (s : Finset ι) (f : ι → ℕ)
    (hpair : (s : Set ι).Pairwise fun i j ↦ Nat.Coprime (f i) (f j)) :
    s.lcm f = ∏ i ∈ s, f i := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s has ih =>
    rw [Finset.coe_insert, Set.pairwise_insert] at hpair
    rw [Finset.lcm_insert, Finset.prod_insert has]
    have hcop_a : Nat.Coprime (f a) (s.lcm f) :=
      (coprime_finsetLcm_left_iff (f a) s f).mpr fun i hi ↦
        (hpair.2 i hi (fun h ↦ has (h ▸ hi))).1
    change Nat.lcm (f a) (s.lcm f) = f a * ∏ i ∈ s, f i
    rw [hcop_a.lcm_eq_mul, ih hpair.1]

end GcdFinsetLcmSplitting

/-! ### Section 4: Periodic `lcm`-Window Counting and Quantitative Rational Density -/

section PeriodicWindowCounting

variable {ι : Type*}

/-- **Exact periodic window count.**
If `0 < c.modulus` and `c.modulus ∣ M`, then every half-open integer interval `[a, a + M)` of
length `M` contains exactly `M / c.modulus` integers covered by `c`. -/
theorem card_filter_covers_Ico_eq_of_dvd (c : Int.CongruenceClass) (a : ℤ) {M : ℕ}
    (hm : 0 < c.modulus) (hdvd : c.modulus ∣ M) :
    ((Finset.Ico a (a + (M : ℤ))).filter fun z ↦ c.Covers z).card = M / c.modulus := by
  let c' : Int.CongruenceClass := ⟨c.residue - a, c.modulus⟩
  have hcard' : (c'.coveredFinset M).card = M / c.modulus :=
    Int.CongruenceClass.card_coveredFinset (c := c') hm hdvd
  rw [← hcard']
  refine Finset.card_bij
    (fun z hz ↦ ⟨(z - a).toNat, by
      have hmem := (Finset.mem_filter.mp hz).1
      rw [Finset.mem_Ico] at hmem
      omega⟩)
    (fun z hz ↦ ?_)
    (fun z₁ hz₁ z₂ hz₂ hEq ↦ ?_)
    (fun x hx ↦ ?_)
  · rw [Int.CongruenceClass.mem_coveredFinset, Int.CongruenceClass.covers_iff]
    have ⟨hIco, hcov⟩ := Finset.mem_filter.mp hz
    rw [Finset.mem_Ico] at hIco
    rw [Int.CongruenceClass.covers_iff] at hcov
    have hsub : ((z - a).toNat : ℤ) = z - a := Int.toNat_of_nonneg (by omega)
    rw [hsub]
    exact hcov.sub_right a
  · have h1 := Finset.mem_Ico.mp (Finset.mem_filter.mp hz₁).1
    have h2 := Finset.mem_Ico.mp (Finset.mem_filter.mp hz₂).1
    have hval : (z₁ - a).toNat = (z₂ - a).toNat := congrArg Fin.val hEq
    omega
  · refine ⟨a + (x.1 : ℤ), Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, ?_⟩, ?_⟩
    · rw [Int.CongruenceClass.mem_coveredFinset, Int.CongruenceClass.covers_iff] at hx
      rw [Int.CongruenceClass.covers_iff]
      simpa [c', add_sub_cancel] using hx.add_left a
    · ext
      simp

/-- Exact count of elements covered by `c i` (`i ∈ s`) in any interval of length `k * s.lcm m`. -/
theorem card_filter_covers_Ico_mul_lcm (s : Finset ι) (c : ι → Int.CongruenceClass)
    {i : ι} (hi : i ∈ s) (hm : ∀ j ∈ s, 0 < (c j).modulus) (a : ℤ) (k : ℕ) :
    ((Finset.Ico a (a + ((k * s.lcm fun j ↦ (c j).modulus : ℕ) : ℤ))).filter
        fun z ↦ (c i).Covers z).card =
      k * ((s.lcm fun j ↦ (c j).modulus) / (c i).modulus) := by
  have hdvd_lcm : (c i).modulus ∣ s.lcm fun j ↦ (c j).modulus := Finset.dvd_lcm hi
  rw [card_filter_covers_Ico_eq_of_dvd (c i) a (hm i hi) (dvd_mul_of_dvd_right hdvd_lcm k),
    Nat.mul_div_assoc k hdvd_lcm]

/-- **Sharp window-count bounds for arbitrary length `N`.**
In any half-open integer interval `[a, a + N)`, a congruence class of positive modulus `m` covers
either `N / m` or `N / m + 1` integers. -/
theorem card_filter_covers_Ico_bounds (c : Int.CongruenceClass) (hm : 0 < c.modulus)
    (a : ℤ) (N : ℕ) :
    N / c.modulus ≤ ((Finset.Ico a (a + (N : ℤ))).filter fun z ↦ c.Covers z).card ∧
      ((Finset.Ico a (a + (N : ℤ))).filter fun z ↦ c.Covers z).card ≤ N / c.modulus + 1 := by
  set m := c.modulus
  set q := N / m
  set r := N % m
  have hN : q * m + r = N := by
    rw [Nat.mul_comm]
    exact Nat.div_add_mod N m
  have hr : r < m := Nat.mod_lt N hm
  have hle₁ : a ≤ a + ((q * m : ℕ) : ℤ) := by omega
  have hle₂ : a + ((q * m : ℕ) : ℤ) ≤ a + (N : ℤ) := by omega
  have hunion : Finset.Ico a (a + (N : ℤ)) =
      Finset.Ico a (a + ((q * m : ℕ) : ℤ)) ∪ Finset.Ico (a + ((q * m : ℕ) : ℤ)) (a + (N : ℤ)) :=
    (Finset.Ico_union_Ico_eq_Ico hle₁ hle₂).symm
  have hdisj : Disjoint (Finset.Ico a (a + ((q * m : ℕ) : ℤ)))
      (Finset.Ico (a + ((q * m : ℕ) : ℤ)) (a + (N : ℤ))) :=
    Finset.Ico_disjoint_Ico_consecutive a (a + ((q * m : ℕ) : ℤ)) (a + (N : ℤ))
  have hfilt : (Finset.Ico a (a + (N : ℤ))).filter (fun z ↦ c.Covers z) =
      (Finset.Ico a (a + ((q * m : ℕ) : ℤ))).filter (fun z ↦ c.Covers z) ∪
        (Finset.Ico (a + ((q * m : ℕ) : ℤ)) (a + (N : ℤ))).filter (fun z ↦ c.Covers z) := by
    rw [hunion, Finset.filter_union]
  have hcard_split : ((Finset.Ico a (a + (N : ℤ))).filter fun z ↦ c.Covers z).card =
      ((Finset.Ico a (a + ((q * m : ℕ) : ℤ))).filter fun z ↦ c.Covers z).card +
        ((Finset.Ico (a + ((q * m : ℕ) : ℤ)) (a + (N : ℤ))).filter fun z ↦ c.Covers z).card := by
    rw [hfilt, Finset.card_union_of_disjoint
      (hdisj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
  have hmain : ((Finset.Ico a (a + ((q * m : ℕ) : ℤ))).filter fun z ↦ c.Covers z).card = q := by
    rw [card_filter_covers_Ico_eq_of_dvd c a hm (dvd_mul_left m q), Nat.mul_div_cancel q hm]
  have hrem_le :
      ((Finset.Ico (a + ((q * m : ℕ) : ℤ)) (a + (N : ℤ))).filter fun z ↦ c.Covers z).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro z₁ hz₁ z₂ hz₂
    have ⟨hI₁, hc₁⟩ := Finset.mem_filter.mp hz₁
    have ⟨hI₂, hc₂⟩ := Finset.mem_filter.mp hz₂
    rw [Finset.mem_Ico] at hI₁ hI₂
    rw [Int.CongruenceClass.covers_iff] at hc₁ hc₂
    obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.mp (hc₁.trans hc₂.symm)
    have hdiff_lt : z₂ - z₁ < (m : ℤ) := by omega
    have hdiff_gt : -(m : ℤ) < z₂ - z₁ := by omega
    have hk0 : k = 0 := by nlinarith
    subst hk0
    omega
  omega

/-- **Quantitative rational density error bound for a single congruence class.**
For `0 < c.modulus` and `0 < N`, the empirical density in `[a, a + N)` differs from `1 / c.modulus`
by strictly less than `1 / N`. -/
theorem rationalDensity_covers_Ico_err_lt (c : Int.CongruenceClass) (hm : 0 < c.modulus)
    (a : ℤ) {N : ℕ} (hN : 0 < N) :
    |(((Finset.Ico a (a + (N : ℤ))).filter fun z ↦ c.Covers z).card : ℚ) / (N : ℚ) -
      (1 : ℚ) / (c.modulus : ℚ)| < (1 : ℚ) / (N : ℚ) := by
  set m := c.modulus
  set k := ((Finset.Ico a (a + (N : ℤ))).filter fun z ↦ c.Covers z).card
  have hmQ : (0 : ℚ) < (m : ℚ) := Nat.cast_pos.mpr hm
  have hNQ : (0 : ℚ) < (N : ℚ) := Nat.cast_pos.mpr hN
  by_cases hdvd : m ∣ N
  · have hk : k = N / m := card_filter_covers_Ico_eq_of_dvd c a hm hdvd
    have hrat : (k : ℚ) / (N : ℚ) = (1 : ℚ) / (m : ℚ) := by
      rw [hk]; exact rat_div_lcm_eq_inv hm hN hdvd
    rw [hrat, sub_self, abs_zero]
    positivity
  · have hrem_pos : 0 < N % m := Nat.pos_of_ne_zero fun h0 ↦ hdvd (Nat.dvd_of_mod_eq_zero h0)
    have hrem_lt : N % m < m := Nat.mod_lt N hm
    have hdiv_mod : (N / m) * m + N % m = N := by
      rw [Nat.mul_comm]
      exact Nat.div_add_mod N m
    have ⟨hk_lo, hk_hi⟩ := card_filter_covers_Ico_bounds c hm a N
    have hlow_nat : N < (k + 1) * m := by nlinarith
    have hhi_nat : k * m < N + m := by nlinarith
    have hlowQ : (N : ℚ) < ((k : ℚ) + 1) * (m : ℚ) := by exact_mod_cast hlow_nat
    have hhiQ : (k : ℚ) * (m : ℚ) < (N : ℚ) + (m : ℚ) := by exact_mod_cast hhi_nat
    have hnum_lt : |(k : ℚ) * (m : ℚ) - (N : ℚ)| < (m : ℚ) :=
      abs_lt.mpr ⟨by linarith, by linarith⟩
    have hrew : (k : ℚ) / (N : ℚ) - (1 : ℚ) / (m : ℚ) =
        ((k : ℚ) * (m : ℚ) - (N : ℚ)) / ((N : ℚ) * (m : ℚ)) := by
      field_simp [hmQ.ne', hNQ.ne']
    rw [hrew, abs_div, abs_of_pos (mul_pos hNQ hmQ)]
    rw [div_lt_div_iff₀ (mul_pos hNQ hmQ) hNQ]
    nlinarith

/-- Subadditivity of covered counts in any `lcm`-length window `[a, a + L)`. -/
theorem card_filter_biUnion_covers_Ico_lcm_le (s : Finset ι) (c : ι → Int.CongruenceClass)
    (hm : ∀ i ∈ s, 0 < (c i).modulus) (a : ℤ) :
    ((Finset.Ico a (a + ((s.lcm fun i ↦ (c i).modulus : ℕ) : ℤ))).filter
        fun z ↦ ∃ i ∈ s, (c i).Covers z).card ≤
      ∑ i ∈ s, (s.lcm fun j ↦ (c j).modulus) / (c i).modulus := by
  set L := s.lcm fun i ↦ (c i).modulus
  rw [finset_Ico_filter_biUnion_eq]
  refine Finset.card_biUnion_le.trans (le_of_eq ?_)
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  exact card_filter_covers_Ico_eq_of_dvd (c i) a (hm i hi)
    (Finset.dvd_lcm (f := fun j ↦ (c j).modulus) hi)

/-- Equality holds in the `lcm`-window union count if and only if the congruence classes in `s` are
pairwise disjoint. -/
theorem card_filter_biUnion_covers_Ico_lcm_eq_iff_pairwise_disjoint (s : Finset ι)
    (c : ι → Int.CongruenceClass) (hm : ∀ i ∈ s, 0 < (c i).modulus) (a : ℤ) :
    ((Finset.Ico a (a + ((s.lcm fun i ↦ (c i).modulus : ℕ) : ℤ))).filter
        fun z ↦ ∃ i ∈ s, (c i).Covers z).card =
      ∑ i ∈ s, (s.lcm fun j ↦ (c j).modulus) / (c i).modulus ↔
      (s : Set ι).Pairwise fun i j ↦
        Disjoint {z : ℤ | (c i).Covers z} {z : ℤ | (c j).Covers z} := by
  set L := s.lcm fun i ↦ (c i).modulus
  have hL : 0 < L := Int.finset_lcm_pos hm
  let F : ι → Finset ℤ := fun i ↦ (Finset.Ico a (a + (L : ℤ))).filter fun z ↦ (c i).Covers z
  have hsum : (∑ i ∈ s, (F i).card) = ∑ i ∈ s, L / (c i).modulus :=
    Finset.sum_congr rfl fun i hi ↦
      card_filter_covers_Ico_eq_of_dvd (c i) a (hm i hi)
        (Finset.dvd_lcm (f := fun j ↦ (c j).modulus) hi)
  rw [finset_Ico_filter_biUnion_eq, ← hsum, finset_card_biUnion_eq_sum_iff]
  constructor
  · intro hpair i hi j hj hij
    rw [Set.disjoint_left]
    intro z hzi hzj
    have hmem : a + (z - a) % (L : ℤ) ∈ Finset.Ico a (a + (L : ℤ)) :=
      shifted_residue_mem_Ico hL
    have hi_mem : a + (z - a) % (L : ℤ) ∈ F i :=
      Finset.mem_filter.mpr ⟨hmem, (shifted_residue_covers_iff
        (Finset.dvd_lcm (f := fun k ↦ (c k).modulus) hi) a z).mpr hzi⟩
    have hj_mem : a + (z - a) % (L : ℤ) ∈ F j :=
      Finset.mem_filter.mpr ⟨hmem, (shifted_residue_covers_iff
        (Finset.dvd_lcm (f := fun k ↦ (c k).modulus) hj) a z).mpr hzj⟩
    exact Finset.disjoint_left.mp (hpair hi hj hij) hi_mem hj_mem
  · intro hpair i hi j hj hij
    rw [Finset.disjoint_left]
    intro z hzi hzj
    exact Set.disjoint_left.mp (hpair hi hj hij) (Finset.mem_filter.mp hzi).2
      (Finset.mem_filter.mp hzj).2

/-- The empirical rational density of a finite union of congruence classes over any `lcm`-length
window `[a, a + L)` is at most `∑ i ∈ s, 1 / m_i`. -/
theorem lcmWindow_density_le_reciprocalModulusSum (s : Finset ι) (c : ι → Int.CongruenceClass)
    (hm : ∀ i ∈ s, 0 < (c i).modulus) (a : ℤ) :
    (((Finset.Ico a (a + ((s.lcm fun i ↦ (c i).modulus : ℕ) : ℤ))).filter
        fun z ↦ ∃ i ∈ s, (c i).Covers z).card : ℚ) /
      ((s.lcm fun i ↦ (c i).modulus : ℕ) : ℚ) ≤
      ∑ i ∈ s, (1 : ℚ) / ((c i).modulus : ℚ) := by
  set L := s.lcm fun i ↦ (c i).modulus
  have hL : 0 < L := Int.finset_lcm_pos hm
  have hLQ : (0 : ℚ) < (L : ℚ) := Nat.cast_pos.mpr hL
  have hcard : (((Finset.Ico a (a + (L : ℤ))).filter
      fun z ↦ ∃ i ∈ s, (c i).Covers z).card : ℚ) ≤
      ∑ i ∈ s, ((L / (c i).modulus : ℕ) : ℚ) := by
    exact_mod_cast card_filter_biUnion_covers_Ico_lcm_le s c hm a
  have hdiv : (∑ i ∈ s, ((L / (c i).modulus : ℕ) : ℚ)) / (L : ℚ) =
      ∑ i ∈ s, (1 : ℚ) / ((c i).modulus : ℚ) := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun i hi ↦
      rat_div_lcm_eq_inv (hm i hi) hL (Finset.dvd_lcm (f := fun j ↦ (c j).modulus) hi)
  rw [← hdiv]
  exact div_le_div_of_nonneg_right hcard hLQ.le

/-- The empirical rational density over any `lcm`-length window equals `∑ i ∈ s, 1 / m_i` if and
only if the congruence classes in `s` are pairwise disjoint. -/
theorem lcmWindow_density_eq_reciprocalModulusSum_iff (s : Finset ι)
    (c : ι → Int.CongruenceClass) (hm : ∀ i ∈ s, 0 < (c i).modulus) (a : ℤ) :
    (((Finset.Ico a (a + ((s.lcm fun i ↦ (c i).modulus : ℕ) : ℤ))).filter
        fun z ↦ ∃ i ∈ s, (c i).Covers z).card : ℚ) /
      ((s.lcm fun i ↦ (c i).modulus : ℕ) : ℚ) =
      ∑ i ∈ s, (1 : ℚ) / ((c i).modulus : ℚ) ↔
      (s : Set ι).Pairwise fun i j ↦
        Disjoint {z : ℤ | (c i).Covers z} {z : ℤ | (c j).Covers z} := by
  set L := s.lcm fun i ↦ (c i).modulus
  have hL : 0 < L := Int.finset_lcm_pos hm
  have hLQ : (L : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hL.ne'
  have hdiv : (∑ i ∈ s, ((L / (c i).modulus : ℕ) : ℚ)) / (L : ℚ) =
      ∑ i ∈ s, (1 : ℚ) / ((c i).modulus : ℚ) := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun i hi ↦
      rat_div_lcm_eq_inv (hm i hi) hL (Finset.dvd_lcm (f := fun j ↦ (c j).modulus) hi)
  rw [← hdiv, div_left_inj₀ hLQ, ← Nat.cast_sum, Nat.cast_inj]
  exact card_filter_biUnion_covers_Ico_lcm_eq_iff_pairwise_disjoint s c hm a

/-- **Quantitative rational density error bound for a pairwise disjoint union.**
For a nonempty pairwise disjoint family of positive-modulus congruence classes and any `N > 0`, the
empirical density in `[a, a + N)` differs from `∑ i ∈ s, 1 / m_i` by strictly less than
`s.card / N`. -/
theorem disjointUnion_rationalDensity_Ico_err_lt (s : Finset ι) (hs : s.Nonempty)
    (c : ι → Int.CongruenceClass) (hm : ∀ i ∈ s, 0 < (c i).modulus)
    (hdisj : (s : Set ι).Pairwise fun i j ↦
      Disjoint {z : ℤ | (c i).Covers z} {z : ℤ | (c j).Covers z})
    (a : ℤ) {N : ℕ} (hN : 0 < N) :
    |(((Finset.Ico a (a + (N : ℤ))).filter
        fun z ↦ ∃ i ∈ s, (c i).Covers z).card : ℚ) / (N : ℚ) -
      ∑ i ∈ s, (1 : ℚ) / ((c i).modulus : ℚ)| < (s.card : ℚ) / (N : ℚ) := by
  let F : ι → Finset ℤ := fun i ↦ (Finset.Ico a (a + (N : ℤ))).filter fun z ↦ (c i).Covers z
  have hpairF : (s : Set ι).Pairwise fun i j ↦ Disjoint (F i) (F j) := by
    intro i hi j hj hij
    rw [Finset.disjoint_left]
    intro z hzi hzj
    exact Set.disjoint_left.mp (hdisj hi hj hij) (Finset.mem_filter.mp hzi).2
      (Finset.mem_filter.mp hzj).2
  have hcard : ((Finset.Ico a (a + (N : ℤ))).filter
      fun z ↦ ∃ i ∈ s, (c i).Covers z).card = ∑ i ∈ s, (F i).card := by
    rw [finset_Ico_filter_biUnion_eq]
    exact (finset_card_biUnion_eq_sum_iff s F).mpr hpairF
  rw [hcard, Nat.cast_sum, Finset.sum_div, ← Finset.sum_sub_distrib]
  have htri : |∑ i ∈ s, (((F i).card : ℚ) / (N : ℚ) - (1 : ℚ) / ((c i).modulus : ℚ))| ≤
      ∑ i ∈ s, |((F i).card : ℚ) / (N : ℚ) - (1 : ℚ) / ((c i).modulus : ℚ)| :=
    Finset.abs_sum_le_sum_abs _ s
  have hsum_lt : (∑ i ∈ s, |((F i).card : ℚ) / (N : ℚ) - (1 : ℚ) / ((c i).modulus : ℚ)|) <
      ∑ _i ∈ s, (1 : ℚ) / (N : ℚ) :=
    Finset.sum_lt_sum_of_nonempty hs fun i hi ↦ rationalDensity_covers_Ico_err_lt (c i)
      (hm i hi) a hN
  have hrhs : (∑ _i ∈ s, (1 : ℚ) / (N : ℚ)) = (s.card : ℚ) / (N : ℚ) := by
    rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]
  linarith

/-- Periodicity of coverage for a finite positive-modulus family: covering all of `ℤ` is equivalent
to covering any single `lcm`-length half-open window `[a, a + L)`. -/
theorem coversAllInt_finset_iff_covers_Ico_lcm (s : Finset ι) (c : ι → Int.CongruenceClass)
    (hm : ∀ i ∈ s, 0 < (c i).modulus) (a : ℤ) :
    (∀ z : ℤ, ∃ i ∈ s, (c i).Covers z) ↔
      ∀ z ∈ Finset.Ico a (a + ((s.lcm fun i ↦ (c i).modulus : ℕ) : ℤ)),
        ∃ i ∈ s, (c i).Covers z := by
  set L := s.lcm fun i ↦ (c i).modulus
  have hL : 0 < L := Int.finset_lcm_pos hm
  refine ⟨fun h z _ ↦ h z, fun h z ↦ ?_⟩
  obtain ⟨i, hi, hcov⟩ := h (a + (z - a) % (L : ℤ)) (shifted_residue_mem_Ico hL)
  exact ⟨i, hi,
    (shifted_residue_covers_iff (Finset.dvd_lcm (f := fun k ↦ (c k).modulus) hi) a z).mp hcov⟩

/-- If a finite positive-modulus family covers any `lcm`-length window `[a, a + L)`, then the sum
of reciprocal moduli is at least `1`. -/
theorem coveringSystem_reciprocalModulusSum_ge_one_of_covers_Ico_lcm (s : Finset ι)
    (c : ι → Int.CongruenceClass) (hm : ∀ i ∈ s, 0 < (c i).modulus) (a : ℤ)
    (hcov : ∀ z ∈ Finset.Ico a (a + ((s.lcm fun i ↦ (c i).modulus : ℕ) : ℤ)),
      ∃ i ∈ s, (c i).Covers z) :
    1 ≤ ∑ i ∈ s, (1 : ℚ) / ((c i).modulus : ℚ) := by
  set L := s.lcm fun i ↦ (c i).modulus
  have hL : 0 < L := Int.finset_lcm_pos hm
  have hfilt : (Finset.Ico a (a + (L : ℤ))).filter (fun z ↦ ∃ i ∈ s, (c i).Covers z) =
      Finset.Ico a (a + (L : ℤ)) := Finset.filter_true_of_mem hcov
  have hdens := lcmWindow_density_le_reciprocalModulusSum s c hm a
  rw [hfilt, Int.card_Ico] at hdens
  have htoNat : (a + (L : ℤ) - a).toNat = L := by omega
  rw [htoNat, div_self (Nat.cast_ne_zero.mpr hL.ne')] at hdens
  exact hdens

/-- **Harmonic density lower bound for covering systems of `ℤ`.**
Every finite covering family of positive-modulus congruence classes satisfies
`1 ≤ ∑ i ∈ s, 1 / m_i`. -/
theorem coveringSystem_reciprocalModulusSum_ge_one (s : Finset ι) (c : ι → Int.CongruenceClass)
    (hm : ∀ i ∈ s, 0 < (c i).modulus) (hcov : ∀ z : ℤ, ∃ i ∈ s, (c i).Covers z) :
    1 ≤ ∑ i ∈ s, (1 : ℚ) / ((c i).modulus : ℚ) :=
  coveringSystem_reciprocalModulusSum_ge_one_of_covers_Ico_lcm s c hm 0 fun z _ ↦ hcov z

end PeriodicWindowCounting

/-! ### Section 5: Exact Density `= 1` Criterion and Crittenden–Vanden Eynden Bridges -/

section ExactCoverAndCVEBridge

variable {ι : Type*}

/-- **Exact-density characterization of disjoint covering systems.**
A finite covering family of positive-modulus congruence classes is pairwise disjoint if and only if
the sum of the reciprocals of its moduli equals `1`. -/
theorem disjointArithProgCover_lcmDensity_exact_one (s : Finset ι) (c : ι → Int.CongruenceClass)
    (hm : ∀ i ∈ s, 0 < (c i).modulus) (hcov : ∀ z : ℤ, ∃ i ∈ s, (c i).Covers z) :
    (s : Set ι).Pairwise (fun i j ↦
        Disjoint {z : ℤ | (c i).Covers z} {z : ℤ | (c j).Covers z}) ↔
      ∑ i ∈ s, (1 : ℚ) / ((c i).modulus : ℚ) = 1 := by
  set L := s.lcm fun i ↦ (c i).modulus
  have hL : 0 < L := Int.finset_lcm_pos hm
  have hfilt : (Finset.Ico (0 : ℤ) (0 + (L : ℤ))).filter (fun z ↦ ∃ i ∈ s, (c i).Covers z) =
      Finset.Ico (0 : ℤ) (0 + (L : ℤ)) := Finset.filter_true_of_mem fun z _ ↦ hcov z
  have hiff := lcmWindow_density_eq_reciprocalModulusSum_iff s c hm 0
  rw [hfilt, Int.card_Ico] at hiff
  have htoNat : (0 + (L : ℤ) - 0).toNat = L := by omega
  rw [htoNat, div_self (Nat.cast_ne_zero.mpr hL.ne')] at hiff
  exact hiff.symm.trans eq_comm

/-- **List-level exact-density equivalence.**
A list covering system `S : List Int.CongruenceClass` is a disjoint covering system if and only if
the sum of reciprocals of its moduli equals `1`. -/
theorem listCoveringSystem_sum_inv_moduli_eq_one_iff_pairwise_disjoint
    {S : List Int.CongruenceClass} (hS : Int.CongruenceClass.IsCoveringSystem S) :
    ((Int.CongruenceClass.moduli S).map fun m : ℕ ↦ (1 : ℚ) / (m : ℚ)).sum = 1 ↔
      Int.CongruenceClass.IsDisjointCoveringSystem S := by
  have ⟨hpos, hcov⟩ := (Int.CongruenceClass.isCoveringSystem_iff S).mp hS
  rw [Int.CongruenceClass.coversAllInt_iff] at hcov
  let c : Fin S.length → Int.CongruenceClass := fun i ↦ S.get i
  have hm : ∀ i ∈ (Finset.univ : Finset (Fin S.length)), 0 < (c i).modulus :=
    fun i _ ↦ hpos (S.get i) (List.get_mem S i)
  have hcov' : ∀ z : ℤ, ∃ i ∈ (Finset.univ : Finset (Fin S.length)), (c i).Covers z :=
    fun z ↦ by obtain ⟨i, hi⟩ := hcov z; exact ⟨i, Finset.mem_univ i, hi⟩
  have hsum : ((Int.CongruenceClass.moduli S).map fun m : ℕ ↦ (1 : ℚ) / (m : ℚ)).sum =
      ∑ i ∈ (Finset.univ : Finset (Fin S.length)), (1 : ℚ) / ((c i).modulus : ℚ) := by
    rw [Int.CongruenceClass.moduli_def, List.map_map, ← List.sum_ofFn]
    have hofFn : List.ofFn (fun i : Fin S.length ↦ (1 : ℚ) / ((c i).modulus : ℚ)) =
        S.map ((fun m : ℕ ↦ (1 : ℚ) / (m : ℚ)) ∘ Int.CongruenceClass.modulus) := by
      refine List.ext_get (by simp) fun n h1 h2 ↦ ?_
      simp [c]
    rw [hofFn]
  rw [hsum, ← disjointArithProgCover_lcmDensity_exact_one Finset.univ c hm hcov',
    Int.CongruenceClass.isDisjointCoveringSystem_iff, Int.CongruenceClass.coversUniquelyInt_iff]
  constructor
  · intro hpair
    refine ⟨hpos, fun z ↦ ?_⟩
    obtain ⟨i, hi⟩ := hcov z
    refine ⟨i, hi, fun j hj ↦ ?_⟩
    by_contra hji
    exact Set.disjoint_left.mp (hpair (Finset.mem_univ j) (Finset.mem_univ i) hji) hj hi
  · rintro ⟨_, huniq⟩ i _ j _ hij
    rw [Set.disjoint_left]
    intro z hzi hzj
    obtain ⟨k, _, hk⟩ := huniq z
    exact hij ((hk i hzi).trans (hk j hzj).symm)

/-- **Crittenden–Vanden Eynden finite-prefix bridge for `Finset` congruence families.**
If `s` is a finite family of congruence classes covering every integer in `[1, 2 ^ s.card]`, then
it covers all of `ℤ`. -/
theorem coversAllInt_finset_of_covers_Icc_two_pow (s : Finset ι) (c : ι → Int.CongruenceClass)
    (hcov : ∀ z : ℤ, 1 ≤ z → z ≤ (2 ^ s.card : ℤ) → ∃ i ∈ s, (c i).Covers z) :
    ∀ z : ℤ, ∃ i ∈ s, (c i).Covers z := by
  classical
  let 𝒜 : Finset (Set ℤ) := s.image fun i ↦ {z : ℤ | (c i).Covers z}
  have hcard : 𝒜.card ≤ s.card := Finset.card_image_le
  have hAP : ∀ A ∈ 𝒜, Int.IsArithProg A := by
    intro A hA
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hA
    exact (c i).isArithProg_setOf_covers
  have hcov' : ∀ z : ℤ, 1 ≤ z → z ≤ (2 ^ s.card : ℤ) → ∃ A ∈ 𝒜, z ∈ A := by
    intro z hz1 hz2
    obtain ⟨i, hi, hc⟩ := hcov z hz1 hz2
    exact ⟨{w : ℤ | (c i).Covers w}, Finset.mem_image_of_mem _ hi, hc⟩
  intro z
  obtain ⟨A, hA, hzA⟩ := Int.crittenden_vanden_eynden_finset hcard hAP hcov' z
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hA
  exact ⟨i, hi, hzA⟩

/-- Harmonic density lower bound from finite-prefix coverage of `[1, 2 ^ s.card]`. -/
theorem coveringSystem_reciprocalModulusSum_ge_one_of_covers_Icc_two_pow (s : Finset ι)
    (c : ι → Int.CongruenceClass) (hm : ∀ i ∈ s, 0 < (c i).modulus)
    (hcov : ∀ z : ℤ, 1 ≤ z → z ≤ (2 ^ s.card : ℤ) → ∃ i ∈ s, (c i).Covers z) :
    1 ≤ ∑ i ∈ s, (1 : ℚ) / ((c i).modulus : ℚ) :=
  coveringSystem_reciprocalModulusSum_ge_one s c hm
    (coversAllInt_finset_of_covers_Icc_two_pow s c hcov)

/-- Exact-density pairwise-disjointness criterion from finite-prefix coverage of `[1, 2 ^ s.card]`.
-/
theorem disjointArithProgCover_lcmDensity_exact_one_of_covers_Icc_two_pow (s : Finset ι)
    (c : ι → Int.CongruenceClass) (hm : ∀ i ∈ s, 0 < (c i).modulus)
    (hcov : ∀ z : ℤ, 1 ≤ z → z ≤ (2 ^ s.card : ℤ) → ∃ i ∈ s, (c i).Covers z) :
    (s : Set ι).Pairwise (fun i j ↦
        Disjoint {z : ℤ | (c i).Covers z} {z : ℤ | (c j).Covers z}) ↔
      ∑ i ∈ s, (1 : ℚ) / ((c i).modulus : ℚ) = 1 :=
  disjointArithProgCover_lcmDensity_exact_one s c hm
    (coversAllInt_finset_of_covers_Icc_two_pow s c hcov)

end ExactCoverAndCVEBridge

/-! ### Section 6: Concrete Positive and Negative Sharpness Witnesses -/

section Witnesses

/-- Erdős's classical five-class distinct-modulus covering system of `ℤ`:
`{0 (mod 2), 0 (mod 3), 1 (mod 4), 5 (mod 6), 7 (mod 12)}`. -/
def erdosCoveringMod12 : Fin 5 → Int.CongruenceClass
  | ⟨0, _⟩ => ⟨0, 2⟩
  | ⟨1, _⟩ => ⟨0, 3⟩
  | ⟨2, _⟩ => ⟨1, 4⟩
  | ⟨3, _⟩ => ⟨5, 6⟩
  | ⟨4, _⟩ => ⟨7, 12⟩

/-- Definitional unfolding of `erdosCoveringMod12`. -/
lemma erdosCoveringMod12_def :
    erdosCoveringMod12 = fun i : Fin 5 ↦ match i with
      | ⟨0, _⟩ => ⟨0, 2⟩
      | ⟨1, _⟩ => ⟨0, 3⟩
      | ⟨2, _⟩ => ⟨1, 4⟩
      | ⟨3, _⟩ => ⟨5, 6⟩
      | ⟨4, _⟩ => ⟨7, 12⟩ := by rfl

/-- The `0`-th class of Erdős's mod-`12` covering system is `0 (mod 2)`. -/
@[simp, grind =] lemma erdosCoveringMod12_zero : erdosCoveringMod12 0 = ⟨0, 2⟩ := by rfl

/-- The `1`-st class of Erdős's mod-`12` covering system is `0 (mod 3)`. -/
@[simp, grind =] lemma erdosCoveringMod12_one : erdosCoveringMod12 1 = ⟨0, 3⟩ := by rfl

/-- The `2`-nd class of Erdős's mod-`12` covering system is `1 (mod 4)`. -/
@[simp, grind =] lemma erdosCoveringMod12_two : erdosCoveringMod12 2 = ⟨1, 4⟩ := by rfl

/-- The `3`-rd class of Erdős's mod-`12` covering system is `5 (mod 6)`. -/
@[simp, grind =] lemma erdosCoveringMod12_three : erdosCoveringMod12 3 = ⟨5, 6⟩ := by rfl

/-- The `4`-th class of Erdős's mod-`12` covering system is `7 (mod 12)`. -/
@[simp, grind =] lemma erdosCoveringMod12_four : erdosCoveringMod12 4 = ⟨7, 12⟩ := by rfl

private lemma erdosCoveringMod12_mod_pos :
    ∀ i ∈ (Finset.univ : Finset (Fin 5)), 0 < (erdosCoveringMod12 i).modulus := by
  intro i _
  fin_cases i <;> decide

private lemma erdosCoveringMod12_lcm :
    ((Finset.univ : Finset (Fin 5)).lcm fun i ↦ (erdosCoveringMod12 i).modulus) = 12 := by
  decide

private lemma erdosCoveringMod12_coversAll :
    ∀ z : ℤ, ∃ i ∈ (Finset.univ : Finset (Fin 5)), (erdosCoveringMod12 i).Covers z := by
  rw [coversAllInt_finset_iff_covers_Ico_lcm Finset.univ erdosCoveringMod12
    erdosCoveringMod12_mod_pos 0, erdosCoveringMod12_lcm]
  intro z hz
  rw [Finset.mem_Ico] at hz
  have h1 : 0 ≤ z := hz.1
  have h2 : z < 12 := by omega
  interval_cases z
  · exact ⟨0, Finset.mem_univ _, by decide⟩
  · exact ⟨2, Finset.mem_univ _, by decide⟩
  · exact ⟨0, Finset.mem_univ _, by decide⟩
  · exact ⟨1, Finset.mem_univ _, by decide⟩
  · exact ⟨0, Finset.mem_univ _, by decide⟩
  · exact ⟨2, Finset.mem_univ _, by decide⟩
  · exact ⟨0, Finset.mem_univ _, by decide⟩
  · exact ⟨4, Finset.mem_univ _, by decide⟩
  · exact ⟨0, Finset.mem_univ _, by decide⟩
  · exact ⟨1, Finset.mem_univ _, by decide⟩
  · exact ⟨0, Finset.mem_univ _, by decide⟩
  · exact ⟨3, Finset.mem_univ _, by decide⟩

/-- **Erdős mod-12 covering system and CRT intersection witness.**
Verifies simultaneously that Erdős's five-class family
`{0 (mod 2), 0 (mod 3), 1 (mod 4), 5 (mod 6), 7 (mod 12)}`:
1. has `lcm = 12` and covers every integer in `ℤ`,
2. has reciprocal modulus sum `4 / 3 > 1` and is therefore not pairwise disjoint,
3. has compatible CRT intersection `0 (mod 2) ∩ 0 (mod 3) = {0 + 6 * t | t ∈ ℤ}` anchored at
   `Int.chineseRemainderFinset ... = 0` with `lcm = 6`, and
4. has empty (non-arithmetic-progression) intersection `0 (mod 2) ∩ 1 (mod 4) = ∅`. -/
private theorem erdosCoveringMod12_finsetCRT_witness :
    let s := (Finset.univ : Finset (Fin 5))
    let c := erdosCoveringMod12
    let s01 : Finset (Fin 5) := {0, 1}
    let s02 : Finset (Fin 5) := {0, 2}
    (s.lcm fun i ↦ (c i).modulus) = 12 ∧
      (∀ z : ℤ, ∃ i ∈ s, (c i).Covers z) ∧
      (∑ i ∈ s, (1 : ℚ) / ((c i).modulus : ℚ)) = 4 / 3 ∧
      ¬ (s : Set (Fin 5)).Pairwise (fun i j ↦
        Disjoint {z : ℤ | (c i).Covers z} {z : ℤ | (c j).Covers z}) ∧
      (∃ hm01 : ∀ i ∈ s01, 0 < (c i).modulus,
        ∃ hcompat01 : ∀ i ∈ s01, ∀ j ∈ s01, i ≠ j →
          (c i).residue ≡ (c j).residue [ZMOD (Nat.gcd (c i).modulus (c j).modulus : ℤ)],
          (s01.lcm fun i ↦ (c i).modulus) = 6 ∧
            (Int.chineseRemainderFinset s01 (fun i ↦ (c i).modulus) hm01
              (fun i ↦ (c i).residue) hcompat01).1 = 0 ∧
            (⋂ i ∈ s01, {z : ℤ | (c i).Covers z}) = {z : ℤ | ∃ t : ℤ, z = 0 + 6 * t}) ∧
      ((⋂ i ∈ s02, {z : ℤ | (c i).Covers z}) = ∅ ∧
        ¬ Int.IsArithProg (⋂ i ∈ s02, {z : ℤ | (c i).Covers z})) := by
  intro s c s01 s02
  have hsum : (∑ i ∈ s, (1 : ℚ) / ((c i).modulus : ℚ)) = 4 / 3 := by
    simp only [s, c, Fin.sum_univ_five, erdosCoveringMod12_zero, erdosCoveringMod12_one,
      erdosCoveringMod12_two, erdosCoveringMod12_three, erdosCoveringMod12_four]
    norm_num
  have hnot_disj : ¬ (s : Set (Fin 5)).Pairwise (fun i j ↦
      Disjoint {z : ℤ | (c i).Covers z} {z : ℤ | (c j).Covers z}) := by
    rw [disjointArithProgCover_lcmDensity_exact_one s c erdosCoveringMod12_mod_pos
      erdosCoveringMod12_coversAll, hsum]
    norm_num
  have hm01 : ∀ i ∈ s01, 0 < (c i).modulus := fun i _ ↦
    erdosCoveringMod12_mod_pos i (Finset.mem_univ i)
  have hcompat01 : ∀ i ∈ s01, ∀ j ∈ s01, i ≠ j →
      (c i).residue ≡ (c j).residue [ZMOD (Nat.gcd (c i).modulus (c j).modulus : ℤ)] := by
    intro i hi j hj hij
    simp only [s01, Finset.mem_insert, Finset.mem_singleton] at hi hj
    rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
    · exact (hij rfl).elim
    · decide
    · decide
    · exact (hij rfl).elim
  have hlcm01 : (s01.lcm fun i ↦ (c i).modulus) = 6 := by decide
  have hcrt01 : (Int.chineseRemainderFinset s01 (fun i ↦ (c i).modulus) hm01
      (fun i ↦ (c i).residue) hcompat01).1 = 0 := by
    symm
    refine Int.eq_chineseRemainderFinset hm01 hcompat01 (le_refl 0) (by rw [hlcm01]; omega) ?_
    intro i hi
    simp only [s01, Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl <;> decide
  have hinter01 : (⋂ i ∈ s01, {z : ℤ | (c i).Covers z}) = {z : ℤ | ∃ t : ℤ, z = 0 + 6 * t} := by
    rw [finsetInter_covers_eq_arithProg_chineseRemainderFinset s01 c hm01 hcompat01,
      hcrt01, hlcm01]
    norm_num
  have hinter02 : (⋂ i ∈ s02, {z : ℤ | (c i).Covers z}) = ∅ := by
    ext z
    simp only [mem_finsetInter_covers_iff, Set.mem_empty_iff_false, iff_false]
    intro hz
    have h0 : (c 0).Covers z := hz 0 (by simp [s02])
    have h2 : (c 2).Covers z := hz 2 (by simp [s02])
    rw [Int.CongruenceClass.covers_iff] at h0 h2
    simp only [c, erdosCoveringMod12_zero, erdosCoveringMod12_two, Int.ModEq] at h0 h2
    omega
  refine ⟨erdosCoveringMod12_lcm, erdosCoveringMod12_coversAll, hsum, hnot_disj,
    ⟨hm01, hcompat01, hlcm01, hcrt01, hinter01⟩,
    hinter02, by rw [hinter02]; exact Int.not_isArithProg_empty⟩

/-- **Disjoint covering witness at modulus `4`.**
The exact covering system `{0 (mod 2), 1 (mod 4), 3 (mod 4)}` has `lcm = 4`, covers all `ℤ`, is
pairwise disjoint, and achieves exact reciprocal modulus sum `1`. -/
private theorem disjointMod4_lcmDensity_witness :
    let c : Fin 3 → Int.CongruenceClass := fun i ↦ match i with
      | ⟨0, _⟩ => ⟨0, 2⟩
      | ⟨1, _⟩ => ⟨1, 4⟩
      | ⟨2, _⟩ => ⟨3, 4⟩
    ((Finset.univ : Finset (Fin 3)).lcm fun i ↦ (c i).modulus) = 4 ∧
      (∀ z : ℤ, ∃ i ∈ (Finset.univ : Finset (Fin 3)), (c i).Covers z) ∧
      ((Finset.univ : Finset (Fin 3)) : Set (Fin 3)).Pairwise (fun i j ↦
        Disjoint {z : ℤ | (c i).Covers z} {z : ℤ | (c j).Covers z}) ∧
      (∑ i ∈ (Finset.univ : Finset (Fin 3)), (1 : ℚ) / ((c i).modulus : ℚ)) = 1 := by
  intro c
  have hm : ∀ i ∈ (Finset.univ : Finset (Fin 3)), 0 < (c i).modulus := by
    intro i _; fin_cases i <;> decide
  have hlcm : ((Finset.univ : Finset (Fin 3)).lcm fun i ↦ (c i).modulus) = 4 := by decide
  have hcov : ∀ z : ℤ, ∃ i ∈ (Finset.univ : Finset (Fin 3)), (c i).Covers z := by
    rw [coversAllInt_finset_iff_covers_Ico_lcm Finset.univ c hm 0, hlcm]
    intro z hz
    rw [Finset.mem_Ico] at hz
    have h1 : 0 ≤ z := hz.1
    have h2 : z < 4 := by omega
    interval_cases z
    · exact ⟨0, Finset.mem_univ _, by decide⟩
    · exact ⟨1, Finset.mem_univ _, by decide⟩
    · exact ⟨0, Finset.mem_univ _, by decide⟩
    · exact ⟨2, Finset.mem_univ _, by decide⟩
  have hsum : (∑ i ∈ (Finset.univ : Finset (Fin 3)), (1 : ℚ) / ((c i).modulus : ℚ)) = 1 := by
    simp only [Fin.sum_univ_three, c]
    norm_num
  have hpair := (disjointArithProgCover_lcmDensity_exact_one Finset.univ c hm hcov).mpr hsum
  exact ⟨hlcm, hcov, hpair, hsum⟩

/-- **Non-covering negative sharpness witness (`sum = 5/6 < 1`).**
The family `{0 (mod 2), 0 (mod 3)}` has `lcm = 6`, reciprocal modulus sum `5 / 6 < 1`, fails to
cover `ℤ` (missing `1`), and covers only `8` integers in `[0, 12)`
(empirical density `2 / 3 < 5 / 6`). -/
private theorem nonCoveringMod12_density_lt_one_witness :
    let c : Fin 2 → Int.CongruenceClass := fun i ↦ match i with
      | ⟨0, _⟩ => ⟨0, 2⟩
      | ⟨1, _⟩ => ⟨0, 3⟩
    ((Finset.univ : Finset (Fin 2)).lcm fun i ↦ (c i).modulus) = 6 ∧
      (∑ i ∈ (Finset.univ : Finset (Fin 2)), (1 : ℚ) / ((c i).modulus : ℚ)) = 5 / 6 ∧
      (∑ i ∈ (Finset.univ : Finset (Fin 2)), (1 : ℚ) / ((c i).modulus : ℚ)) < 1 ∧
      ¬ (∀ z : ℤ, ∃ i ∈ (Finset.univ : Finset (Fin 2)), (c i).Covers z) ∧
      ((Finset.Ico (0 : ℤ) 12).filter
        fun z ↦ ∃ i ∈ (Finset.univ : Finset (Fin 2)), (c i).Covers z).card = 8 := by
  intro c
  have hlcm : ((Finset.univ : Finset (Fin 2)).lcm fun i ↦ (c i).modulus) = 6 := by decide
  have hsum : (∑ i ∈ (Finset.univ : Finset (Fin 2)), (1 : ℚ) / ((c i).modulus : ℚ)) = 5 / 6 := by
    simp only [Fin.sum_univ_two, c]
    norm_num
  have hnot_cov : ¬ (∀ z : ℤ, ∃ i ∈ (Finset.univ : Finset (Fin 2)), (c i).Covers z) := by
    intro h
    obtain ⟨i, _, hi⟩ := h 1
    fin_cases i <;> revert hi <;> decide
  have hcard12 : ((Finset.Ico (0 : ℤ) 12).filter
      fun z ↦ ∃ i ∈ (Finset.univ : Finset (Fin 2)), (c i).Covers z).card = 8 := by decide
  exact ⟨hlcm, hsum, by rw [hsum]; norm_num, hnot_cov, hcard12⟩

end Witnesses

end PaperLib.Data.Int
