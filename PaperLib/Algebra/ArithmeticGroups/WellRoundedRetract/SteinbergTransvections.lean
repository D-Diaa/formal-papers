module

public import Mathlib.GroupTheory.Abelianization.Defs
public import Mathlib.GroupTheory.Finiteness
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.RepresentationTheory.Homological.GroupCohomology.LowDegree
public import Mathlib.RepresentationTheory.Homological.GroupHomology.LowDegree
public import PaperLib.GroupTheory.FarrellCohomology.SmallGroupHomology

import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.RingTheory.Finiteness.Finsupp
import Mathlib.RingTheory.Noetherian.Basic

/-!
# Elementary Transvections, Steinberg Perfectness, and Low-Degree Group Homology Finiteness

Self-contained development of elementary transvection generation for `SL(n, ℤ)` in all dimensions
`n : ℕ`, Steinberg commutator perfectness for `n ≥ 3`, and integral homology and cohomology
finiteness for finite groups in all degrees and for finitely generated groups in degrees `q ≤ 1`.

## Main declarations

* Elementary transvections and finite generation of `SL(n, ℤ)`:
  `slTransvection`, `slTransvection_coe`, `slTransvection_zero`, `slTransvection_mul`,
  `slTransvection_inv`, `slTransvection_zpow`, `unitTransvectionFinset`,
  `mem_unitTransvectionFinset`, `closure_unitTransvections_eq_top`, `fg_specialLinearGroup_int`.
* Steinberg commutator relations and perfectness (`n ≥ 3`):
  `steinberg_commutator_slTransvection`, `steinberg_commutator_slTransvection_one`,
  `commutator_sl_eq_top`, `subsingleton_abelianization_sl`, `h1TrivialIntLinearEquiv`,
  `card_groupHomology_one_eq_card_abelianization`, `subsingleton_groupHomology_one_sl`,
  `subsingleton_groupCohomology_one_sl`.
* Integral homology and cohomology finiteness for finite and finitely generated groups:
  `integralGroupCohomology`, `integralGroupCohomology_eq`,
  `module_finite_of_injective_noetherian`, `module_finite_homology_of_finite_X`,
  `module_finite_of_exact_noetherian`, `module_finite_groupHomology_of_finite_commRing`,
  `module_finite_groupHomology_of_finite`, `module_finite_groupCohomology_of_finite_commRing`,
  `module_finite_groupCohomology_of_finite`, `module_finite_integralGroupCohomology_of_finite`,
  `module_finite_groupHomology_of_fg`, `module_finite_groupCohomology_of_fg`,
  `module_finite_groupHomology_sl_low_degree`, `module_finite_groupCohomology_sl_low_degree`,
  `module_finite_integralGroupCohomology_sl_low_degree`.
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory ShortComplex Rep Representation Matrix
open scoped MatrixGroups commutatorElement

namespace Algebra.ArithmeticGroups.SteinbergTransvections

/-! ### Section 1: Elementary Transvections, Finite Generation of `SL(n, ℤ)`, and Perfectness -/

section TransvectionsAndFG

/-- Elementary transvection `I + c E_{i,j}` in `SL(n, ℤ)` for distinct indices `i ≠ j`. -/
def slTransvection {n : ℕ} (i j : Fin n) (hij : i ≠ j) (c : ℤ) : SL(n, ℤ) :=
  Matrix.SpecialLinearGroup.transvection hij c

/-- Underlying matrix of `slTransvection i j hij c` is `Matrix.transvection i j c`. -/
@[scoped simp]
theorem slTransvection_coe {n : ℕ} (i j : Fin n) (hij : i ≠ j) (c : ℤ) :
    (slTransvection i j hij c : Matrix (Fin n) (Fin n) ℤ) = Matrix.transvection i j c := by
  rfl

/-- Trivial parameter `c = 0` gives the identity matrix in `SL(n, ℤ)`. -/
@[scoped simp]
theorem slTransvection_zero {n : ℕ} (i j : Fin n) (hij : i ≠ j) :
    slTransvection i j hij 0 = 1 := by
  exact Matrix.SpecialLinearGroup.transvection_coeff_zero hij

/-- One-parameter additivity of elementary transvections in `SL(n, ℤ)`. -/
theorem slTransvection_mul {n : ℕ} (i j : Fin n) (hij : i ≠ j) (c d : ℤ) :
    slTransvection i j hij c * slTransvection i j hij d = slTransvection i j hij (c + d) := by
  exact (Matrix.SpecialLinearGroup.transvection_add hij c d).symm

/-- Group inverse of an elementary transvection negates its off-diagonal entry. -/
@[scoped simp]
theorem slTransvection_inv {n : ℕ} (i j : Fin n) (hij : i ≠ j) (c : ℤ) :
    (slTransvection i j hij c)⁻¹ = slTransvection i j hij (-c) := by
  exact Matrix.SpecialLinearGroup.transvection_inv hij c

/-- Integer powers of a unit transvection recover arbitrary integer transvections. -/
theorem slTransvection_zpow {n : ℕ} (i j : Fin n) (hij : i ≠ j) (c : ℤ) :
    (slTransvection i j hij 1) ^ c = slTransvection i j hij c := by
  induction c using Int.induction_on with
  | zero =>
    rw [zpow_zero, slTransvection_zero]
  | succ m ih =>
    rw [zpow_add_one, ih, slTransvection_mul]
  | pred m ih =>
    rw [zpow_sub_one, ih, slTransvection_inv, slTransvection_mul, sub_eq_add_neg]

/-- Finite generating set of unit elementary transvections `I + E_{i,j}` (`i ≠ j`) in `SL(n, ℤ)`. -/
def unitTransvectionFinset (n : ℕ) : Finset SL(n, ℤ) :=
  Finset.univ.biUnion fun i : Fin n ↦
    Finset.univ.biUnion fun j : Fin n ↦
      if hij : i ≠ j then {slTransvection i j hij 1} else ∅

/-- Membership characterization for `unitTransvectionFinset n`. -/
@[scoped simp]
theorem mem_unitTransvectionFinset {n : ℕ} {x : SL(n, ℤ)} :
    x ∈ unitTransvectionFinset n ↔ ∃ (i j : Fin n) (hij : i ≠ j), x = slTransvection i j hij 1 := by
  simp only [unitTransvectionFinset, Finset.mem_biUnion, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i, j, h⟩
    by_cases hij : i ≠ j
    · rw [dite_eq_left_of_eq_true (eq_true hij)] at h
      exact ⟨i, j, hij, Finset.mem_singleton.1 h⟩
    · rw [dite_eq_right_of_eq_false (eq_false hij)] at h
      exact False.elim (Finset.notMem_empty x h)
  · rintro ⟨i, j, hij, rfl⟩
    exact ⟨i, j, by simp [hij]⟩

/-- Every unit elementary transvection belongs to `unitTransvectionFinset n`. -/
theorem slTransvection_one_mem_unitTransvectionFinset {n : ℕ} (i j : Fin n) (hij : i ≠ j) :
    slTransvection i j hij 1 ∈ unitTransvectionFinset n := by
  exact mem_unitTransvectionFinset.2 ⟨i, j, hij, rfl⟩

/-- Every integer transvection lies in `Subgroup.closure (unitTransvectionFinset n)`. -/
theorem slTransvection_mem_closure_unitTransvections {n : ℕ} (i j : Fin n) (hij : i ≠ j) (c : ℤ) :
    slTransvection i j hij c ∈ Subgroup.closure (unitTransvectionFinset n : Set SL(n, ℤ)) := by
  rw [← slTransvection_zpow]
  refine Subgroup.zpow_mem _ ?_ c
  exact Subgroup.subset_closure (slTransvection_one_mem_unitTransvectionFinset i j hij)

private lemma natAbs_emod_lt_of_ne_zero (a b : ℤ) (hb : b ≠ 0) :
    (a % b).natAbs < b.natAbs := by
  have h0 : 0 ≤ a % b := Int.emod_nonneg a hb
  have hlt : a % b < |b| := by
    rw [← Int.emod_abs]
    exact Int.emod_lt_of_pos a (abs_pos.2 hb)
  rw [← Int.natCast_natAbs] at hlt
  have hcast : ((a % b).natAbs : ℤ) = a % b := Int.natAbs_of_nonneg h0
  omega

private lemma slTransvection_mul_apply_same {n : ℕ} (i j : Fin n) (hij : i ≠ j) (c : ℤ)
    (M : SL(n, ℤ)) (col : Fin n) :
    (slTransvection i j hij c * M) i col = M i col + c * M j col := by
  exact Matrix.transvection_mul_apply_same i j col c M.1

private lemma slTransvection_mul_apply_of_ne {n : ℕ} (i j : Fin n) (hij : i ≠ j) (c : ℤ)
    (M : SL(n, ℤ)) (row col : Fin n) (hrow : row ≠ i) :
    (slTransvection i j hij c * M) row col = M row col := by
  exact Matrix.transvection_mul_apply_of_ne i j row col hrow c M.1

private def slRowSwap {n : ℕ} (i j : Fin n) (hij : i ≠ j) : SL(n, ℤ) :=
  slTransvection i j hij (-1) * slTransvection j i hij.symm 1 * slTransvection i j hij (-1)

private lemma slRowSwap_mem_closure {n : ℕ} (i j : Fin n) (hij : i ≠ j) :
    slRowSwap i j hij ∈ Subgroup.closure (unitTransvectionFinset n : Set SL(n, ℤ)) := by
  refine Subgroup.mul_mem _ (Subgroup.mul_mem _ ?_ ?_) ?_
  · exact slTransvection_mem_closure_unitTransvections _ _ _ _
  · exact slTransvection_mem_closure_unitTransvections _ _ _ _
  · exact slTransvection_mem_closure_unitTransvections _ _ _ _

private lemma slRowSwap_mul_apply_fst {n : ℕ} (i j : Fin n) (hij : i ≠ j)
    (M : SL(n, ℤ)) (col : Fin n) :
    (slRowSwap i j hij * M) i col = - M j col := by
  unfold slRowSwap
  rw [mul_assoc, mul_assoc]
  rw [slTransvection_mul_apply_same _ _ hij (-1)]
  rw [slTransvection_mul_apply_of_ne _ _ hij.symm 1 _ _ _ hij]
  rw [slTransvection_mul_apply_same _ _ hij.symm 1]
  rw [slTransvection_mul_apply_same _ _ hij (-1)]
  rw [slTransvection_mul_apply_of_ne _ _ hij (-1) M _ _ hij.symm]
  ring

private lemma slRowSwap_mul_apply_snd {n : ℕ} (i j : Fin n) (hij : i ≠ j)
    (M : SL(n, ℤ)) (col : Fin n) :
    (slRowSwap i j hij * M) j col = M i col := by
  unfold slRowSwap
  rw [mul_assoc, mul_assoc]
  rw [slTransvection_mul_apply_of_ne _ _ hij (-1) _ _ _ hij.symm]
  rw [slTransvection_mul_apply_same _ _ hij.symm 1]
  rw [slTransvection_mul_apply_of_ne _ _ hij (-1) M _ _ hij.symm]
  rw [slTransvection_mul_apply_same _ _ hij (-1)]
  ring

private lemma slRowSwap_mul_apply_other {n : ℕ} (i j : Fin n) (hij : i ≠ j)
    (M : SL(n, ℤ)) (r col : Fin n) (hr1 : r ≠ i) (hr2 : r ≠ j) :
    (slRowSwap i j hij * M) r col = M r col := by
  unfold slRowSwap
  rw [mul_assoc, mul_assoc]
  rw [slTransvection_mul_apply_of_ne _ _ hij (-1) _ _ _ hr1]
  rw [slTransvection_mul_apply_of_ne _ _ hij.symm 1 _ _ _ hr2]
  exact slTransvection_mul_apply_of_ne _ _ hij (-1) M _ _ hr1

private lemma exists_clear_last_col_entry_aux {n : ℕ} (k : Fin n) :
    ∀ (m : ℕ) (B : SL(n + 1, ℤ)), (B (Fin.castSucc k) (Fin.last n)).natAbs = m →
      ∃ P ∈ Subgroup.closure (unitTransvectionFinset (n + 1) : Set SL(n + 1, ℤ)),
        (P * B) (Fin.castSucc k) (Fin.last n) = 0 ∧
          ∀ (r : Fin (n + 1)), r ≠ Fin.castSucc k → r ≠ Fin.last n →
            ∀ j : Fin (n + 1), (P * B) r j = B r j := by
  intro m
  refine Nat.strongRecOn m fun m ih B hm ↦ ?_
  let H := Subgroup.closure (unitTransvectionFinset (n + 1) : Set SL(n + 1, ℤ))
  have hkl : Fin.castSucc k ≠ Fin.last n := Fin.castSucc_ne_last k
  let a : ℤ := B (Fin.castSucc k) (Fin.last n)
  let b : ℤ := B (Fin.last n) (Fin.last n)
  by_cases ha : a = 0
  · refine ⟨1, Subgroup.one_mem H, by simpa [a] using ha, fun r _ _ j ↦ by simp⟩
  · by_cases hb : b = 0
    · refine ⟨slRowSwap (Fin.castSucc k) (Fin.last n) hkl, slRowSwap_mem_closure _ _ hkl, ?_, ?_⟩
      · rw [slRowSwap_mul_apply_fst, show B (Fin.last n) (Fin.last n) = 0 from hb, neg_zero]
      · intro r hr1 hr2 j
        exact slRowSwap_mul_apply_other _ _ hkl B r j hr1 hr2
    · by_cases hle : b.natAbs ≤ a.natAbs
      · let E := slTransvection (Fin.castSucc k) (Fin.last n) hkl (-(a / b))
        have hE : E ∈ H := slTransvection_mem_closure_unitTransvections _ _ _ _
        have hentry : (E * B) (Fin.castSucc k) (Fin.last n) = a % b := by
          rw [slTransvection_mul_apply_same _ _ hkl (-(a / b)) B (Fin.last n)]
          have hdiv := Int.mul_ediv_add_emod a b
          change a + -(a / b) * b = a % b
          linarith
        have hlt : ((E * B) (Fin.castSucc k) (Fin.last n)).natAbs < m := by
          rw [hentry, ← hm]
          exact lt_of_lt_of_le (natAbs_emod_lt_of_ne_zero a b hb) hle
        obtain ⟨P', hP', hzero, hrows⟩ := ih _ hlt (E * B) rfl
        refine ⟨P' * E, Subgroup.mul_mem H hP' hE, by rwa [mul_assoc], fun r hr1 hr2 j ↦ ?_⟩
        rw [mul_assoc, hrows r hr1 hr2 j]
        exact slTransvection_mul_apply_of_ne _ _ hkl _ B r j hr1
      · let E₁ := slTransvection (Fin.last n) (Fin.castSucc k) hkl.symm (-(b / a))
        let W := slRowSwap (Fin.castSucc k) (Fin.last n) hkl
        have hWE : W * E₁ ∈ H := Subgroup.mul_mem H (slRowSwap_mem_closure _ _ hkl)
          (slTransvection_mem_closure_unitTransvections _ _ _ _)
        have hentry : ((W * E₁) * B) (Fin.castSucc k) (Fin.last n) = -(b % a) := by
          rw [mul_assoc, slRowSwap_mul_apply_fst]
          rw [slTransvection_mul_apply_same _ _ hkl.symm (-(b / a)) B (Fin.last n)]
          have hdiv := Int.mul_ediv_add_emod b a
          change -(b + -(b / a) * a) = -(b % a)
          linarith
        have hlt : (((W * E₁) * B) (Fin.castSucc k) (Fin.last n)).natAbs < m := by
          rw [hentry, Int.natAbs_neg, ← hm]
          exact natAbs_emod_lt_of_ne_zero b a ha
        obtain ⟨P', hP', hzero, hrows⟩ := ih _ hlt ((W * E₁) * B) rfl
        refine ⟨P' * (W * E₁), Subgroup.mul_mem H hP' hWE, by rwa [mul_assoc], fun r hr1 hr2 j ↦ ?_⟩
        rw [mul_assoc, hrows r hr1 hr2 j, mul_assoc]
        rw [slRowSwap_mul_apply_other _ _ hkl (E₁ * B) r j hr1 hr2]
        exact slTransvection_mul_apply_of_ne _ _ hkl.symm _ B r j hr2

private lemma exists_clear_all_last_col {n : ℕ} (A : SL(n + 1, ℤ)) :
    ∃ P ∈ Subgroup.closure (unitTransvectionFinset (n + 1) : Set SL(n + 1, ℤ)),
      ∀ k : Fin n, (P * A) (Fin.castSucc k) (Fin.last n) = 0 := by
  suffices ∀ m : ℕ, m ≤ n →
      ∃ P ∈ Subgroup.closure (unitTransvectionFinset (n + 1) : Set SL(n + 1, ℤ)),
        ∀ (k : Fin n), k.1 < m → (P * A) (Fin.castSucc k) (Fin.last n) = 0 by
    obtain ⟨P, hP, hzero⟩ := this n le_rfl
    exact ⟨P, hP, fun k ↦ hzero k k.2⟩
  intro m hm
  induction m with
  | zero =>
    exact ⟨1, Subgroup.one_mem _, fun k hk ↦ by omega⟩
  | succ m ih =>
    obtain ⟨P₀, hP₀, hzero₀⟩ := ih (Nat.le_of_succ_le hm)
    let km : Fin n := ⟨m, hm⟩
    obtain ⟨P₁, hP₁, hzero₁, hrows₁⟩ := exists_clear_last_col_entry_aux km _ (P₀ * A) rfl
    refine ⟨P₁ * P₀, Subgroup.mul_mem _ hP₁ hP₀, fun k hk ↦ ?_⟩
    rw [mul_assoc]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hlt | heq
    · have hne1 : Fin.castSucc k ≠ Fin.castSucc km := by
        intro h
        have hval : k.1 = m := congrArg Fin.val (Fin.castSucc_inj.1 h)
        omega
      rw [hrows₁ (Fin.castSucc k) hne1 (Fin.castSucc_ne_last k) (Fin.last n)]
      exact hzero₀ k hlt
    · rwa [show k = km from Fin.ext heq]

private lemma det_eq_last_mul_submatrix {n : ℕ} (B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ)
    (hcol : ∀ k : Fin n, B (Fin.castSucc k) (Fin.last n) = 0) :
    B.det = B (Fin.last n) (Fin.last n) * (B.submatrix Fin.castSucc Fin.castSucc).det := by
  rw [Matrix.det_succ_column B (Fin.last n), Finset.sum_eq_single (Fin.last n)]
  · have hsign : (-1 : ℤ) ^ ((Fin.last n : ℕ) + (Fin.last n : ℕ)) = 1 :=
      Even.neg_one_pow ⟨n, by simp⟩
    rw [hsign, one_mul, Fin.succAbove_last]
  · intro i _ hne
    obtain ⟨k, rfl⟩ := Fin.eq_castSucc_of_ne_last hne
    rw [hcol k, mul_zero, zero_mul]
  · intro hmem
    exact False.elim (hmem (Finset.mem_univ _))

private def slBlockMatrix {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ :=
  Matrix.of fun i j ↦
    if hi : i = Fin.last n then
      if j = Fin.last n then 1 else 0
    else if hj : j = Fin.last n then 0
    else M (i.castPred hi) (j.castPred hj)

private lemma slBlockMatrix_last_last {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) :
    slBlockMatrix M (Fin.last n) (Fin.last n) = 1 := by
  simp [slBlockMatrix]

private lemma slBlockMatrix_last_castSucc {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) (j : Fin n) :
    slBlockMatrix M (Fin.last n) (Fin.castSucc j) = 0 := by
  simp [slBlockMatrix, Fin.castSucc_ne_last]

private lemma slBlockMatrix_castSucc_last {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) (i : Fin n) :
    slBlockMatrix M (Fin.castSucc i) (Fin.last n) = 0 := by
  simp [slBlockMatrix, Fin.castSucc_ne_last]

private lemma slBlockMatrix_castSucc_castSucc {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ)
    (i j : Fin n) :
    slBlockMatrix M (Fin.castSucc i) (Fin.castSucc j) = M i j := by
  simp [slBlockMatrix, Fin.castSucc_ne_last]

private def slBlockEmbed (n : ℕ) : SL(n, ℤ) →* SL(n + 1, ℤ) where
  toFun g :=
    ⟨slBlockMatrix g.1, by
      rw [det_eq_last_mul_submatrix _ (slBlockMatrix_castSucc_last g.1)]
      have hsub : (slBlockMatrix g.1).submatrix Fin.castSucc Fin.castSucc = g.1 := by
        ext i j
        exact slBlockMatrix_castSucc_castSucc g.1 i j
      rw [slBlockMatrix_last_last, hsub, one_mul, g.2]⟩
  map_one' := by
    ext i j
    change slBlockMatrix 1 i j = (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ) i j
    rcases Fin.eq_castSucc_or_eq_last i with ⟨i', rfl⟩ | rfl
    · rcases Fin.eq_castSucc_or_eq_last j with ⟨j', rfl⟩ | rfl
      · simp [slBlockMatrix_castSucc_castSucc, Matrix.one_apply, Fin.castSucc_inj]
      · simp [slBlockMatrix_castSucc_last, Fin.castSucc_ne_last]
    · rcases Fin.eq_castSucc_or_eq_last j with ⟨j', rfl⟩ | rfl
      · simp [slBlockMatrix_last_castSucc, (Fin.castSucc_ne_last j').symm]
      · simp [slBlockMatrix_last_last]
  map_mul' g₁ g₂ := by
    ext i j
    change slBlockMatrix (g₁.1 * g₂.1) i j = ∑ r : Fin (n + 1),
      slBlockMatrix g₁.1 i r * slBlockMatrix g₂.1 r j
    rw [Fin.sum_univ_castSucc]
    rcases Fin.eq_castSucc_or_eq_last i with ⟨i', rfl⟩ | rfl
    · rcases Fin.eq_castSucc_or_eq_last j with ⟨j', rfl⟩ | rfl
      · simp [slBlockMatrix_castSucc_castSucc, slBlockMatrix_castSucc_last, Matrix.mul_apply]
      · simp [slBlockMatrix_castSucc_last, slBlockMatrix_last_last]
    · rcases Fin.eq_castSucc_or_eq_last j with ⟨j', rfl⟩ | rfl
      · simp [slBlockMatrix_last_castSucc, slBlockMatrix_last_last]
      · simp [slBlockMatrix_last_castSucc, slBlockMatrix_last_last]

private lemma slBlockEmbed_transvection {n : ℕ} (i j : Fin n) (hij : i ≠ j) (c : ℤ) :
    slBlockEmbed n (slTransvection i j hij c) =
      slTransvection (Fin.castSucc i) (Fin.castSucc j) (Fin.castSucc_inj.not.2 hij) c := by
  ext r s
  change slBlockMatrix (Matrix.transvection i j c) r s =
    Matrix.transvection (Fin.castSucc i) (Fin.castSucc j) c r s
  rcases Fin.eq_castSucc_or_eq_last r with ⟨r', rfl⟩ | rfl
  · rcases Fin.eq_castSucc_or_eq_last s with ⟨s', rfl⟩ | rfl
    · simp [slBlockMatrix_castSucc_castSucc, Matrix.transvection, Matrix.single, Matrix.one_apply,
        Fin.castSucc_inj]
    · simp [slBlockMatrix_castSucc_last, Matrix.transvection, Matrix.single, Fin.castSucc_ne_last]
  · rcases Fin.eq_castSucc_or_eq_last s with ⟨s', rfl⟩ | rfl
    · simp [slBlockMatrix_last_castSucc, Matrix.transvection, Matrix.single,
        (Fin.castSucc_ne_last s').symm]
    · simp [slBlockMatrix_last_last, Matrix.transvection, Matrix.single]

/-- Every `SL(n, ℤ)` is generated by its finite set of unit elementary transvections `I + E_{i,j}`
(`i ≠ j`), for all `n : ℕ`. -/
theorem closure_unitTransvections_eq_top (n : ℕ) :
    Subgroup.closure (unitTransvectionFinset n : Set SL(n, ℤ)) = ⊤ := by
  induction n with
  | zero =>
    rw [Subgroup.eq_top_iff']
    intro g
    rw [Subsingleton.elim g 1]
    exact Subgroup.one_mem _
  | succ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [Subgroup.eq_top_iff']
      intro (g : SL(1, ℤ))
      rw [Subsingleton.elim g 1]
      exact Subgroup.one_mem _
    · rw [Subgroup.eq_top_iff']
      intro A
      let H := Subgroup.closure (unitTransvectionFinset (n + 1) : Set SL(n + 1, ℤ))
      obtain ⟨P₁, hP₁, hcol₁⟩ := exists_clear_all_last_col A
      let B₁ := P₁ * A
      have hdet₁ := det_eq_last_mul_submatrix B₁.1 hcol₁
      rw [B₁.2] at hdet₁
      have hunit : B₁ (Fin.last n) (Fin.last n) = 1 ∨ B₁ (Fin.last n) (Fin.last n) = -1 :=
        (Int.eq_one_or_neg_one_of_mul_eq_one' hdet₁.symm).imp And.left And.left
      have hexistsB₂ : ∃ P₂ ∈ H,
          (∀ k : Fin n, (P₂ * A) (Fin.castSucc k) (Fin.last n) = 0) ∧
            (P₂ * A) (Fin.last n) (Fin.last n) = 1 := by
        rcases hunit with hpos | hneg
        · exact ⟨P₁, hP₁, hcol₁, hpos⟩
        · let i₀ : Fin n := ⟨0, hn⟩
          have hi₀ : Fin.castSucc i₀ ≠ Fin.last n := Fin.castSucc_ne_last i₀
          let W := slRowSwap (Fin.castSucc i₀) (Fin.last n) hi₀
          have hW : W ∈ H := slRowSwap_mem_closure _ _ hi₀
          refine ⟨(W * W) * P₁, Subgroup.mul_mem H (Subgroup.mul_mem H hW hW) hP₁, ?_, ?_⟩
          · intro k
            rw [mul_assoc, mul_assoc]
            by_cases hk : k = i₀
            · subst hk
              rw [slRowSwap_mul_apply_fst, slRowSwap_mul_apply_snd, hcol₁ i₀, neg_zero]
            · have hne : Fin.castSucc k ≠ Fin.castSucc i₀ := Fin.castSucc_inj.not.2 hk
              rw [slRowSwap_mul_apply_other _ _ hi₀ _ _ _ hne (Fin.castSucc_ne_last k)]
              rw [slRowSwap_mul_apply_other _ _ hi₀ _ _ _ hne (Fin.castSucc_ne_last k)]
              exact hcol₁ k
          · rw [mul_assoc, mul_assoc, slRowSwap_mul_apply_snd, slRowSwap_mul_apply_fst]
            change - B₁ (Fin.last n) (Fin.last n) = 1
            rw [hneg, neg_neg]
      obtain ⟨P₂, hP₂, hcol₂, hlast₂⟩ := hexistsB₂
      let B₂ := P₂ * A
      have hdetC : (B₂.1.submatrix Fin.castSucc Fin.castSucc).det = 1 := by
        have h := det_eq_last_mul_submatrix B₂.1 hcol₂
        rw [B₂.2, hlast₂, one_mul] at h
        exact h.symm
      let C : SL(n, ℤ) := ⟨B₂.1.submatrix Fin.castSucc Fin.castSucc, hdetC⟩
      have hEmbedMem : ∀ g : SL(n, ℤ), slBlockEmbed n g ∈ H := by
        intro g
        have hg : g ∈ Subgroup.closure (unitTransvectionFinset n : Set SL(n, ℤ)) := by
          rw [ih]
          exact Subgroup.mem_top g
        refine Subgroup.closure_induction ?_
          (by
            rw [map_one]
            exact Subgroup.one_mem H)
          (fun _ _ _ _ hx hy ↦ by
            rw [map_mul]
            exact Subgroup.mul_mem H hx hy)
          (fun _ _ hx ↦ by
            rw [map_inv]
            exact Subgroup.inv_mem H hx) hg
        intro x hx
        rcases mem_unitTransvectionFinset.1 hx with ⟨i, j, hij, rfl⟩
        rw [slBlockEmbed_transvection]
        exact slTransvection_mem_closure_unitTransvections _ _ _ _
      have hCmem : (slBlockEmbed n C)⁻¹ ∈ H := Subgroup.inv_mem H (hEmbedMem C)
      let U := (slBlockEmbed n C)⁻¹ * B₂
      have hU_top : ∀ (i : Fin n) (j : Fin (n + 1)),
          U (Fin.castSucc i) j = (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ) (Fin.castSucc i) j := by
        intro i j
        have hCB : U (Fin.castSucc i) j = (slBlockMatrix C⁻¹.1 * B₂.1) (Fin.castSucc i) j := by
          change ((slBlockEmbed n C)⁻¹ * B₂).1 (Fin.castSucc i) j = _
          rw [← map_inv]
          rfl
        rw [hCB, Matrix.mul_apply, Fin.sum_univ_castSucc, slBlockMatrix_castSucc_last,
          zero_mul, add_zero]
        rcases Fin.eq_castSucc_or_eq_last j with ⟨j', rfl⟩ | rfl
        · have hsum1 : ∑ x : Fin n,
              slBlockMatrix C⁻¹.1 (Fin.castSucc i) (Fin.castSucc x) *
                B₂.1 (Fin.castSucc x) (Fin.castSucc j') = (C⁻¹ * C).1 i j' := by
            simp only [slBlockMatrix_castSucc_castSucc, SpecialLinearGroup.coe_mul,
              Matrix.mul_apply]
            rfl
          rw [hsum1, inv_mul_cancel]
          simp [Matrix.one_apply, Fin.castSucc_inj]
        · have hsum0 : ∑ x : Fin n,
              slBlockMatrix C⁻¹.1 (Fin.castSucc i) (Fin.castSucc x) *
                B₂.1 (Fin.castSucc x) (Fin.last n) = 0 :=
            Finset.sum_eq_zero fun x _ ↦ by rw [hcol₂ x, mul_zero]
          rw [hsum0]
          simp [Fin.castSucc_ne_last]
      have hU_last : U (Fin.last n) (Fin.last n) = 1 := by
        have hCB : U (Fin.last n) (Fin.last n) =
            (slBlockMatrix C⁻¹.1 * B₂.1) (Fin.last n) (Fin.last n) := by
          change ((slBlockEmbed n C)⁻¹ * B₂).1 (Fin.last n) (Fin.last n) = _
          rw [← map_inv]
          rfl
        rw [hCB, Matrix.mul_apply, Fin.sum_univ_castSucc]
        have h0 : ∑ x : Fin n, slBlockMatrix C⁻¹.1 (Fin.last n) (Fin.castSucc x) *
            B₂.1 (Fin.castSucc x) (Fin.last n) = 0 :=
          Finset.sum_eq_zero fun x _ ↦ by rw [hcol₂ x, mul_zero]
        rw [h0, zero_add, slBlockMatrix_last_last, one_mul]
        exact hlast₂
      have hClearRow : ∀ m : ℕ, m ≤ n →
          ∃ Q ∈ H,
            (∀ (i : Fin n) (j : Fin (n + 1)),
              (Q * U) (Fin.castSucc i) j =
                (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ) (Fin.castSucc i) j) ∧
            (Q * U) (Fin.last n) (Fin.last n) = 1 ∧
            (∀ k : Fin n, k.1 < m → (Q * U) (Fin.last n) (Fin.castSucc k) = 0) := by
        intro m hm
        induction m with
        | zero =>
          exact ⟨1, Subgroup.one_mem H, fun i j ↦ by simpa using hU_top i j,
            by simpa using hU_last, fun k hk ↦ by omega⟩
        | succ m ihm =>
          obtain ⟨Q₀, hQ₀, htop₀, hlast₀, hrow₀⟩ := ihm (Nat.le_of_succ_le hm)
          let km : Fin n := ⟨m, hm⟩
          have hkm : Fin.last n ≠ Fin.castSucc km := (Fin.castSucc_ne_last km).symm
          let c := -((Q₀ * U) (Fin.last n) (Fin.castSucc km))
          let E := slTransvection (Fin.last n) (Fin.castSucc km) hkm c
          have hE : E ∈ H := slTransvection_mem_closure_unitTransvections _ _ _ _
          refine ⟨E * Q₀, Subgroup.mul_mem H hE hQ₀, ?_, ?_, ?_⟩
          · intro i j
            rw [mul_assoc, slTransvection_mul_apply_of_ne _ _ hkm c (Q₀ * U) _ j
              (Fin.castSucc_ne_last i)]
            exact htop₀ i j
          · rw [mul_assoc, slTransvection_mul_apply_same _ _ hkm c (Q₀ * U) (Fin.last n)]
            have htop_last := htop₀ km (Fin.last n)
            simp only [Matrix.one_apply, Fin.castSucc_ne_last, ↓reduceIte] at htop_last
            rw [htop_last, mul_zero, add_zero, hlast₀]
          · intro k hk
            rw [mul_assoc, slTransvection_mul_apply_same _ _ hkm c (Q₀ * U) (Fin.castSucc k)]
            rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hlt | heq
            · have hne : km ≠ k := fun h ↦ by
                have hval : m = k.1 := congrArg Fin.val h
                omega
              have htop_k := htop₀ km (Fin.castSucc k)
              simp only [Matrix.one_apply, Fin.castSucc_inj, hne, ↓reduceIte] at htop_k
              rw [htop_k, mul_zero, add_zero]
              exact hrow₀ k hlt
            · subst km
              have hkeq : k = ⟨m, hm⟩ := Fin.ext heq
              rw [hkeq]
              have htop_same := htop₀ ⟨m, hm⟩ (Fin.castSucc ⟨m, hm⟩)
              simp only [Matrix.one_apply, ↓reduceIte] at htop_same
              rw [htop_same, mul_one]
              dsimp [c]
              ring
      obtain ⟨Q, hQ, htopQ, hlastQ, hrowQ⟩ := hClearRow n le_rfl
      have hQU_eq_one : Q * U = 1 := by
        ext i j
        rcases Fin.eq_castSucc_or_eq_last i with ⟨i', rfl⟩ | rfl
        · exact htopQ i' j
        · rcases Fin.eq_castSucc_or_eq_last j with ⟨j', rfl⟩ | rfl
          · simpa [Matrix.one_apply, (Fin.castSucc_ne_last j').symm] using hrowQ j' j'.2
          · simpa using hlastQ
      have hTotalMem : Q * ((slBlockEmbed n C)⁻¹ * P₂) ∈ H :=
        Subgroup.mul_mem H hQ (Subgroup.mul_mem H hCmem hP₂)
      have hProd : (Q * ((slBlockEmbed n C)⁻¹ * P₂)) * A = 1 := by
        simpa [U, B₂, mul_assoc] using hQU_eq_one
      rw [eq_inv_of_mul_eq_one_right hProd]
      exact Subgroup.inv_mem H hTotalMem

/-- `SL(n, ℤ)` is finitely generated as a group for every dimension `n : ℕ`. -/
theorem fg_specialLinearGroup_int (n : ℕ) : Group.FG SL(n, ℤ) := by
  rw [Group.fg_iff]
  exact ⟨(unitTransvectionFinset n : Set SL(n, ℤ)),
    closure_unitTransvections_eq_top n, Finset.finite_toSet _⟩

/-- Steinberg commutator relation `[I + a E_{i,k}, I + b E_{k,j}] = I + (a b) E_{i,j}` in
`SL(n, ℤ)` for pairwise distinct indices `i, j, k`. -/
theorem steinberg_commutator_slTransvection {n : ℕ} {i j k : Fin n}
    (hij : i ≠ j) (hik : i ≠ k) (hkj : k ≠ j) (a b : ℤ) :
    ⁅slTransvection i k hik a, slTransvection k j hkj b⁆ = slTransvection i j hij (a * b) := by
  rw [commutatorElement_def, slTransvection_inv, slTransvection_inv]
  have h12 : Matrix.transvection i k a * Matrix.transvection k j b =
      1 + Matrix.single i k a + Matrix.single k j b + Matrix.single i j (a * b) := by
    simp only [Matrix.transvection, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one]
    rw [Matrix.single_mul_single_same]
    abel
  have h123 : (1 + Matrix.single i k a + Matrix.single k j b + Matrix.single i j (a * b)) *
      Matrix.transvection i k (-a) =
      1 + Matrix.single k j b + Matrix.single i j (a * b) := by
    simp only [Matrix.transvection, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one]
    rw [Matrix.single_mul_single_of_ne _ _ _ _ hik.symm]
    rw [Matrix.single_mul_single_of_ne _ _ _ _ hij.symm]
    rw [Matrix.single_mul_single_of_ne _ _ _ _ hij.symm]
    rw [← Matrix.single_neg]
    abel
  have h1234 : (1 + Matrix.single k j b + Matrix.single i j (a * b)) *
      Matrix.transvection k j (-b) =
      Matrix.transvection i j (a * b) := by
    simp only [Matrix.transvection, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one]
    rw [Matrix.single_mul_single_of_ne _ _ _ _ hkj.symm]
    rw [Matrix.single_mul_single_of_ne _ _ _ _ hkj.symm]
    rw [← Matrix.single_neg]
    abel
  ext r s
  change ((Matrix.transvection i k a * Matrix.transvection k j b *
    Matrix.transvection i k (-a) * Matrix.transvection k j (-b)) r s) =
    (Matrix.transvection i j (a * b)) r s
  rw [h12, h123, h1234]

/-- Unit Steinberg commutator identity `[I + E_{i,k}, I + E_{k,j}] = I + E_{i,j}` for pairwise
distinct `i, j, k : Fin n`. -/
theorem steinberg_commutator_slTransvection_one {n : ℕ} {i j k : Fin n}
    (hij : i ≠ j) (hik : i ≠ k) (hkj : k ≠ j) :
    ⁅slTransvection i k hik 1, slTransvection k j hkj 1⁆ = slTransvection i j hij 1 := by
  simpa using steinberg_commutator_slTransvection hij hik hkj 1 1

/-- For `n ≥ 3`, `SL(n, ℤ)` is a perfect group: `commutator SL(n, ℤ) = ⊤`. -/
theorem commutator_sl_eq_top {n : ℕ} (hn : 3 ≤ n) : commutator SL(n, ℤ) = ⊤ := by
  refine le_antisymm le_top ?_
  rw [← closure_unitTransvections_eq_top n, Subgroup.closure_le]
  intro x hx
  rcases mem_unitTransvectionFinset.1 hx with ⟨i, j, hij, rfl⟩
  have hcard : ({i, j} : Finset (Fin n)).card < (Finset.univ : Finset (Fin n)).card := by
    have hle : ({i, j} : Finset (Fin n)).card ≤ 2 := Finset.card_le_two
    simp only [Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨k, _, hk⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
  rw [← steinberg_commutator_slTransvection_one hij (Ne.symm hk.1) hk.2]
  exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)

/-- For `n ≥ 3`, the abelianization `SL(n, ℤ)ᵃᵇ` is trivial. -/
theorem subsingleton_abelianization_sl {n : ℕ} (hn : 3 ≤ n) :
    Subsingleton (Group.Abelianization SL(n, ℤ)) := by
  refine ⟨fun x y ↦ ?_⟩
  obtain ⟨gx, rfl⟩ := QuotientGroup.mk_surjective x
  obtain ⟨gy, rfl⟩ := QuotientGroup.mk_surjective y
  refine QuotientGroup.eq.2 ?_
  rw [commutator_sl_eq_top hn]
  exact Subgroup.mem_top _

/-- Canonical `ℤ`-linear equivalence `H₁(G; ℤ) ≃ₗ[ℤ] Additive Gᵃᵇ` for any group `G`. -/
def h1TrivialIntLinearEquiv (G : Type) [Group G] :
    groupHomology (Rep.trivial ℤ G ℤ) 1 ≃ₗ[ℤ] Additive (Group.Abelianization G) :=
  (groupHomology.H1AddEquivOfIsTrivial (Rep.trivial ℤ G ℤ)).toIntLinearEquiv.trans
    (_root_.TensorProduct.rid ℤ (Additive (Group.Abelianization G)))

/-- Cardinality of `H₁(G; ℤ)` coincides with the cardinality of `Group.Abelianization G`. -/
theorem card_groupHomology_one_eq_card_abelianization (G : Type) [Group G] :
    Nat.card (groupHomology (Rep.trivial ℤ G ℤ) 1) = Nat.card (Group.Abelianization G) := by
  rw [Nat.card_congr (h1TrivialIntLinearEquiv G).toEquiv, Nat.card_congr Additive.toMul]

/-- Vanishing of `h1TrivialIntLinearEquiv` domain whenever `Group.Abelianization G` is
  subsingleton. -/
theorem bijective_h1TrivialIntLinearEquiv (G : Type) [Group G] :
    Function.Bijective (h1TrivialIntLinearEquiv G) := by
  exact (h1TrivialIntLinearEquiv G).bijective

private def addHomToIntMulHom {G : Type} [Group G] (f : Additive G →+ ℤ) :
    G →* Multiplicative ℤ where
  toFun g := Multiplicative.ofAdd (f (Additive.ofMul g))
  map_one' := by
    change Multiplicative.ofAdd (f 0) = 1
    rw [map_zero, ofAdd_zero]
  map_mul' a b := by
    change Multiplicative.ofAdd (f (Additive.ofMul a + Additive.ofMul b)) = _
    rw [map_add, ofAdd_add]

/-- For `n ≥ 3`, the first integral homology `H₁(SL(n, ℤ); ℤ)` vanishes. -/
theorem subsingleton_groupHomology_one_sl {n : ℕ} (hn : 3 ≤ n) :
    Subsingleton (groupHomology (Rep.trivial ℤ SL(n, ℤ) ℤ) 1) := by
  have _hab : Subsingleton (Group.Abelianization SL(n, ℤ)) := subsingleton_abelianization_sl hn
  have _hadd : Subsingleton (Additive (Group.Abelianization SL(n, ℤ))) :=
    Additive.toMul.injective.subsingleton
  exact (bijective_h1TrivialIntLinearEquiv SL(n, ℤ)).1.subsingleton

/-- For `n ≥ 3`, the first integral cohomology `H¹(SL(n, ℤ); ℤ)` vanishes. -/
theorem subsingleton_groupCohomology_one_sl {n : ℕ} (hn : 3 ≤ n) :
    Subsingleton (groupCohomology (Rep.trivial ℤ SL(n, ℤ) ℤ) 1) := by
  have hequiv := (groupCohomology.H1IsoOfIsTrivial (Rep.trivial ℤ SL(n, ℤ) ℤ)).toLinearEquiv
  have _hsub : Subsingleton (Additive SL(n, ℤ) →+ ℤ) := by
    refine ⟨fun f₁ f₂ ↦ AddMonoidHom.ext fun x ↦ ?_⟩
    let φ := addHomToIntMulHom (f₁ - f₂)
    have hmem : x.toMul ∈ commutator SL(n, ℤ) := by
      rw [commutator_sl_eq_top hn]
      exact Subgroup.mem_top x.toMul
    have hg1 : φ x.toMul = 1 := Group.Abelianization.commutator_le_ker φ hmem
    have h0 : (f₁ - f₂) x = 0 := Multiplicative.ofAdd.injective hg1
    exact sub_eq_zero.1 h0
  exact hequiv.injective.subsingleton

end TransvectionsAndFG

/-! ### Section 2: Integral Homology & Cohomology Finiteness for Finite and FG Groups -/

section FiniteAndFGGroups

/-- Integral group cohomology `H^q(G; ℤ)` with trivial `ℤ`-coefficients, in `ModuleCat ℤ`. -/
def integralGroupCohomology (G : Type) [Group G] (q : ℕ) : ModuleCat.{0} ℤ :=
  groupCohomology (Rep.trivial ℤ G ℤ) q

/-- Defining equality `integralGroupCohomology G q = groupCohomology (Rep.trivial ℤ G ℤ) q`. -/
@[scoped simp]
theorem integralGroupCohomology_eq (G : Type) [Group G] (q : ℕ) :
    integralGroupCohomology G q = groupCohomology (Rep.trivial ℤ G ℤ) q := by
  rfl

/-- For `n ≥ 3`, `integralGroupCohomology SL(n, ℤ) 1` is trivial. -/
theorem subsingleton_integralGroupCohomology_one_sl {n : ℕ} (hn : 3 ≤ n) :
    Subsingleton (integralGroupCohomology SL(n, ℤ) 1) := by
  exact subsingleton_groupCohomology_one_sl hn

/-- Over any Noetherian commutative ring `R`, any `R`-module injecting `R`-linearly into a finitely
generated `R`-module is itself finitely generated. -/
theorem module_finite_of_injective_noetherian {R : Type*} [CommRing R] [IsNoetherianRing R]
    {M N : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    [Module.Finite R N] (f : M →ₗ[R] N) (hf : Function.Injective f) :
    Module.Finite R M := by
  have hnoeth : IsNoetherian R N := inferInstance
  have hfg : (LinearMap.range f).FG := hnoeth.noetherian (LinearMap.range f)
  have _hfinRange : Module.Finite R (LinearMap.range f) := Module.Finite.iff_fg.2 hfg
  exact Module.Finite.equiv (LinearEquiv.ofInjective f hf).symm

/-- For any homological complex `C` of modules over a Noetherian commutative ring `R`, if `C.X i`
is finitely generated over `R`, then its homology `C.homology i` is finitely generated over `R`. -/
theorem module_finite_homology_of_finite_X {R : Type u} [CommRing R] [IsNoetherianRing R]
    {ι : Type*} {c : ComplexShape ι}
    (C : HomologicalComplex (ModuleCat.{u} R) c) (i : ι) [Module.Finite R (C.X i)] :
    Module.Finite R (C.homology i) := by
  have hinj : Function.Injective (C.iCycles i).hom :=
    (ModuleCat.mono_iff_injective (C.iCycles i)).1 inferInstance
  have _hcyc : Module.Finite R (C.cycles i) :=
    module_finite_of_injective_noetherian (C.iCycles i).hom hinj
  have hsurj : Function.Surjective (C.homologyπ i).hom :=
    (ModuleCat.epi_iff_surjective (C.homologyπ i)).1 inferInstance
  exact Module.Finite.of_surjective (C.homologyπ i).hom hsurj

/-- Exactness transfers `Module.Finite R` to the middle term over any Noetherian commutative ring
`R`. -/
theorem module_finite_of_exact_noetherian {R : Type u} [CommRing R] [IsNoetherianRing R]
    {S : ShortComplex (ModuleCat.{u} R)} (hS : S.Exact)
    [Module.Finite R S.X₁] [Module.Finite R S.X₃] :
    Module.Finite R S.X₂ := by
  have hex : LinearMap.range S.f.hom = LinearMap.ker S.g.hom :=
    S.moduleCat_exact_iff_range_eq_ker.1 hS
  have _hfinRangeF : Module.Finite R (LinearMap.range S.f.hom) :=
    Module.Finite.of_surjective (LinearMap.rangeRestrict S.f.hom)
      (LinearMap.surjective_rangeRestrict S.f.hom)
  have _hfinKerG : Module.Finite R (LinearMap.ker S.g.hom) :=
    Module.Finite.equiv (LinearEquiv.ofEq _ _ hex)
  have _hfinRangeG : Module.Finite R (LinearMap.range S.g.hom) :=
    module_finite_of_injective_noetherian (LinearMap.range S.g.hom).subtype Subtype.val_injective
  have _hfinQuot : Module.Finite R (S.X₂ ⧸ LinearMap.ker S.g.hom) :=
    Module.Finite.equiv S.g.hom.quotKerEquivRange.symm
  exact Module.Finite.of_submodule_quotient (LinearMap.ker S.g.hom)

/-- Universe-polymorphic group homology finiteness over any Noetherian commutative ring `R` for
any finite group `G` and finitely generated `R[G]`-module `A`. -/
theorem module_finite_groupHomology_of_finite_commRing {R G : Type u} [CommRing R]
    [IsNoetherianRing R] [Group G] [Finite G] (A : Rep.{u} R G) [Module.Finite R A] (q : ℕ) :
    Module.Finite R (groupHomology A q) := by
  classical
  let _instFin : Fintype (Fin q → G) := Fintype.ofFinite (Fin q → G)
  have _hfinFun : Module.Finite R ((Fin q → G) → A) := inferInstance
  have hEquiv : ((Fin q → G) → A) ≃ₗ[R] ((Fin q → G) →₀ A) :=
    (Finsupp.linearEquivFunOnFinite R A (Fin q → G)).symm
  have _hfinX : Module.Finite R ((groupHomology.inhomogeneousChains A).X q) :=
    Module.Finite.equiv hEquiv
  exact module_finite_homology_of_finite_X (groupHomology.inhomogeneousChains A) q

/-- Unconditional integral group homology finiteness for every finite group `G` and every
degree `q : ℕ`. -/
theorem module_finite_groupHomology_of_finite (G : Type) [Group G] [Finite G] (q : ℕ) :
    Module.Finite ℤ (groupHomology (Rep.trivial ℤ G ℤ) q) := by
  exact module_finite_groupHomology_of_finite_commRing (Rep.trivial ℤ G ℤ) q

/-- Universe-polymorphic group cohomology finiteness over any Noetherian commutative ring `R` for
any finite group `G` and finitely generated `R[G]`-module `A`. -/
theorem module_finite_groupCohomology_of_finite_commRing {R G : Type u} [CommRing R]
    [IsNoetherianRing R] [Group G] [Finite G] (A : Rep.{u} R G) [Module.Finite R A] (q : ℕ) :
    Module.Finite R (groupCohomology A q) := by
  have _hfinX : Module.Finite R ((groupCohomology.inhomogeneousCochains A).X q) := by
    change Module.Finite R ((Fin q → G) → A)
    infer_instance
  exact module_finite_homology_of_finite_X (groupCohomology.inhomogeneousCochains A) q

/-- Unconditional integral group cohomology finiteness for every finite group `G` and every
degree `q : ℕ`. -/
theorem module_finite_groupCohomology_of_finite (G : Type) [Group G] [Finite G] (q : ℕ) :
    Module.Finite ℤ (groupCohomology (Rep.trivial ℤ G ℤ) q) := by
  exact module_finite_groupCohomology_of_finite_commRing (Rep.trivial ℤ G ℤ) q

/-- Integral group cohomology `integralGroupCohomology G q` is finitely generated over `ℤ` for
every finite group `G` and `q : ℕ`. -/
theorem module_finite_integralGroupCohomology_of_finite (G : Type) [Group G] [Finite G] (q : ℕ) :
    Module.Finite ℤ (integralGroupCohomology G q) := by
  exact module_finite_groupCohomology_of_finite G q

/-- Every finitely generated group `G` has finitely generated integral homology `H_q(G; ℤ)` for
`q ≤ 1`. -/
theorem module_finite_groupHomology_of_fg (G : Type) [Group G] [Group.FG G]
    {q : ℕ} (hq : q ≤ 1) :
    Module.Finite ℤ (groupHomology (Rep.trivial ℤ G ℤ) q) := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hq with rfl | rfl
  · exact Module.Finite.equiv (groupHomology.H0TrivialLinearEquiv G ℤ).symm
  · have hfgAb : IsMulFG (Group.Abelianization G) :=
      IsMulFG.of_surjective Group.Abelianization.of QuotientGroup.mk_surjective
    have _hfinAb : Module.Finite ℤ (Additive (Group.Abelianization G)) :=
      Module.Finite.iff_addGroup_fg.2 (isAddFG_additive_iff.2 hfgAb)
    exact Module.Finite.equiv (h1TrivialIntLinearEquiv G).symm

/-- Every finitely generated group `G` has finitely generated integral cohomology `H^q(G; ℤ)` for
`q ≤ 1`. -/
theorem module_finite_groupCohomology_of_fg (G : Type) [Group G] [Group.FG G]
    {q : ℕ} (hq : q ≤ 1) :
    Module.Finite ℤ (groupCohomology (Rep.trivial ℤ G ℤ) q) := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hq with rfl | rfl
  · exact Module.Finite.equiv
      (groupCohomology.H0IsoOfIsTrivial (Rep.trivial ℤ G ℤ)).toLinearEquiv.symm
  · obtain ⟨S, hS⟩ := Group.isMulFG_iff.1 ‹Group.FG G›
    let evalGen : (Additive G →+ ℤ) →ₗ[ℤ] (S → ℤ) :=
      { toFun := fun f s ↦ f (Additive.ofMul s.1)
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    have hinj : Function.Injective evalGen := by
      intro f₁ f₂ hfeq
      refine AddMonoidHom.ext fun x ↦ ?_
      have heqOn : ∀ g : G, addHomToIntMulHom f₁ g = addHomToIntMulHom f₂ g := by
        intro g
        have hg : g ∈ Subgroup.closure (S : Set G) := by
          rw [hS]
          exact Subgroup.mem_top g
        refine Subgroup.closure_induction
          (fun s hs ↦ congrArg Multiplicative.ofAdd (congrFun hfeq ⟨s, hs⟩))
          (by rw [map_one, map_one])
          (fun _ _ _ _ ha hb ↦ by rw [map_mul, map_mul, ha, hb])
          (fun _ _ ha ↦ by rw [map_inv, map_inv, ha]) hg
      exact Multiplicative.ofAdd.injective (heqOn x.toMul)
    have _hfinHom : Module.Finite ℤ (Additive G →+ ℤ) :=
      module_finite_of_injective_noetherian evalGen hinj
    exact Module.Finite.equiv
      (groupCohomology.H1IsoOfIsTrivial (Rep.trivial ℤ G ℤ)).toLinearEquiv.symm

/-- For every `n : ℕ` and `q ≤ 1`, `H_q(SL(n, ℤ); ℤ)` is finitely generated over `ℤ`. -/
theorem module_finite_groupHomology_sl_low_degree (n : ℕ) {q : ℕ} (hq : q ≤ 1) :
    Module.Finite ℤ (groupHomology (Rep.trivial ℤ SL(n, ℤ) ℤ) q) := by
  have _instFG : Group.FG SL(n, ℤ) := fg_specialLinearGroup_int n
  exact module_finite_groupHomology_of_fg SL(n, ℤ) hq

/-- For every `n : ℕ` and `q ≤ 1`, `H^q(SL(n, ℤ); ℤ)` is finitely generated over `ℤ`. -/
theorem module_finite_groupCohomology_sl_low_degree (n : ℕ) {q : ℕ} (hq : q ≤ 1) :
    Module.Finite ℤ (groupCohomology (Rep.trivial ℤ SL(n, ℤ) ℤ) q) := by
  have _instFG : Group.FG SL(n, ℤ) := fg_specialLinearGroup_int n
  exact module_finite_groupCohomology_of_fg SL(n, ℤ) hq

/-- For every `n : ℕ` and `q ≤ 1`, `integralGroupCohomology SL(n, ℤ) q` is finitely generated. -/
theorem module_finite_integralGroupCohomology_sl_low_degree (n : ℕ) {q : ℕ} (hq : q ≤ 1) :
    Module.Finite ℤ (integralGroupCohomology SL(n, ℤ) q) := by
  exact module_finite_groupCohomology_sl_low_degree n hq

end FiniteAndFGGroups

end Algebra.ArithmeticGroups.SteinbergTransvections
