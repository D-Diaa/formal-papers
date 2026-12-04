/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.CStarAlgebra.QuantumSpin.StretchedLiebRobinson
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import TauCeti.Analysis.CStarAlgebra.QuantumSpin.Interaction

import PaperLib.Analysis.CStarAlgebra.QuantumSpin.ConditionalExpectationTwirl
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Fin.Tuple.Basic
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Interaction Algebra, Stretched-Exponential SLT Norms, and Nested Matrix Commutators

Algebraic operations and commutators on `TauCeti.QuantumSpin.Interaction ℂ L S`, norm bounds and
commutator closure estimates for stretched-exponentially localized `(b, p)`-SLT interactions on
graphs of polynomial volume growth, and nested matrix commutator bounds under standard Lean axioms.

## Main definitions

* `PaperLib.QuantumSpin.zeroInteraction`, `PaperLib.QuantumSpin.addInteraction`,
  `PaperLib.QuantumSpin.subInteraction`, `PaperLib.QuantumSpin.realSmulInteraction`,
  `PaperLib.QuantumSpin.sumInteraction`, `PaperLib.QuantumSpin.iCommInteraction`: algebraic
  operations and commutator `i [Φ, Ψ]` on quantum spin interactions.
* `PaperLib.QuantumSpin.iterCommMat`: recursive nested matrix commutator
  `[A_{k-1}, [..., [A_0, O]...]]`.

## Main results

* `PaperLib.QuantumSpin.localHamiltonian_zeroInteraction`,
  `PaperLib.QuantumSpin.localHamiltonian_addInteraction`,
  `PaperLib.QuantumSpin.localHamiltonian_subInteraction`,
  `PaperLib.QuantumSpin.localHamiltonian_realSmulInteraction`,
  `PaperLib.QuantumSpin.localHamiltonian_sumInteraction`,
  `PaperLib.QuantumSpin.localHamiltonian_iCommInteraction`: compatibility of interaction operations
  and `iCommInteraction` with `TauCeti.QuantumSpin.Interaction.localHamiltonian`.
* `PaperLib.QuantumSpin.stretchedExp_mul_le_stretchedExp_add`,
  `PaperLib.QuantumSpin.sltInteractionNorm_zero`, `PaperLib.QuantumSpin.sltInteractionNorm_add_le`,
  `PaperLib.QuantumSpin.sltInteractionNorm_sub_le`,
  `PaperLib.QuantumSpin.sltInteractionNorm_realSmul`,
  `PaperLib.QuantumSpin.sltInteractionNorm_sum_le`, `PaperLib.QuantumSpin.sltInteractionNorm_mono`,
  `PaperLib.QuantumSpin.sltInteractionNorm_le_of_lt_rpow`: stretched-exponential submultiplicativity
  and `(b, p)`-SLT norm algebra, monotonicity, and exponent-comparison bounds.
* `PaperLib.QuantumSpin.stretchedExp_moment_bound`,
  `PaperLib.QuantumSpin.sltInteractionNorm_iCommInteraction_le`,
  `PaperLib.QuantumSpin.sltInteractionNorm_iCommInteraction_rpow_lt_le`: polynomial moment bound
  and SLT norm closure bounds for `iCommInteraction`.
* `PaperLib.QuantumSpin.isHermitian_iComm`,
  `PaperLib.QuantumSpin.isHermitian_neg_I_pow_smul_iterCommMat`,
  `PaperLib.QuantumSpin.norm_iterCommMat_slt_le`: Hermiticity and volume-independent SLT
  operator-norm bounds for nested matrix commutators.

## References

* J. Henheik and T. Wessel, *Response Theory for Locally Gapped Systems*,
  J. Stat. Phys. 193 (2026), no. 10, Article 151.
* J. Henheik, M. Lemm, and T. Wessel, *Response theory at low temperature for weakly interacting
  quantum spin systems*, Comm. Math. Phys. (to appear), Appendix B.
-/

public section

noncomputable section

open Complex Finset Matrix NormedSpace SimpleGraph QuantumSpin TauCeti.QuantumSpin
open scoped Matrix Matrix.Norms.L2Operator

namespace PaperLib.QuantumSpin

private lemma sum_powerset_pair_ite {L α : Type*} [Fintype L] [DecidableEq L] [AddCommMonoid α]
    (U : Finset L) (F : Finset L → Finset L → α) :
    (∑ Z ∈ U.powerset, ∑ W ∈ U.powerset,
      if Z ∪ W = U ∧ ¬Disjoint Z W then F Z W else 0) =
    ∑ Z : Finset L, ∑ W : Finset L,
      if Z ∪ W = U ∧ ¬Disjoint Z W then F Z W else 0 := by
  calc (∑ Z ∈ U.powerset, ∑ W ∈ U.powerset, if Z ∪ W = U ∧ ¬Disjoint Z W then F Z W else 0)
      = ∑ Z ∈ U.powerset, ∑ W : Finset L, if Z ∪ W = U ∧ ¬Disjoint Z W then F Z W else 0 :=
        Finset.sum_congr rfl fun Z _ => Finset.sum_subset (Finset.subset_univ _) fun _ _ hW =>
          ite_eq_right_iff.mpr fun ⟨hEq, _⟩ =>
            absurd (Finset.mem_powerset.mpr (hEq ▸ Finset.subset_union_right)) hW
    _ = ∑ Z : Finset L, ∑ W : Finset L, if Z ∪ W = U ∧ ¬Disjoint Z W then F Z W else 0 :=
        Finset.sum_subset (Finset.subset_univ _) fun _ _ hZ => Finset.sum_eq_zero fun _ _ =>
          ite_eq_right_iff.mpr fun ⟨hEq, _⟩ =>
            absurd (Finset.mem_powerset.mpr (hEq ▸ Finset.subset_union_left)) hZ

/-! ### 1. Algebraic Operations and Commutators on Spin Interactions -/

section InteractionAlgebra

/-- The identically zero quantum spin interaction. -/
def zeroInteraction {L S : Type*} : Interaction ℂ L S where
  toFun _ := 0
  isHermitian' _ := Matrix.isHermitian_zero
  apply_empty' := rfl

theorem zeroInteraction_apply {L S : Type*} (X : Finset L) :
    zeroInteraction (L := L) (S := S) X = 0 := by
  rfl

/-- Pointwise sum `Φ + Ψ` of two quantum spin interactions. -/
def addInteraction {L S : Type*} (Φ Ψ : Interaction ℂ L S) : Interaction ℂ L S where
  toFun X := Φ X + Ψ X
  isHermitian' X := (Φ.isHermitian X).add (Ψ.isHermitian X)
  apply_empty' := by simp

theorem addInteraction_apply {L S : Type*} (Φ Ψ : Interaction ℂ L S) (X : Finset L) :
    addInteraction Φ Ψ X = Φ X + Ψ X := by
  rfl

/-- Pointwise difference `Φ - Ψ` of two quantum spin interactions. -/
def subInteraction {L S : Type*} (Φ Ψ : Interaction ℂ L S) : Interaction ℂ L S where
  toFun X := Φ X - Ψ X
  isHermitian' X := (Φ.isHermitian X).sub (Ψ.isHermitian X)
  apply_empty' := by simp

theorem subInteraction_apply {L S : Type*} (Φ Ψ : Interaction ℂ L S) (X : Finset L) :
    subInteraction Φ Ψ X = Φ X - Ψ X := by
  rfl

/-- Real scalar multiplication `c • Φ` of a quantum spin interaction. -/
def realSmulInteraction {L S : Type*} (c : ℝ) (Φ : Interaction ℂ L S) : Interaction ℂ L S where
  toFun X := c • Φ X
  isHermitian' X := ((Φ.isHermitian X).smul (IsSelfAdjoint.all c))
  apply_empty' := by simp

theorem realSmulInteraction_apply {L S : Type*} (c : ℝ) (Φ : Interaction ℂ L S) (X : Finset L) :
    realSmulInteraction c Φ X = c • Φ X := by
  rfl

/-- Finite sum `∑ i ∈ s, f i` of quantum spin interactions. -/
def sumInteraction {L S ι : Type*} (s : Finset ι) (f : ι → Interaction ℂ L S) :
    Interaction ℂ L S where
  toFun X := ∑ i ∈ s, f i X
  isHermitian' X := by
    rw [Matrix.isHermitian_iff_isSelfAdjoint]
    exact isSelfAdjoint_sum s fun i _ => (f i |>.isHermitian X).isSelfAdjoint
  apply_empty' := by simp

theorem sumInteraction_apply {L S ι : Type*} (s : Finset ι) (f : ι → Interaction ℂ L S)
    (X : Finset L) :
    sumInteraction s f X = ∑ i ∈ s, f i X := by
  rfl

/-- Interaction commutator `i [Φ, Ψ]`: its component on `U` sums `i [ι_Z(Φ Z), ι_W(Ψ W)]` over
all overlapping pairs `Z, W ⊆ U` with `Z ∪ W = U`. -/
def iCommInteraction {L S : Type*} [DecidableEq L] [Fintype S] [DecidableEq S]
    (Φ Ψ : Interaction ℂ L S) : Interaction ℂ L S where
  toFun U :=
    ∑ Z ∈ U.powerset.attach, ∑ W ∈ U.powerset.attach,
      if Z.1 ∪ W.1 = U ∧ ¬Disjoint Z.1 W.1 then
        Complex.I • (inclusion (Finset.mem_powerset.1 Z.2) (Φ Z.1) *
            inclusion (Finset.mem_powerset.1 W.2) (Ψ W.1) -
          inclusion (Finset.mem_powerset.1 W.2) (Ψ W.1) *
            inclusion (Finset.mem_powerset.1 Z.2) (Φ Z.1))
      else 0
  isHermitian' U := by
    rw [Matrix.isHermitian_iff_isSelfAdjoint]
    refine isSelfAdjoint_sum _ fun Z _ => isSelfAdjoint_sum _ fun W _ => ?_
    split_ifs
    · have hZ : (inclusion (Finset.mem_powerset.1 Z.2) (Φ Z.1)).IsHermitian :=
        ((Φ.isHermitian Z.1).isSelfAdjoint.map _).isHermitian
      have hW : (inclusion (Finset.mem_powerset.1 W.2) (Ψ W.1)).IsHermitian :=
        ((Ψ.isHermitian W.1).isSelfAdjoint.map _).isHermitian
      rw [← Matrix.isHermitian_iff_isSelfAdjoint, Matrix.IsHermitian,
        Matrix.conjTranspose_smul, Matrix.conjTranspose_sub,
        Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hZ.eq, hW.eq,
        Complex.star_def, Complex.conj_I, neg_smul, ← smul_neg, neg_sub]
    · exact Matrix.isHermitian_zero.isSelfAdjoint
  apply_empty' := by
    refine Finset.sum_eq_zero fun Z _ => Finset.sum_eq_zero fun W _ => ?_
    have hZ : Z.1 = ∅ := by simpa using Z.2
    exact ite_eq_right_iff.mpr fun h => by
      rw [hZ] at h; exact absurd (Finset.disjoint_empty_left _) h.2

theorem iCommInteraction_apply {L S : Type*} [DecidableEq L] [Fintype S] [DecidableEq S]
    (Φ Ψ : Interaction ℂ L S) (U : Finset L) :
    iCommInteraction Φ Ψ U =
      ∑ Z ∈ U.powerset.attach, ∑ W ∈ U.powerset.attach,
        if Z.1 ∪ W.1 = U ∧ ¬Disjoint Z.1 W.1 then
          Complex.I • (inclusion (Finset.mem_powerset.1 Z.2) (Φ Z.1) *
              inclusion (Finset.mem_powerset.1 W.2) (Ψ W.1) -
            inclusion (Finset.mem_powerset.1 W.2) (Ψ W.1) *
              inclusion (Finset.mem_powerset.1 Z.2) (Φ Z.1))
        else 0 := by
  rfl

section LocalHamiltonianCompat

variable {L S : Type*} [Fintype L] [DecidableEq L] [Fintype S] [DecidableEq S]

@[simp]
theorem localHamiltonian_zeroInteraction :
    (zeroInteraction (L := L) (S := S)).localHamiltonian Finset.univ = 0 := by
  simp [Interaction.localHamiltonian_def, zeroInteraction_apply]

theorem localHamiltonian_addInteraction (Φ Ψ : Interaction ℂ L S) :
    (addInteraction Φ Ψ).localHamiltonian Finset.univ =
      Φ.localHamiltonian Finset.univ + Ψ.localHamiltonian Finset.univ := by
  simp only [Interaction.localHamiltonian_def, addInteraction_apply, map_add,
    Finset.sum_add_distrib]

theorem localHamiltonian_subInteraction (Φ Ψ : Interaction ℂ L S) :
    (subInteraction Φ Ψ).localHamiltonian Finset.univ =
      Φ.localHamiltonian Finset.univ - Ψ.localHamiltonian Finset.univ := by
  simp only [Interaction.localHamiltonian_def, subInteraction_apply, map_sub,
    Finset.sum_sub_distrib]

theorem localHamiltonian_realSmulInteraction (c : ℝ) (Φ : Interaction ℂ L S) :
    (realSmulInteraction c Φ).localHamiltonian Finset.univ =
      c • Φ.localHamiltonian Finset.univ := by
  simp only [Interaction.localHamiltonian_def, realSmulInteraction_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl fun Z _ => ?_
  rw [← Complex.coe_smul c (Φ Z), ← Complex.coe_smul c]
  exact map_smul (inclusion (Finset.mem_powerset.1 Z.2)) (c : ℂ) (Φ Z)

theorem localHamiltonian_sumInteraction {ι : Type*} (s : Finset ι) (f : ι → Interaction ℂ L S) :
    (sumInteraction s f).localHamiltonian Finset.univ =
      ∑ i ∈ s, (f i).localHamiltonian Finset.univ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h0 : sumInteraction (∅ : Finset ι) f = zeroInteraction := by
      ext X; simp [sumInteraction_apply, zeroInteraction_apply]
    simp [h0]
  | insert a s ha ih =>
    have hadd : sumInteraction (insert a s) f = addInteraction (f a) (sumInteraction s f) := by
      ext X; simp [sumInteraction_apply, addInteraction_apply, Finset.sum_insert ha]
    rw [hadd, localHamiltonian_addInteraction, Finset.sum_insert ha, ih]

private lemma localHamiltonian_univ_eq_sum_univ (Φ : Interaction ℂ L S) :
    Φ.localHamiltonian Finset.univ =
      ∑ Z : Finset L, inclusion (Finset.subset_univ Z) (Φ Z) := by
  rw [Interaction.localHamiltonian_def]
  simpa [Finset.powerset_univ] using Finset.sum_attach (Finset.univ : Finset L).powerset
    (fun Z => inclusion (Finset.subset_univ Z) (Φ Z))

private lemma inclusion_iCommInteraction_apply (Φ Ψ : Interaction ℂ L S) (U : Finset L) :
    inclusion (Finset.subset_univ U) (iCommInteraction Φ Ψ U) =
      ∑ Z : Finset L, ∑ W : Finset L,
        (if Z ∪ W = U ∧ ¬Disjoint Z W then
          Complex.I • (inclusion (Finset.subset_univ Z) (Φ Z) *
              inclusion (Finset.subset_univ W) (Ψ W) -
            inclusion (Finset.subset_univ W) (Ψ W) *
              inclusion (Finset.subset_univ Z) (Φ Z))
        else 0) := by
  let F : Finset L → Finset L → Matrix (↥(Finset.univ : Finset L) → S)
      (↥(Finset.univ : Finset L) → S) ℂ := fun Z W =>
    Complex.I • (inclusion (Finset.subset_univ Z) (Φ Z) *
        inclusion (Finset.subset_univ W) (Ψ W) -
      inclusion (Finset.subset_univ W) (Ψ W) *
        inclusion (Finset.subset_univ Z) (Φ Z))
  change _ = ∑ Z : Finset L, ∑ W : Finset L, if Z ∪ W = U ∧ ¬Disjoint Z W then F Z W else 0
  rw [iCommInteraction_apply, map_sum, ← sum_powerset_pair_ite U F,
    ← Finset.sum_attach U.powerset]
  refine Finset.sum_congr rfl fun Z _ => ?_
  rw [map_sum, ← Finset.sum_attach U.powerset]
  refine Finset.sum_congr rfl fun W _ => ?_
  split_ifs
  · simp only [F, map_smul, map_sub, map_mul, inclusion_inclusion]
  · simp

/-- The full-lattice Hamiltonian of `iCommInteraction Φ Ψ` equals `i [H_Φ, H_Ψ]`. -/
theorem localHamiltonian_iCommInteraction (Φ Ψ : Interaction ℂ L S) :
    (iCommInteraction Φ Ψ).localHamiltonian Finset.univ =
      Complex.I • (Φ.localHamiltonian Finset.univ * Ψ.localHamiltonian Finset.univ -
        Ψ.localHamiltonian Finset.univ * Φ.localHamiltonian Finset.univ) := by
  let F : Finset L → Finset L → Matrix (↥(Finset.univ : Finset L) → S)
      (↥(Finset.univ : Finset L) → S) ℂ := fun Z W =>
    Complex.I • (inclusion (Finset.subset_univ Z) (Φ Z) *
        inclusion (Finset.subset_univ W) (Ψ W) -
      inclusion (Finset.subset_univ W) (Ψ W) *
        inclusion (Finset.subset_univ Z) (Φ Z))
  rw [localHamiltonian_univ_eq_sum_univ]
  simp_rw [inclusion_iCommInteraction_apply]
  change (∑ U : Finset L, ∑ Z : Finset L, ∑ W : Finset L,
      if Z ∪ W = U ∧ ¬Disjoint Z W then F Z W else 0) = _
  rw [Finset.sum_comm]
  have hcollapse :
      (∑ Z : Finset L, ∑ U : Finset L, ∑ W : Finset L,
        if Z ∪ W = U ∧ ¬Disjoint Z W then F Z W else 0) =
      ∑ Z : Finset L, ∑ W : Finset L, F Z W := by
    refine Finset.sum_congr rfl fun Z _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun W _ => ?_
    rw [Finset.sum_eq_single (Z ∪ W)
      (fun U _ hUne => ite_eq_right_iff.mpr fun ⟨hEq, _⟩ => absurd hEq.symm hUne)
      (fun hnot => absurd (Finset.mem_univ (Z ∪ W)) hnot)]
    by_cases hnd : ¬Disjoint Z W
    · simp [hnd]
    · rw [not_not] at hnd
      simp only [hnd, not_true_eq_false, and_false, ↓reduceIte]
      have hcomm := commute_inclusion_inclusion (Finset.subset_univ Z)
        (Finset.subset_univ W) hnd (Φ Z) (Ψ W)
      dsimp only [F]; rw [sub_eq_zero.mpr hcomm.eq, smul_zero]
  rw [hcollapse]
  dsimp only [F]
  simp_rw [← Finset.smul_sum, Finset.sum_sub_distrib,
    localHamiltonian_univ_eq_sum_univ Φ, localHamiltonian_univ_eq_sum_univ Ψ, Finset.sum_mul_sum]
  rw [Finset.sum_comm (f := fun W Z =>
    inclusion (Finset.subset_univ W) (Ψ W) * inclusion (Finset.subset_univ Z) (Φ Z))]

end LocalHamiltonianCompat

end InteractionAlgebra

/-! ### 2. Stretched-Exponential and SLT Interaction Norm Algebra -/

section SltNormAlgebra

/-- Submultiplicativity `χ_{b, p}(x) * χ_{b, p}(y) ≤ χ_{b, p}(x + y)` for `b ≥ 0`, `0 ≤ p ≤ 1`,
and `x, y ≥ 0`. -/
theorem stretchedExp_mul_le_stretchedExp_add {b p x y : ℝ} (hb : 0 ≤ b) (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    stretchedExp b p x * stretchedExp b p y ≤ stretchedExp b p (x + y) := by
  rw [stretchedExp_def, stretchedExp_def, stretchedExp_def, ← Real.exp_add, Real.exp_le_exp]
  have hsub : (x + y) ^ p ≤ x ^ p + y ^ p := Real.rpow_add_le_add_rpow hx hy hp0 hp1
  nlinarith

section NormOperations

variable {L S : Type*} [Fintype L] [DecidableEq L] [Fintype S] [DecidableEq S]

private lemma siteSltNorm_zero (G : SimpleGraph L) (b p : ℝ) (z : L) :
    siteSltNorm G b p (zeroInteraction (L := L) (S := S)) z = 0 := by
  rw [siteSltNorm_def]
  exact Finset.sum_eq_zero fun Z _ => by simp [zeroInteraction_apply]

@[simp]
theorem sltInteractionNorm_zero (G : SimpleGraph L) (b p : ℝ) :
    sltInteractionNorm G b p (zeroInteraction (L := L) (S := S)) = 0 := by
  rw [sltInteractionNorm_def]
  split_ifs with h
  · refine le_antisymm ?_ ?_
    · rw [Finset.sup'_le_iff]; exact fun w _ => (siteSltNorm_zero G b p w).le
    · obtain ⟨z, hz⟩ := h
      exact (siteSltNorm_nonneg G b p _ z).trans (Finset.le_sup' _ hz)
  · rfl

private lemma siteSltNorm_add_le (G : SimpleGraph L) (b p : ℝ) (Φ Ψ : Interaction ℂ L S)
    (z : L) :
    siteSltNorm G b p (addInteraction Φ Ψ) z ≤
      siteSltNorm G b p Φ z + siteSltNorm G b p Ψ z := by
  simp only [siteSltNorm_def, addInteraction_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun Z _ => ?_
  rw [← add_div]
  exact div_le_div_of_nonneg_right (norm_add_le (Φ Z) (Ψ Z)) (stretchedExp_pos b p _).le

theorem sltInteractionNorm_add_le (G : SimpleGraph L) (b p : ℝ) (Φ Ψ : Interaction ℂ L S) :
    sltInteractionNorm G b p (addInteraction Φ Ψ) ≤
      sltInteractionNorm G b p Φ + sltInteractionNorm G b p Ψ := by
  rw [sltInteractionNorm_def]
  split_ifs with h
  · rw [Finset.sup'_le_iff]
    exact fun z _ => (siteSltNorm_add_le G b p Φ Ψ z).trans
      (add_le_add (siteSltNorm_le_sltInteractionNorm G b p Φ z)
        (siteSltNorm_le_sltInteractionNorm G b p Ψ z))
  · exact add_nonneg (sltInteractionNorm_nonneg G b p Φ) (sltInteractionNorm_nonneg G b p Ψ)

private lemma siteSltNorm_realSmul (G : SimpleGraph L) (b p c : ℝ) (Φ : Interaction ℂ L S)
    (z : L) :
    siteSltNorm G b p (realSmulInteraction c Φ) z = |c| * siteSltNorm G b p Φ z := by
  simp only [siteSltNorm_def, realSmulInteraction_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun Z _ => ?_
  rw [norm_smul, Real.norm_eq_abs, mul_div_assoc]

theorem sltInteractionNorm_realSmul (G : SimpleGraph L) (b p c : ℝ) (Φ : Interaction ℂ L S) :
    sltInteractionNorm G b p (realSmulInteraction c Φ) = |c| * sltInteractionNorm G b p Φ := by
  rw [sltInteractionNorm_def, sltInteractionNorm_def]
  split_ifs with h
  · refine le_antisymm ?_ ?_
    · rw [Finset.sup'_le_iff]
      intro z hz
      rw [siteSltNorm_realSmul]
      exact mul_le_mul_of_nonneg_left (Finset.le_sup' (siteSltNorm G b p Φ) hz) (abs_nonneg c)
    · by_cases hc : c = 0
      · subst hc; obtain ⟨z, hz⟩ := h
        simpa using (siteSltNorm_nonneg G b p _ z).trans (Finset.le_sup' _ hz)
      · have hcpos : 0 < |c| := abs_pos.mpr hc
        rw [← le_div_iff₀' hcpos, Finset.sup'_le_iff]
        intro z hz
        rw [le_div_iff₀' hcpos, ← siteSltNorm_realSmul]
        exact Finset.le_sup' (siteSltNorm G b p (realSmulInteraction c Φ)) hz
  · ring

theorem sltInteractionNorm_sub_le (G : SimpleGraph L) (b p : ℝ) (Φ Ψ : Interaction ℂ L S) :
    sltInteractionNorm G b p (subInteraction Φ Ψ) ≤
      sltInteractionNorm G b p Φ + sltInteractionNorm G b p Ψ := by
  have heq : subInteraction Φ Ψ = addInteraction Φ (realSmulInteraction (-1) Ψ) := by
    ext X
    simp [subInteraction_apply, addInteraction_apply, realSmulInteraction_apply, sub_eq_add_neg]
  rw [heq]
  exact (sltInteractionNorm_add_le G b p Φ _).trans_eq
    (by rw [sltInteractionNorm_realSmul, abs_neg, abs_one, one_mul])

theorem sltInteractionNorm_sum_le {ι : Type*} (G : SimpleGraph L) (b p : ℝ) (s : Finset ι)
    (f : ι → Interaction ℂ L S) :
    sltInteractionNorm G b p (sumInteraction s f) ≤ ∑ i ∈ s, sltInteractionNorm G b p (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h0 : sumInteraction (∅ : Finset ι) f = zeroInteraction := by
      ext X
      simp [sumInteraction_apply, zeroInteraction_apply]
    simp [h0]
  | insert a s ha ih =>
    have hadd : sumInteraction (insert a s) f = addInteraction (f a) (sumInteraction s f) := by
      ext X
      simp [sumInteraction_apply, addInteraction_apply, Finset.sum_insert ha]
    rw [hadd, Finset.sum_insert ha]
    exact (sltInteractionNorm_add_le G b p (f a) (sumInteraction s f)).trans
      (add_le_add le_rfl ih)

omit [Fintype L] [DecidableEq L] in
private lemma stretchedExp_le_of_subsetDiam {G : SimpleGraph L} {b b' p p' : ℝ}
    (hb' : 0 ≤ b') (hbb' : b' ≤ b) (hp' : 0 < p') (hpp' : p' ≤ p) (Z : Finset L) :
    stretchedExp b p (subsetDiam G Z) ≤ stretchedExp b' p' (subsetDiam G Z) := by
  rw [stretchedExp_def, stretchedExp_def, Real.exp_le_exp]
  set n : ℕ := (Z ×ˢ Z).sup fun q : L × L => G.dist q.1 q.2
  have hdiam : subsetDiam G Z = (n : ℝ) := subsetDiam_def G Z
  rw [hdiam]
  rcases Nat.eq_zero_or_pos n with hn0 | hn_pos
  · rw [hn0, Nat.cast_zero, Real.zero_rpow (hp'.trans_le hpp').ne', Real.zero_rpow hp'.ne']
    simp
  · have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_pos
    have hpow : (n : ℝ) ^ p' ≤ (n : ℝ) ^ p := Real.rpow_le_rpow_of_exponent_le hn1 hpp'
    have hbp : b' * (n : ℝ) ^ p' ≤ b * (n : ℝ) ^ p :=
      mul_le_mul hbb' hpow (Real.rpow_nonneg (Nat.cast_nonneg _) _) (hb'.trans hbb')
    linarith

theorem sltInteractionNorm_mono {b b' p p' : ℝ} (hb' : 0 ≤ b') (hbb' : b' ≤ b)
    (hp' : 0 < p') (hpp' : p' ≤ p) (G : SimpleGraph L) (Φ : Interaction ℂ L S) :
    sltInteractionNorm G b' p' Φ ≤ sltInteractionNorm G b p Φ := by
  rw [sltInteractionNorm_def]
  split_ifs with h
  · rw [Finset.sup'_le_iff]
    intro z _
    refine le_trans ?_ (siteSltNorm_le_sltInteractionNorm G b p Φ z)
    rw [siteSltNorm_def, siteSltNorm_def]
    refine Finset.sum_le_sum fun Z _ => ?_
    exact div_le_div_of_nonneg_left (norm_nonneg _) (stretchedExp_pos b p _)
      (stretchedExp_le_of_subsetDiam hb' hbb' hp' hpp' Z)
  · exact sltInteractionNorm_nonneg G b p Φ

end NormOperations

/-- Exponent comparison for `(b, p)`-SLT norms: when `0 < p' < p`, `0 < b`, and `0 ≤ b'`, any
`(b, p)`-SLT interaction has finite `(b', p')`-SLT norm up to a universal constant `M ≥ 1`. -/
theorem sltInteractionNorm_le_of_lt_rpow {p' p b b' : ℝ} (hp'0 : 0 < p') (hp'p : p' < p)
    (hb : 0 < b) (hb' : 0 ≤ b') :
    ∃ M ≥ 1, ∀ {L S : Type*} [Fintype L] [DecidableEq L] [Fintype S] [DecidableEq S]
      (G : SimpleGraph L) (Φ : Interaction ℂ L S),
      sltInteractionNorm G b' p' Φ ≤ M * sltInteractionNorm G b p Φ := by
  set R : ℝ := (2 * b' / b) ^ (1 / (p - p'))
  let M : ℝ := Real.exp (b' * R ^ p')
  have hR_nonneg : 0 ≤ R := Real.rpow_nonneg (by positivity) _
  have hM_ge : 1 ≤ M := by
    rw [← Real.exp_zero]
    exact Real.exp_le_exp.mpr (mul_nonneg hb' (Real.rpow_nonneg hR_nonneg _))
  refine ⟨M, hM_ge, fun {L S} _ _ _ _ G Φ => ?_⟩
  have hpoint : ∀ x : ℝ, 0 ≤ x →
      stretchedExp b p x ≤ M * stretchedExp b' p' x := by
    intro x hx
    rw [stretchedExp_def, stretchedExp_def, show M = Real.exp (b' * R ^ p') from rfl,
      ← Real.exp_add, Real.exp_le_exp]
    by_cases hb'0 : b' = 0
    · subst hb'0
      have : 0 ≤ b * x ^ p := mul_nonneg hb.le (Real.rpow_nonneg hx p)
      linarith
    · have hb'_pos : 0 < b' := lt_of_le_of_ne hb' (Ne.symm hb'0)
      have hdiff_pos : 0 < p - p' := sub_pos.mpr hp'p
      have hR_pos : 0 < R := Real.rpow_pos_of_pos (by positivity) _
      have hR_pow : R ^ (p - p') = 2 * b' / b := by
        dsimp [R]
        rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hdiff_pos.ne', Real.rpow_one]
      have hdiff : b' * x ^ p' - b * x ^ p ≤ b' * R ^ p' := by
        by_cases hxR : x ≤ R
        · have h1 : b' * x ^ p' ≤ b' * R ^ p' :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hx hxR hp'0.le) hb'_pos.le
          have h2 : 0 ≤ b * x ^ p := mul_nonneg hb.le (Real.rpow_nonneg hx p)
          linarith
        · have hRx : R < x := not_le.mp hxR
          have h1 := mul_le_mul_of_nonneg_right
            (hR_pow ▸ Real.rpow_le_rpow hR_pos.le hRx.le hdiff_pos.le)
            (mul_nonneg (show 0 ≤ b / 2 by positivity) (Real.rpow_nonneg hx p'))
          have hlhs : 2 * b' / b * (b / 2 * x ^ p') = b' * x ^ p' := by field_simp [hb.ne']
          have hrhs : x ^ (p - p') * (b / 2 * x ^ p') = (b / 2) * x ^ p := by
            calc x ^ (p - p') * (b / 2 * x ^ p')
                = (b / 2) * (x ^ (p - p') * x ^ p') := by ring
              _ = (b / 2) * x ^ p := by
                  rw [← Real.rpow_add (hR_pos.trans hRx)]
                  ring_nf
          have hbx : 0 ≤ (b / 2) * x ^ p := mul_nonneg (by positivity) (Real.rpow_nonneg hx p)
          have hRnn : 0 ≤ b' * R ^ p' := mul_nonneg hb'_pos.le (Real.rpow_nonneg hR_nonneg _)
          linarith
      linarith
  rw [sltInteractionNorm_def]
  split_ifs with h
  · rw [Finset.sup'_le_iff]
    intro z _
    have hsite : siteSltNorm G b' p' Φ z ≤ M * siteSltNorm G b p Φ z := by
      rw [siteSltNorm_def, siteSltNorm_def, Finset.mul_sum]
      refine Finset.sum_le_sum fun Z _ => ?_
      have hpt := hpoint (subsetDiam G Z) (subsetDiam_nonneg G Z)
      have hpos_b : 0 < stretchedExp b p (subsetDiam G Z) := stretchedExp_pos b p _
      have hpos_b' : 0 < stretchedExp b' p' (subsetDiam G Z) := stretchedExp_pos b' p' _
      have hdiv : (1 : ℝ) / stretchedExp b' p' (subsetDiam G Z) ≤
          M / stretchedExp b p (subsetDiam G Z) := by
        rw [div_le_div_iff₀ hpos_b' hpos_b, one_mul]
        exact hpt
      calc ‖Φ Z‖ / stretchedExp b' p' (subsetDiam G Z)
          = ‖Φ Z‖ * ((1 : ℝ) / stretchedExp b' p' (subsetDiam G Z)) := by ring
        _ ≤ ‖Φ Z‖ * (M / stretchedExp b p (subsetDiam G Z)) :=
            mul_le_mul_of_nonneg_left hdiv (norm_nonneg _)
        _ = M * (‖Φ Z‖ / stretchedExp b p (subsetDiam G Z)) := by ring
    exact hsite.trans (mul_le_mul_of_nonneg_left (siteSltNorm_le_sltInteractionNorm G b p Φ z)
      (zero_le_one.trans hM_ge))
  · exact mul_nonneg (zero_le_one.trans hM_ge) (sltInteractionNorm_nonneg G b p Φ)

end SltNormAlgebra

/-! ### 3. Polynomial Moment Bound and SLT Commutator Norm Bounds -/

section SltMomentsAndComm

private lemma pow_mul_exp_neg_le {y : ℝ} (hy : 0 ≤ y) {N : ℕ} (hN : 1 ≤ N) :
    y ^ N * Real.exp (-y) ≤ (N : ℝ) ^ N := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hstep : y / (N : ℝ) ≤ Real.exp (y / (N : ℝ)) := by
    linarith [Real.add_one_le_exp (y / (N : ℝ))]
  have hpow : (y / (N : ℝ)) ^ N ≤ Real.exp y := by
    calc (y / (N : ℝ)) ^ N
        ≤ (Real.exp (y / (N : ℝ))) ^ N :=
          pow_le_pow_left₀ (div_nonneg hy hN_pos.le) hstep N
      _ = Real.exp ((N : ℝ) * (y / (N : ℝ))) := by rw [← Real.exp_nat_mul]
      _ = Real.exp y := by rw [mul_div_cancel₀ _ hN_pos.ne']
  rw [div_pow, div_le_iff₀ (pow_pos hN_pos N), mul_comm (Real.exp y)] at hpow
  calc y ^ N * Real.exp (-y)
      ≤ ((N : ℝ) ^ N * Real.exp y) * Real.exp (-y) :=
        mul_le_mul_of_nonneg_right hpow (Real.exp_pos _).le
    _ = (N : ℝ) ^ N * (Real.exp y * Real.exp (-y)) := by ring
    _ = (N : ℝ) ^ N := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]

private lemma poly_mul_exp_neg_rpow_le {D : ℕ} {Cvol δ p : ℝ} (hCvol : 0 ≤ Cvol)
    (hδ : 0 < δ) (hp : 0 < p) (m : ℕ) :
    ∃ M > 0, ∀ x : ℝ, 0 ≤ x →
      (1 + Cvol * x ^ D) ^ m * Real.exp (-δ * x ^ p) ≤ M := by
  let N : ℕ := Nat.ceil ((D * m : ℝ) / p) + 1
  have hN1 : 1 ≤ N := Nat.le_add_left 1 _
  have hNp : (D * m : ℝ) ≤ (N : ℝ) * p := by
    have h1 : (D * m : ℝ) / p ≤ (N : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr (Nat.le_succ _))
    exact (div_le_iff₀ hp).mp h1
  let M₁ : ℝ := (1 + Cvol) ^ m
  let M₂ : ℝ := M₁ * (N : ℝ) ^ N / δ ^ N
  have hM₁_pos : 0 < M₁ := pow_pos (by linarith) m
  refine ⟨max M₁ M₂, lt_max_of_lt_left hM₁_pos, fun x hx => ?_⟩
  by_cases hx1 : x ≤ 1
  · refine le_trans ?_ (le_max_left M₁ M₂)
    have hpowD : x ^ D ≤ 1 := pow_le_one₀ hx hx1
    have hbase : 1 + Cvol * x ^ D ≤ 1 + Cvol := by nlinarith
    have hexp : Real.exp (-δ * x ^ p) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      have hxp : 0 ≤ x ^ p := Real.rpow_nonneg hx p
      nlinarith
    calc (1 + Cvol * x ^ D) ^ m * Real.exp (-δ * x ^ p)
        ≤ M₁ * 1 := mul_le_mul (pow_le_pow_left₀ (by positivity) hbase m) hexp
          (Real.exp_pos _).le hM₁_pos.le
      _ = M₁ := mul_one _
  · push Not at hx1
    refine le_trans ?_ (le_max_right M₁ M₂)
    have h1xD : 1 ≤ x ^ D := one_le_pow₀ hx1.le
    have hbase : 1 + Cvol * x ^ D ≤ (1 + Cvol) * x ^ D := by nlinarith
    have hleft : (1 + Cvol * x ^ D) ^ m ≤ M₁ * x ^ (D * m) := by
      calc (1 + Cvol * x ^ D) ^ m
          ≤ ((1 + Cvol) * x ^ D) ^ m := pow_le_pow_left₀ (by positivity) hbase m
        _ = M₁ * x ^ (D * m) := by rw [mul_pow, ← pow_mul]
    have hpow_cmp : x ^ (D * m) ≤ (x ^ p) ^ N := by
      calc x ^ (D * m)
          = x ^ ((D * m : ℝ)) := by norm_cast
        _ ≤ x ^ ((N : ℝ) * p) := Real.rpow_le_rpow_of_exponent_le hx1.le hNp
        _ = x ^ (p * (N : ℝ)) := by rw [mul_comm]
        _ = (x ^ p) ^ (N : ℝ) := Real.rpow_mul hx p (N : ℝ)
        _ = (x ^ p) ^ N := Real.rpow_natCast _ N
    let y : ℝ := δ * x ^ p
    have hy : 0 ≤ y := mul_nonneg hδ.le (Real.rpow_nonneg hx p)
    have hyN : (x ^ p) ^ N * Real.exp (-δ * x ^ p) ≤ (N : ℝ) ^ N / δ ^ N := by
      have hxp_eq : x ^ p = y / δ := by simp [y, mul_div_cancel_left₀ _ hδ.ne']
      have hneg : -δ * x ^ p = -y := by simp [y]
      calc (x ^ p) ^ N * Real.exp (-δ * x ^ p)
          = (y / δ) ^ N * Real.exp (-y) := by rw [hneg, hxp_eq]
        _ = (y ^ N * Real.exp (-y)) / δ ^ N := by rw [div_pow, div_mul_eq_mul_div]
        _ ≤ (N : ℝ) ^ N / δ ^ N :=
            div_le_div_of_nonneg_right (pow_mul_exp_neg_le hy hN1) (pow_nonneg hδ.le N)
    calc (1 + Cvol * x ^ D) ^ m * Real.exp (-δ * x ^ p)
        ≤ (M₁ * (x ^ p) ^ N) * Real.exp (-δ * x ^ p) :=
          mul_le_mul_of_nonneg_right
            (hleft.trans (mul_le_mul_of_nonneg_left hpow_cmp hM₁_pos.le))
            (Real.exp_pos _).le
      _ = M₁ * ((x ^ p) ^ N * Real.exp (-δ * x ^ p)) := by ring
      _ ≤ M₁ * ((N : ℝ) ^ N / δ ^ N) := mul_le_mul_of_nonneg_left hyN hM₁_pos.le
      _ = M₂ := by simp [M₂, mul_div_assoc]

/-- Stretched-exponential polynomial moment bound on graphs of polynomial volume growth `(D, Cvol)`:
`|Z| ^ m * χ_{δ, p}(diam(Z)) ≤ M` for all `z ∈ Z`. -/
theorem stretchedExp_moment_bound {D : ℕ} {Cvol δ p : ℝ} (hCvol : 0 ≤ Cvol) (hδ : 0 < δ)
    (hp : 0 < p) (m : ℕ) :
    ∃ M > 0, ∀ {L : Type*} [Fintype L] (G : SimpleGraph L),
      IsVolumeGrowthGraph G D Cvol →
      ∀ (z : L) (Z : Finset L), z ∈ Z →
        (Z.card : ℝ) ^ m * stretchedExp δ p (subsetDiam G Z) ≤ M := by
  obtain ⟨M₀, hM₀_pos, hM₀⟩ := poly_mul_exp_neg_rpow_le (D := D) hCvol hδ hp m
  refine ⟨max M₀ ((1 + Cvol) ^ m), lt_max_of_lt_left hM₀_pos, fun G hvol z Z hz => ?_⟩
  rw [isVolumeGrowthGraph_def] at hvol
  let r : ℝ := subsetDiam G Z
  have hr_nonneg : 0 ≤ r := subsetDiam_nonneg G Z
  have hsub : Z ⊆ graphBall G r z := subset_graphBall_subsetDiam G hz
  have hcard_le : (Z.card : ℝ) ≤ ((graphBall G r z).card : ℝ) :=
    Nat.cast_le.mpr (Finset.card_le_card hsub)
  rcases eq_or_lt_of_le hr_nonneg with hr0 | hr_pos
  · refine le_trans ?_ (le_max_right M₀ ((1 + Cvol) ^ m))
    have hball1 : graphBall G r z ⊆ graphBall G 1 z := by
      intro y hy
      rw [mem_graphBall_iff] at hy ⊢
      linarith
    have hcard1 : (Z.card : ℝ) ≤ 1 + Cvol := by
      calc (Z.card : ℝ)
          ≤ ((graphBall G 1 z).card : ℝ) :=
            Nat.cast_le.mpr (Finset.card_le_card (hsub.trans hball1))
        _ ≤ 1 + Cvol * (1 : ℝ) ^ D := hvol z 1 zero_lt_one
        _ = 1 + Cvol := by simp
    have hchi0 : stretchedExp δ p r = 1 := by
      rw [← hr0]
      exact stretchedExp_zero δ hp
    rw [hchi0, mul_one]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) hcard1 m
  · refine le_trans ?_ (le_max_left M₀ ((1 + Cvol) ^ m))
    have hcard_r : (Z.card : ℝ) ≤ 1 + Cvol * r ^ D := hcard_le.trans (hvol z r hr_pos)
    calc (Z.card : ℝ) ^ m * stretchedExp δ p r
        ≤ (1 + Cvol * r ^ D) ^ m * stretchedExp δ p r :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hcard_r m)
            (stretchedExp_pos δ p r).le
      _ = (1 + Cvol * r ^ D) ^ m * Real.exp (-δ * r ^ p) := by rw [stretchedExp_def]
      _ ≤ M₀ := hM₀ r hr_nonneg

private lemma subsetDiam_union_le_of_not_disjoint {L : Type*} [DecidableEq L] {G : SimpleGraph L}
    (hG : G.Connected) {Z W : Finset L} (hnd : ¬Disjoint Z W) :
    subsetDiam G (Z ∪ W) ≤ subsetDiam G Z + subsetDiam G W := by
  obtain ⟨v, hvZ, hvW⟩ := Finset.not_disjoint_iff.mp hnd
  let dZ : ℕ := (Z ×ˢ Z).sup fun q : L × L => G.dist q.1 q.2
  let dW : ℕ := (W ×ˢ W).sup fun q : L × L => G.dist q.1 q.2
  have hleZ : ∀ {x y : L}, x ∈ Z → y ∈ Z → G.dist x y ≤ dZ := fun {x y} hx hy =>
    Finset.le_sup (b := (x, y)) (f := fun q : L × L => G.dist q.1 q.2)
      (Finset.mem_product.mpr ⟨hx, hy⟩)
  have hleW : ∀ {x y : L}, x ∈ W → y ∈ W → G.dist x y ≤ dW := fun {x y} hx hy =>
    Finset.le_sup (b := (x, y)) (f := fun q : L × L => G.dist q.1 q.2)
      (Finset.mem_product.mpr ⟨hx, hy⟩)
  have hsup : ((Z ∪ W) ×ˢ (Z ∪ W)).sup (fun q : L × L => G.dist q.1 q.2) ≤ dZ + dW := by
    rw [Finset.sup_le_iff]
    rintro ⟨x, y⟩ hxy
    rw [Finset.mem_product, Finset.mem_union, Finset.mem_union] at hxy
    rcases hxy with ⟨hxZ | hxW, hyZ | hyW⟩
    · exact (hleZ hxZ hyZ).trans (Nat.le_add_right _ _)
    · exact (hG.dist_triangle (u := x) (v := v) (w := y)).trans
        (Nat.add_le_add (hleZ hxZ hvZ) (hleW hvW hyW))
    · exact (hG.dist_triangle (u := x) (v := v) (w := y)).trans
        ((Nat.add_le_add (hleW hxW hvW) (hleZ hvZ hyZ)).trans_eq (Nat.add_comm dW dZ))
    · exact (hleW hxW hyW).trans (Nat.le_add_left _ _)
  rw [subsetDiam_def, subsetDiam_def, subsetDiam_def]
  exact_mod_cast hsup

private lemma stretchedExp_split {b b' p r : ℝ} :
    stretchedExp b p r = stretchedExp b' p r * stretchedExp (b - b') p r := by
  rw [stretchedExp_def, stretchedExp_def, stretchedExp_def, ← Real.exp_add]
  congr 1
  ring

private lemma sum_biUnion_le_of_nonneg {α β : Type*} [DecidableEq β] (s : Finset α)
    (t : α → Finset β) (f : β → ℝ) (hf : ∀ b, 0 ≤ f b) :
    ∑ b ∈ s.biUnion t, f b ≤ ∑ a ∈ s, ∑ b ∈ t a, f b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have h := Finset.sum_union_inter (s₁ := t a) (s₂ := s.biUnion t) (f := f)
    have hinter : 0 ≤ ∑ b ∈ t a ∩ s.biUnion t, f b := Finset.sum_nonneg fun b _ => hf b
    linarith

private lemma siteSltNorm_iCommInteraction_branch_le {L S : Type*} [Fintype L] [DecidableEq L]
    [Fintype S] [DecidableEq S] (G : SimpleGraph L) {b b' p M₀ : ℝ}
    (hb' : 0 ≤ b') (hbb' : b' ≤ b) (hp0 : 0 < p) (hM₀_pos : 0 < M₀)
    (hmom : ∀ (z : L) (Z : Finset L), z ∈ Z →
      (Z.card : ℝ) ^ 1 * stretchedExp (b - b') p (subsetDiam G Z) ≤ M₀)
    (Φ Ψ : Interaction ℂ L S) (z : L) :
    ∑ Z ∈ Finset.univ.filter (fun Z : Finset L => z ∈ Z),
      ∑ W ∈ Finset.univ.filter (fun W : Finset L => ¬Disjoint Z W),
        (‖Φ Z‖ / stretchedExp b' p (subsetDiam G Z)) *
          (‖Ψ W‖ / stretchedExp b' p (subsetDiam G W)) ≤
      M₀ * sltInteractionNorm G b p Φ * sltInteractionNorm G b p Ψ := by
  have hnn : ∀ W : Finset L, 0 ≤ ‖Ψ W‖ / stretchedExp b' p (subsetDiam G W) := fun _ =>
    div_nonneg (norm_nonneg _) (stretchedExp_pos b' p _).le
  have hinner : ∀ Z : Finset L,
      ∑ W ∈ Finset.univ.filter (fun W : Finset L => ¬Disjoint Z W),
        (‖Ψ W‖ / stretchedExp b' p (subsetDiam G W)) ≤
      (Z.card : ℝ) * sltInteractionNorm G b p Ψ := by
    intro Z
    have hsub : Finset.univ.filter (fun W : Finset L => ¬Disjoint Z W) ⊆
        Z.biUnion (fun x => Finset.univ.filter (fun W : Finset L => x ∈ W)) := fun W hW => by
      obtain ⟨x, hxZ, hxW⟩ := Finset.not_disjoint_iff.mp (Finset.mem_filter.mp hW).2
      exact Finset.mem_biUnion.mpr ⟨x, hxZ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxW⟩⟩
    calc ∑ W ∈ Finset.univ.filter (fun W : Finset L => ¬Disjoint Z W),
            (‖Ψ W‖ / stretchedExp b' p (subsetDiam G W))
        ≤ ∑ W ∈ Z.biUnion (fun x => Finset.univ.filter (fun W : Finset L => x ∈ W)),
            (‖Ψ W‖ / stretchedExp b' p (subsetDiam G W)) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => hnn _
      _ ≤ ∑ x ∈ Z, siteSltNorm G b' p Ψ x := by
          simpa only [siteSltNorm_def] using sum_biUnion_le_of_nonneg Z
            (fun x => Finset.univ.filter fun W : Finset L => x ∈ W) _ hnn
      _ ≤ ∑ _x ∈ Z, sltInteractionNorm G b p Ψ := Finset.sum_le_sum fun x _ =>
          (siteSltNorm_le_sltInteractionNorm G b' p Ψ x).trans
            (sltInteractionNorm_mono hb' hbb' hp0 le_rfl G Ψ)
      _ = (Z.card : ℝ) * sltInteractionNorm G b p Ψ := by rw [Finset.sum_const, nsmul_eq_mul]
  have houter :
      ∑ Z ∈ Finset.univ.filter (fun Z : Finset L => z ∈ Z),
        (‖Φ Z‖ / stretchedExp b' p (subsetDiam G Z)) * (Z.card : ℝ) ≤
      M₀ * sltInteractionNorm G b p Φ := by
    have hterm : ∀ Z ∈ Finset.univ.filter (fun Z : Finset L => z ∈ Z),
        (‖Φ Z‖ / stretchedExp b' p (subsetDiam G Z)) * (Z.card : ℝ) ≤
        M₀ * (‖Φ Z‖ / stretchedExp b p (subsetDiam G Z)) := by
      intro Z hZ
      have hsplit : (stretchedExp b' p (subsetDiam G Z))⁻¹ =
          (stretchedExp b p (subsetDiam G Z))⁻¹ * stretchedExp (b - b') p (subsetDiam G Z) := by
        rw [stretchedExp_split (b := b) (b' := b'), mul_inv, mul_assoc,
          inv_mul_cancel₀ (stretchedExp_pos _ _ _).ne', mul_one]
      calc (‖Φ Z‖ / stretchedExp b' p (subsetDiam G Z)) * (Z.card : ℝ)
          = (‖Φ Z‖ / stretchedExp b p (subsetDiam G Z)) *
              ((Z.card : ℝ) ^ 1 * stretchedExp (b - b') p (subsetDiam G Z)) := by
            rw [div_eq_mul_inv, hsplit, pow_one]; ring
        _ ≤ (‖Φ Z‖ / stretchedExp b p (subsetDiam G Z)) * M₀ :=
            mul_le_mul_of_nonneg_left (hmom z Z (Finset.mem_filter.mp hZ).2)
              (div_nonneg (norm_nonneg _) (stretchedExp_pos b p _).le)
        _ = M₀ * (‖Φ Z‖ / stretchedExp b p (subsetDiam G Z)) := by ring
    calc ∑ Z ∈ Finset.univ.filter (fun Z : Finset L => z ∈ Z),
            (‖Φ Z‖ / stretchedExp b' p (subsetDiam G Z)) * (Z.card : ℝ)
        ≤ ∑ Z ∈ Finset.univ.filter (fun Z : Finset L => z ∈ Z),
            M₀ * (‖Φ Z‖ / stretchedExp b p (subsetDiam G Z)) := Finset.sum_le_sum hterm
      _ = M₀ * siteSltNorm G b p Φ z := by rw [← Finset.mul_sum, siteSltNorm_def]
      _ ≤ M₀ * sltInteractionNorm G b p Φ :=
          mul_le_mul_of_nonneg_left (siteSltNorm_le_sltInteractionNorm G b p Φ z) hM₀_pos.le
  calc ∑ Z ∈ Finset.univ.filter (fun Z : Finset L => z ∈ Z),
          ∑ W ∈ Finset.univ.filter (fun W : Finset L => ¬Disjoint Z W),
            (‖Φ Z‖ / stretchedExp b' p (subsetDiam G Z)) *
              (‖Ψ W‖ / stretchedExp b' p (subsetDiam G W))
      = ∑ Z ∈ Finset.univ.filter (fun Z : Finset L => z ∈ Z),
          (‖Φ Z‖ / stretchedExp b' p (subsetDiam G Z)) *
            ∑ W ∈ Finset.univ.filter (fun W : Finset L => ¬Disjoint Z W),
              (‖Ψ W‖ / stretchedExp b' p (subsetDiam G W)) :=
        Finset.sum_congr rfl fun _ _ => (Finset.mul_sum _ _ _).symm
    _ ≤ ∑ Z ∈ Finset.univ.filter (fun Z : Finset L => z ∈ Z),
          (‖Φ Z‖ / stretchedExp b' p (subsetDiam G Z)) *
            ((Z.card : ℝ) * sltInteractionNorm G b p Ψ) :=
        Finset.sum_le_sum fun Z _ => mul_le_mul_of_nonneg_left (hinner Z)
          (div_nonneg (norm_nonneg _) (stretchedExp_pos b' p _).le)
    _ = (∑ Z ∈ Finset.univ.filter (fun Z : Finset L => z ∈ Z),
            (‖Φ Z‖ / stretchedExp b' p (subsetDiam G Z)) * (Z.card : ℝ)) *
          sltInteractionNorm G b p Ψ := by simp_rw [← mul_assoc]; rw [Finset.sum_mul]
    _ ≤ (M₀ * sltInteractionNorm G b p Φ) * sltInteractionNorm G b p Ψ :=
        mul_le_mul_of_nonneg_right houter (sltInteractionNorm_nonneg G b p Ψ)
    _ = M₀ * sltInteractionNorm G b p Φ * sltInteractionNorm G b p Ψ := by ring

/-- SLT norm bound for `iCommInteraction`: for `0 < b' < b` and `0 < p ≤ 1`,
`‖i [Φ, Ψ]‖_{b', p} ≤ C * ‖Φ‖_{b, p} * ‖Ψ‖_{b, p}` uniformly on graphs in `G(D, Cvol)`. -/
theorem sltInteractionNorm_iCommInteraction_le.{u, v} {D : ℕ} {Cvol b b' p : ℝ}
    (hCvol : 0 ≤ Cvol) (hb' : 0 < b') (hbb' : b' < b) (hp0 : 0 < p) (hp1 : p ≤ 1) :
    ∃ C > 0, ∀ {L : Type u} {S : Type v} [Fintype L] [DecidableEq L] [Nonempty L]
      [Fintype S] [DecidableEq S] (G : SimpleGraph L),
      G.Connected → IsVolumeGrowthGraph G D Cvol → ∀ Φ Ψ : Interaction ℂ L S,
      sltInteractionNorm G b' p (iCommInteraction Φ Ψ) ≤
        C * sltInteractionNorm G b p Φ * sltInteractionNorm G b p Ψ := by
  have hδ : 0 < b - b' := sub_pos.mpr hbb'
  obtain ⟨M₀, hM₀_pos, hmom⟩ := stretchedExp_moment_bound.{u} (D := D) hCvol hδ hp0 1
  refine ⟨4 * M₀, by positivity, fun {L S} _ _ _ _ _ G hG hvol Φ Ψ => ?_⟩
  let w : Interaction ℂ L S → Finset L → ℝ := fun Ξ Z =>
    ‖Ξ Z‖ / stretchedExp b' p (subsetDiam G Z)
  have hw_nn : ∀ Ξ Z, 0 ≤ w Ξ Z := fun Ξ Z =>
    div_nonneg (norm_nonneg _) (stretchedExp_pos b' p _).le
  have hsite : ∀ z : L,
      siteSltNorm G b' p (iCommInteraction Φ Ψ) z ≤
        4 * M₀ * sltInteractionNorm G b p Φ * sltInteractionNorm G b p Ψ := by
    intro z
    have hterm_U : ∀ U ∈ Finset.univ.filter (fun U : Finset L => z ∈ U),
        ‖iCommInteraction Φ Ψ U‖ / stretchedExp b' p (subsetDiam G U) ≤
          ∑ Z : Finset L, ∑ W : Finset L,
            (if Z ∪ W = U ∧ ¬Disjoint Z W then 2 * w Φ Z * w Ψ W else 0) := by
      intro U _
      rw [iCommInteraction_apply]
      have hnorm :
          ‖∑ Z ∈ U.powerset.attach, ∑ W ∈ U.powerset.attach,
            if Z.1 ∪ W.1 = U ∧ ¬Disjoint Z.1 W.1 then
              Complex.I • (inclusion (Finset.mem_powerset.1 Z.2) (Φ Z.1) *
                  inclusion (Finset.mem_powerset.1 W.2) (Ψ W.1) -
                inclusion (Finset.mem_powerset.1 W.2) (Ψ W.1) *
                  inclusion (Finset.mem_powerset.1 Z.2) (Φ Z.1))
            else 0‖ ≤
          ∑ Z ∈ U.powerset.attach, ∑ W ∈ U.powerset.attach,
            (if Z.1 ∪ W.1 = U ∧ ¬Disjoint Z.1 W.1 then 2 * ‖Φ Z.1‖ * ‖Ψ W.1‖ else 0) := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun Z _ =>
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun W _ => ?_))
        split_ifs
        · rw [norm_smul, Complex.norm_I, one_mul]
          have hmul : ∀ A B : Matrix (↥U → S) (↥U → S) ℂ, ‖A * B - B * A‖ ≤ 2 * ‖A‖ * ‖B‖ :=
            fun A B => (norm_sub_le _ _).trans
              ((add_le_add (Matrix.l2_opNorm_mul A B)
                (Matrix.l2_opNorm_mul B A)).trans_eq (by ring))
          exact (hmul _ _).trans (mul_le_mul (mul_le_mul_of_nonneg_left
            (l2_opNorm_inclusion_le _ _) zero_le_two) (l2_opNorm_inclusion_le _ _)
            (norm_nonneg _) (by positivity))
        · simp
      have hdiv_le :
          (∑ Z ∈ U.powerset.attach, ∑ W ∈ U.powerset.attach,
            if Z.1 ∪ W.1 = U ∧ ¬Disjoint Z.1 W.1 then 2 * ‖Φ Z.1‖ * ‖Ψ W.1‖ else 0) /
            stretchedExp b' p (subsetDiam G U) ≤
          ∑ Z ∈ U.powerset, ∑ W ∈ U.powerset,
            (if Z ∪ W = U ∧ ¬Disjoint Z W then 2 * w Φ Z * w Ψ W else 0) := by
        rw [Finset.sum_div, Finset.sum_attach U.powerset (fun Z =>
          (∑ W ∈ U.powerset.attach,
            if Z ∪ W.1 = U ∧ ¬Disjoint Z W.1 then 2 * ‖Φ Z‖ * ‖Ψ W.1‖ else 0) /
            stretchedExp b' p (subsetDiam G U))]
        refine Finset.sum_le_sum fun Z _ => ?_
        rw [Finset.sum_div, Finset.sum_attach U.powerset (fun W =>
          (if Z ∪ W = U ∧ ¬Disjoint Z W then 2 * ‖Φ Z‖ * ‖Ψ W‖ else 0) /
            stretchedExp b' p (subsetDiam G U))]
        refine Finset.sum_le_sum fun W _ => ?_
        split_ifs with hZW
        · have hdiam := hZW.1 ▸ subsetDiam_union_le_of_not_disjoint hG hZW.2
          have hchi := (stretchedExp_mul_le_stretchedExp_add hb'.le hp0.le hp1
            (subsetDiam_nonneg G Z) (subsetDiam_nonneg G W)).trans
            (stretchedExp_anti hb'.le hp0.le (subsetDiam_nonneg G U) hdiam)
          have hden := mul_pos (stretchedExp_pos b' p (subsetDiam G Z))
            (stretchedExp_pos b' p (subsetDiam G W))
          exact (div_le_div_of_nonneg_left (by positivity) hden hchi).trans_eq
            (by dsimp [w]; ring)
        · simp
      calc ‖iCommInteraction Φ Ψ U‖ / stretchedExp b' p (subsetDiam G U)
          ≤ (∑ Z ∈ U.powerset.attach, ∑ W ∈ U.powerset.attach,
              if Z.1 ∪ W.1 = U ∧ ¬Disjoint Z.1 W.1 then 2 * ‖Φ Z.1‖ * ‖Ψ W.1‖ else 0) /
              stretchedExp b' p (subsetDiam G U) :=
            div_le_div_of_nonneg_right hnorm (stretchedExp_pos b' p _).le
        _ ≤ _ := hdiv_le.trans_eq (sum_powerset_pair_ite U fun Z W => 2 * w Φ Z * w Ψ W)
    have hreidx :
        (∑ U ∈ Finset.univ.filter (fun U : Finset L => z ∈ U),
          ∑ Z : Finset L, ∑ W : Finset L,
            if Z ∪ W = U ∧ ¬Disjoint Z W then 2 * w Φ Z * w Ψ W else 0) =
        ∑ Z : Finset L, ∑ W : Finset L,
          if z ∈ Z ∪ W ∧ ¬Disjoint Z W then 2 * w Φ Z * w Ψ W else 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun Z _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun W _ => ?_
      by_cases hcond : z ∈ Z ∪ W ∧ ¬Disjoint Z W
      · rw [Finset.sum_eq_single (Z ∪ W)
          (fun U _ hUne => ite_eq_right_iff.mpr fun ⟨hEq, _⟩ => absurd hEq.symm hUne)
          (fun hnot => absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ (Z ∪ W), hcond.1⟩) hnot)]
        simp [hcond]
      · rw [Finset.sum_eq_zero fun U hU => ite_eq_right_iff.mpr fun ⟨hEq, hnd⟩ =>
            absurd ⟨hEq ▸ (Finset.mem_filter.mp hU).2, hnd⟩ hcond,
          ite_eq_right_iff.mpr fun h => absurd h hcond]
    have hsplit_union :
        (∑ Z : Finset L, ∑ W : Finset L,
          if z ∈ Z ∪ W ∧ ¬Disjoint Z W then 2 * w Φ Z * w Ψ W else 0) ≤
        2 * (∑ Z ∈ Finset.univ.filter (fun Z : Finset L => z ∈ Z),
              ∑ W ∈ Finset.univ.filter (fun W : Finset L => ¬Disjoint Z W), w Φ Z * w Ψ W) +
          2 * (∑ W ∈ Finset.univ.filter (fun W : Finset L => z ∈ W),
              ∑ Z ∈ Finset.univ.filter (fun Z : Finset L => ¬Disjoint W Z), w Ψ W * w Φ Z) := by
      have hterm_le : ∀ Z W : Finset L,
          (if z ∈ Z ∪ W ∧ ¬Disjoint Z W then 2 * w Φ Z * w Ψ W else 0) ≤
            (if z ∈ Z ∧ ¬Disjoint Z W then 2 * w Φ Z * w Ψ W else 0) +
              (if z ∈ W ∧ ¬Disjoint Z W then 2 * w Φ Z * w Ψ W else 0) := by
        intro Z W
        have hpos : 0 ≤ 2 * w Φ Z * w Ψ W := mul_nonneg (mul_nonneg zero_le_two (hw_nn _ _))
          (hw_nn _ _)
        by_cases hnd : ¬Disjoint Z W
        · by_cases hzZ : z ∈ Z <;> by_cases hzW : z ∈ W <;> simp [hzZ, hzW, hnd, hpos]
        · simp [hnd]
      have hsum1 :
          (∑ Z : Finset L, ∑ W : Finset L,
            if z ∈ Z ∧ ¬Disjoint Z W then 2 * w Φ Z * w Ψ W else 0) =
          2 * ∑ Z ∈ Finset.univ.filter (fun Z : Finset L => z ∈ Z),
              ∑ W ∈ Finset.univ.filter (fun W : Finset L => ¬Disjoint Z W), w Φ Z * w Ψ W := by
        rw [Finset.mul_sum, Finset.sum_filter]
        refine Finset.sum_congr rfl fun Z _ => ?_
        by_cases hzZ : z ∈ Z
        · simp only [hzZ, ↓reduceIte, Finset.mul_sum, Finset.sum_filter, true_and]
          exact Finset.sum_congr rfl fun W _ => by split_ifs <;> ring
        · simp [hzZ]
      have hsum2 :
          (∑ Z : Finset L, ∑ W : Finset L,
            if z ∈ W ∧ ¬Disjoint Z W then 2 * w Φ Z * w Ψ W else 0) =
          2 * ∑ W ∈ Finset.univ.filter (fun W : Finset L => z ∈ W),
              ∑ Z ∈ Finset.univ.filter (fun Z : Finset L => ¬Disjoint W Z), w Ψ W * w Φ Z := by
        rw [Finset.sum_comm, Finset.mul_sum, Finset.sum_filter]
        refine Finset.sum_congr rfl fun W _ => ?_
        by_cases hzW : z ∈ W
        · simp only [hzW, ↓reduceIte, Finset.mul_sum, Finset.sum_filter, true_and]
          refine Finset.sum_congr rfl fun Z _ => ?_
          by_cases hnd : Disjoint Z W
          · simp [hnd, hnd.symm]
          · simp only [hnd, not_false_eq_true, ↓reduceIte, disjoint_comm.not.mp hnd]; ring
        · simp [hzW]
      calc (∑ Z : Finset L, ∑ W : Finset L,
              if z ∈ Z ∪ W ∧ ¬Disjoint Z W then 2 * w Φ Z * w Ψ W else 0)
          ≤ ∑ Z : Finset L, ∑ W : Finset L,
              ((if z ∈ Z ∧ ¬Disjoint Z W then 2 * w Φ Z * w Ψ W else 0) +
                (if z ∈ W ∧ ¬Disjoint Z W then 2 * w Φ Z * w Ψ W else 0)) :=
            Finset.sum_le_sum fun Z _ => Finset.sum_le_sum fun W _ => hterm_le Z W
        _ = _ := by simp_rw [Finset.sum_add_distrib]; rw [hsum1, hsum2]
    have hbr1 := siteSltNorm_iCommInteraction_branch_le G hb'.le hbb'.le hp0 hM₀_pos
      (fun w Z hw => hmom G hvol w Z hw) Φ Ψ z
    have hbr2 := siteSltNorm_iCommInteraction_branch_le G hb'.le hbb'.le hp0 hM₀_pos
      (fun w Z hw => hmom G hvol w Z hw) Ψ Φ z
    calc siteSltNorm G b' p (iCommInteraction Φ Ψ) z
        ≤ ∑ U ∈ Finset.univ.filter (fun U : Finset L => z ∈ U),
            ∑ Z : Finset L, ∑ W : Finset L,
              if Z ∪ W = U ∧ ¬Disjoint Z W then 2 * w Φ Z * w Ψ W else 0 := by
          rw [siteSltNorm_def]; exact Finset.sum_le_sum hterm_U
      _ = ∑ Z : Finset L, ∑ W : Finset L,
            if z ∈ Z ∪ W ∧ ¬Disjoint Z W then 2 * w Φ Z * w Ψ W else 0 := hreidx
      _ ≤ _ := hsplit_union
      _ ≤ 2 * (M₀ * sltInteractionNorm G b p Φ * sltInteractionNorm G b p Ψ) +
            2 * (M₀ * sltInteractionNorm G b p Ψ * sltInteractionNorm G b p Φ) :=
          add_le_add (mul_le_mul_of_nonneg_left hbr1 zero_le_two)
            (mul_le_mul_of_nonneg_left hbr2 zero_le_two)
      _ = 4 * M₀ * sltInteractionNorm G b p Φ * sltInteractionNorm G b p Ψ := by ring
  rw [sltInteractionNorm_def]
  simp only [Finset.univ_nonempty, ↓reduceDIte, Finset.sup'_le_iff]
  exact fun z _ => hsite z

/-- SLT norm bound for `iCommInteraction` with improved exponent `p' < p` and arbitrary positive
output decay rate `b_out > 0`. -/
theorem sltInteractionNorm_iCommInteraction_rpow_lt_le.{u, v} {D : ℕ}
    {Cvol b₁ b₂ b_out p' p : ℝ} (hCvol : 0 ≤ Cvol) (hb₁ : 0 < b₁) (hb₂ : 0 < b₂)
    (hb_out : 0 < b_out) (hp'0 : 0 < p') (hp'p : p' < p) (hp1 : p ≤ 1) :
    ∃ C > 0, ∀ {L : Type u} {S : Type v} [Fintype L] [DecidableEq L] [Nonempty L]
      [Fintype S] [DecidableEq S] (G : SimpleGraph L),
      G.Connected → IsVolumeGrowthGraph G D Cvol → ∀ Φ Ψ : Interaction ℂ L S,
      sltInteractionNorm G b_out p' (iCommInteraction Φ Ψ) ≤
        C * sltInteractionNorm G b₁ p Φ * sltInteractionNorm G b₂ p Ψ := by
  obtain ⟨M₁, hM₁_ge, hM₁⟩ :=
    sltInteractionNorm_le_of_lt_rpow.{u, v} hp'0 hp'p hb₁ (show 0 ≤ 2 * b_out by positivity)
  obtain ⟨M₂, hM₂_ge, hM₂⟩ :=
    sltInteractionNorm_le_of_lt_rpow.{u, v} hp'0 hp'p hb₂ (show 0 ≤ 2 * b_out by positivity)
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := sltInteractionNorm_iCommInteraction_le.{u, v} (D := D) hCvol
    hb_out (by linarith : b_out < 2 * b_out) hp'0 (hp'p.le.trans hp1)
  refine ⟨C₀ * M₁ * M₂, by positivity, fun {L S} _ _ _ _ _ G hG hvol Φ Ψ => ?_⟩
  have h1 := hM₁ G Φ
  have h2 := hM₂ G Ψ
  have h0 := hC₀ G hG hvol Φ Ψ
  calc sltInteractionNorm G b_out p' (iCommInteraction Φ Ψ)
      ≤ C₀ * sltInteractionNorm G (2 * b_out) p' Φ * sltInteractionNorm G (2 * b_out) p' Ψ := h0
    _ ≤ C₀ * (M₁ * sltInteractionNorm G b₁ p Φ) * (M₂ * sltInteractionNorm G b₂ p Ψ) :=
        mul_le_mul
          (mul_le_mul_of_nonneg_left h1 hC₀_pos.le)
          h2 (sltInteractionNorm_nonneg G (2 * b_out) p' Ψ)
          (mul_nonneg hC₀_pos.le (mul_nonneg (zero_le_one.trans hM₁_ge)
            (sltInteractionNorm_nonneg G b₁ p Φ)))
    _ = C₀ * M₁ * M₂ * sltInteractionNorm G b₁ p Φ * sltInteractionNorm G b₂ p Ψ := by ring

end SltMomentsAndComm

/-! ### 4. Nested Matrix Commutators and SLT Operator-Norm Bounds -/

section IterCommMat

section Basic

variable {ι : Type*} [Fintype ι]

/-- Recursive nested matrix commutator `[A_{k-1}, [..., [A_0, O]...]]`, equal to `O` when
`k = 0`. -/
def iterCommMat : ∀ {k : ℕ}, (Fin k → Matrix ι ι ℂ) → Matrix ι ι ℂ → Matrix ι ι ℂ
  | 0, _, O => O
  | k + 1, A, O =>
      A (Fin.last k) * iterCommMat (fun j => A j.castSucc) O -
        iterCommMat (fun j => A j.castSucc) O * A (Fin.last k)

@[simp]
theorem iterCommMat_zero (A : Fin 0 → Matrix ι ι ℂ) (O : Matrix ι ι ℂ) :
    iterCommMat A O = O := by
  rfl

@[simp]
theorem iterCommMat_succ {k : ℕ} (A : Fin (k + 1) → Matrix ι ι ℂ) (O : Matrix ι ι ℂ) :
    iterCommMat A O =
      A (Fin.last k) * iterCommMat (fun j => A j.castSucc) O -
        iterCommMat (fun j => A j.castSucc) O * A (Fin.last k) := by
  rfl

@[simp]
theorem iterCommMat_zero_right : ∀ {k : ℕ} (A : Fin k → Matrix ι ι ℂ), iterCommMat A 0 = 0
  | 0, _ => rfl
  | _ + 1, A => by simp [iterCommMat_zero_right]

theorem iterCommMat_add_right :
    ∀ {k : ℕ} (A : Fin k → Matrix ι ι ℂ) (O₁ O₂ : Matrix ι ι ℂ),
      iterCommMat A (O₁ + O₂) = iterCommMat A O₁ + iterCommMat A O₂
  | 0, _, _, _ => rfl
  | _ + 1, A, O₁, O₂ => by
      simp only [iterCommMat_succ, iterCommMat_add_right, mul_add, add_mul]
      abel

theorem iterCommMat_smul_right :
    ∀ {k : ℕ} (A : Fin k → Matrix ι ι ℂ) (c : ℂ) (O : Matrix ι ι ℂ),
      iterCommMat A (c • O) = c • iterCommMat A O
  | 0, _, _, _ => rfl
  | _ + 1, A, c, O => by
      simp only [iterCommMat_succ, iterCommMat_smul_right, smul_sub, Matrix.mul_smul,
        Matrix.smul_mul]

private lemma comm_add_left_mat (A₁ A₂ B : Matrix ι ι ℂ) :
    (A₁ + A₂) * B - B * (A₁ + A₂) = (A₁ * B - B * A₁) + (A₂ * B - B * A₂) := by
  simp only [add_mul, mul_add]
  abel

private lemma comm_add_right_mat (A B₁ B₂ : Matrix ι ι ℂ) :
    A * (B₁ + B₂) - (B₁ + B₂) * A = (A * B₁ - B₁ * A) + (A * B₂ - B₂ * A) := by
  simp only [add_mul, mul_add]
  abel

private lemma comm_sum_left_mat {α : Type*} (s : Finset α) (f : α → Matrix ι ι ℂ)
    (B : Matrix ι ι ℂ) :
    (∑ a ∈ s, f a) * B - B * (∑ a ∈ s, f a) = ∑ a ∈ s, (f a * B - B * f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, comm_add_left_mat, ih]

private lemma comm_sum_right_mat {α : Type*} (A : Matrix ι ι ℂ) (s : Finset α)
    (f : α → Matrix ι ι ℂ) :
    A * (∑ a ∈ s, f a) - (∑ a ∈ s, f a) * A = ∑ a ∈ s, (A * f a - f a * A) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, comm_add_right_mat, ih]

/-- Multilinear expansion of `iterCommMat` over finite sums in each slot. -/
theorem iterCommMat_sum {α : Type*} :
    ∀ {k : ℕ} (s : Fin k → Finset α) (B : Fin k → α → Matrix ι ι ℂ) (O : Matrix ι ι ℂ),
      iterCommMat (fun j => ∑ a ∈ s j, B j a) O =
        ∑ z ∈ Fintype.piFinset s, iterCommMat (fun j => B j (z j)) O
  | 0, _, _, O => by simp
  | k + 1, s, B, O => by
    classical
    rw [iterCommMat_succ, comm_sum_left_mat,
      iterCommMat_sum (fun j : Fin k => s j.castSucc)]
    simp_rw [comm_sum_right_mat]
    rw [← Finset.sum_product']
    refine Finset.sum_bij'
      (fun p _ => Fin.snoc p.2 p.1)
      (fun z _ => (z (Fin.last k), fun j : Fin k => z j.castSucc))
      (fun p hp => by
        rw [Finset.mem_product, Fintype.mem_piFinset] at hp
        rw [Fintype.mem_piFinset]
        exact Fin.lastCases (by simpa using hp.1) (fun i => by simpa using hp.2 i))
      (fun z hz => by
        rw [Fintype.mem_piFinset] at hz
        rw [Finset.mem_product, Fintype.mem_piFinset]
        exact ⟨hz (Fin.last k), fun i => hz i.castSucc⟩)
      (fun _ _ => Prod.ext (by simp) (funext fun _ => by simp))
      (fun _ _ => funext fun j => Fin.lastCases (by simp) (fun _ => by simp) j)
      (fun _ _ => by simp only [iterCommMat_succ, Fin.snoc_last, Fin.snoc_castSucc])

/-- For Hermitian matrices `A` and `B`, `i [A, B]` is Hermitian. -/
theorem isHermitian_iComm {A B : Matrix ι ι ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    (Complex.I • (A * B - B * A)).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_sub,
    Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hA.eq, hB.eq,
    Complex.star_def, Complex.conj_I, neg_smul, ← smul_neg, neg_sub]

/-- For Hermitian inputs `A` and `O`, `(-i)^k • iterCommMat A O` is Hermitian. -/
theorem isHermitian_neg_I_pow_smul_iterCommMat :
    ∀ {k : ℕ} (A : Fin k → Matrix ι ι ℂ) (O : Matrix ι ι ℂ),
      (∀ j, (A j).IsHermitian) → O.IsHermitian →
      ((-Complex.I) ^ k • iterCommMat A O).IsHermitian
  | 0, _, O, _, hO => by simpa using hO
  | k + 1, A, O, hA, hO => by
    have ih := isHermitian_neg_I_pow_smul_iterCommMat
      (fun j => A j.castSucc) O (fun j => hA j.castSucc) hO
    have heq : (-Complex.I) ^ (k + 1) • iterCommMat A O =
        -(Complex.I • (A (Fin.last k) *
            ((-Complex.I) ^ k • iterCommMat (fun j => A j.castSucc) O) -
          ((-Complex.I) ^ k • iterCommMat (fun j => A j.castSucc) O) *
            A (Fin.last k))) := by
      simp only [iterCommMat_succ, pow_succ', mul_smul, neg_smul, smul_sub,
        Matrix.mul_smul, Matrix.smul_mul]
      abel
    rw [heq]
    exact (isHermitian_iComm (hA (Fin.last k)) ih).neg

end Basic

section SltBound

private lemma norm_iterCommMat_le {ι : Type*} [Fintype ι] [DecidableEq ι] :
    ∀ {k : ℕ} (A : Fin k → Matrix ι ι ℂ) (O : Matrix ι ι ℂ),
      ‖iterCommMat A O‖ ≤ (2 : ℝ) ^ k * (∏ j : Fin k, ‖A j‖) * ‖O‖
  | 0, _, O => by simp
  | k + 1, A, O => by
    rw [iterCommMat_succ]
    have hcomm : ∀ X Y : Matrix ι ι ℂ, ‖X * Y - Y * X‖ ≤ 2 * ‖X‖ * ‖Y‖ := fun X Y =>
      (norm_sub_le _ _).trans ((add_le_add (Matrix.l2_opNorm_mul X Y)
        (Matrix.l2_opNorm_mul Y X)).trans_eq (by ring))
    calc ‖A (Fin.last k) * iterCommMat (fun j => A j.castSucc) O -
            iterCommMat (fun j => A j.castSucc) O * A (Fin.last k)‖
        ≤ 2 * ‖A (Fin.last k)‖ * ‖iterCommMat (fun j => A j.castSucc) O‖ := hcomm _ _
      _ ≤ 2 * ‖A (Fin.last k)‖ *
            ((2 : ℝ) ^ k * (∏ j : Fin k, ‖A j.castSucc‖) * ‖O‖) :=
          mul_le_mul_of_nonneg_left (norm_iterCommMat_le _ _)
            (mul_nonneg zero_le_two (norm_nonneg _))
      _ = (2 : ℝ) ^ (k + 1) * (∏ j : Fin (k + 1), ‖A j‖) * ‖O‖ := by
          rw [pow_succ', Fin.prod_univ_castSucc]
          ring

private lemma iterCommMat_inclusion_mem_range {L S : Type*} [Fintype L] [DecidableEq L]
    [Fintype S] [DecidableEq S] :
    ∀ {k : ℕ} {X : Finset L} (hX : X ⊆ Finset.univ) (O₀ : Matrix (X → S) (X → S) ℂ)
      (Z : Fin k → Finset L) (Ψ : ∀ l : Fin k, Matrix (Z l → S) (Z l → S) ℂ),
      ∃ M : Matrix ((X ∪ Finset.univ.biUnion Z : Finset L) → S)
          ((X ∪ Finset.univ.biUnion Z : Finset L) → S) ℂ,
        iterCommMat (fun l => inclusion (Finset.subset_univ (Z l)) (Ψ l)) (inclusion hX O₀) =
          inclusion (Finset.subset_univ _) M
  | 0, _, _, O₀, _, _ => ⟨inclusion Finset.subset_union_left O₀, by
      rw [iterCommMat_zero, inclusion_inclusion]⟩
  | k + 1, X, hX, O₀, Z, Ψ => by
    let Z' : Fin k → Finset L := fun j => Z j.castSucc
    let Ψ' : ∀ j : Fin k, Matrix (Z' j → S) (Z' j → S) ℂ := fun j => Ψ j.castSucc
    obtain ⟨M', hM'⟩ := iterCommMat_inclusion_mem_range hX O₀ Z' Ψ'
    have h_prev : X ∪ Finset.univ.biUnion Z' ⊆ X ∪ Finset.univ.biUnion Z :=
      Finset.union_subset_union_right fun x hx => by
        obtain ⟨j, _, hxj⟩ := Finset.mem_biUnion.mp hx
        exact Finset.mem_biUnion.mpr ⟨j.castSucc, Finset.mem_univ _, hxj⟩
    have h_last : Z (Fin.last k) ⊆ X ∪ Finset.univ.biUnion Z :=
      (Finset.subset_biUnion_of_mem Z (Finset.mem_univ (Fin.last k))).trans
        Finset.subset_union_right
    refine ⟨inclusion h_last (Ψ (Fin.last k)) * inclusion h_prev M' -
        inclusion h_prev M' * inclusion h_last (Ψ (Fin.last k)), ?_⟩
    rw [iterCommMat_succ]
    change inclusion (Finset.subset_univ (Z (Fin.last k))) (Ψ (Fin.last k)) *
        iterCommMat (fun j => inclusion (Finset.subset_univ (Z' j)) (Ψ' j)) (inclusion hX O₀) -
      iterCommMat (fun j => inclusion (Finset.subset_univ (Z' j)) (Ψ' j)) (inclusion hX O₀) *
        inclusion (Finset.subset_univ (Z (Fin.last k))) (Ψ (Fin.last k)) = _
    rw [hM']
    simp only [map_sub, map_mul, inclusion_inclusion]

private lemma iterCommMat_inclusion_eq_zero_of_disjoint {L S : Type*} [Fintype L] [DecidableEq L]
    [Fintype S] [DecidableEq S] :
    ∀ {k : ℕ} {X : Finset L} (hX : X ⊆ Finset.univ) (O₀ : Matrix (X → S) (X → S) ℂ)
      (Z : Fin k → Finset L) (Ψ : ∀ l : Fin k, Matrix (Z l → S) (Z l → S) ℂ) {l : Fin k},
      Disjoint (Z l) (X ∪ (Finset.univ.filter fun j : Fin k => j < l).biUnion Z) →
      iterCommMat (fun j => inclusion (Finset.subset_univ (Z j)) (Ψ j)) (inclusion hX O₀) = 0
  | 0, _, _, _, _, _, l, _ => l.elim0
  | k + 1, X, hX, O₀, Z, Ψ, l, hdisj => by
    let Z' : Fin k → Finset L := fun j => Z j.castSucc
    let Ψ' : ∀ j : Fin k, Matrix (Z' j → S) (Z' j → S) ℂ := fun j => Ψ j.castSucc
    refine Fin.lastCases ?_ ?_ l hdisj
    · intro hdisj_last
      have hfilter : (Finset.univ.filter fun j : Fin (k + 1) => j < Fin.last k).biUnion Z =
          Finset.univ.biUnion Z' := by
        ext x; simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, Z']
        exact ⟨fun ⟨j, hj, hxj⟩ => ⟨⟨j.1, hj⟩, hxj⟩,
          fun ⟨i, hxi⟩ => ⟨i.castSucc, Fin.castSucc_lt_last i, hxi⟩⟩
      rw [hfilter] at hdisj_last
      obtain ⟨M', hM'⟩ := iterCommMat_inclusion_mem_range hX O₀ Z' Ψ'
      rw [iterCommMat_succ]
      change inclusion (Finset.subset_univ (Z (Fin.last k))) (Ψ (Fin.last k)) *
          iterCommMat (fun j => inclusion (Finset.subset_univ (Z' j)) (Ψ' j)) (inclusion hX O₀) -
        iterCommMat (fun j => inclusion (Finset.subset_univ (Z' j)) (Ψ' j)) (inclusion hX O₀) *
          inclusion (Finset.subset_univ (Z (Fin.last k))) (Ψ (Fin.last k)) = 0
      rw [hM']
      exact sub_eq_zero.mpr (commute_inclusion_inclusion (Finset.subset_univ _)
        (Finset.subset_univ _) hdisj_last _ _).eq
    · intro i hdisj_cast
      have hfilter : (Finset.univ.filter fun j : Fin (k + 1) => j < i.castSucc).biUnion Z =
          (Finset.univ.filter fun m : Fin k => m < i).biUnion Z' := by
        ext x; simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, Z']
        exact ⟨fun ⟨j, hj, hxj⟩ => ⟨⟨j.1, Nat.lt_trans hj i.2⟩, hj, hxj⟩,
          fun ⟨m, hm, hxm⟩ => ⟨m.castSucc, Fin.castSucc_lt_castSucc_iff.mpr hm, hxm⟩⟩
      rw [hfilter] at hdisj_cast
      have hinner := iterCommMat_inclusion_eq_zero_of_disjoint hX O₀ Z' Ψ' hdisj_cast
      rw [iterCommMat_succ]
      change inclusion (Finset.subset_univ (Z (Fin.last k))) (Ψ (Fin.last k)) *
          iterCommMat (fun j => inclusion (Finset.subset_univ (Z' j)) (Ψ' j)) (inclusion hX O₀) -
        iterCommMat (fun j => inclusion (Finset.subset_univ (Z' j)) (Ψ' j)) (inclusion hX O₀) *
          inclusion (Finset.subset_univ (Z (Fin.last k))) (Ψ (Fin.last k)) = 0
      rw [hinner, mul_zero, zero_mul, sub_self]

private lemma card_union_biUnion_le {L : Type*} [DecidableEq L] {X : Finset L} (hX : 1 ≤ X.card) :
    ∀ {r : ℕ} (Z : Fin r → Finset L), (∀ j : Fin r, 1 ≤ (Z j).card) →
      ((X ∪ Finset.univ.biUnion Z).card : ℝ) ≤
        (2 : ℝ) ^ r * (X.card : ℝ) * ∏ j : Fin r, ((Z j).card : ℝ)
  | 0, _, _ => by simp
  | m + 1, Z, hZ => by
    have hsplit : X ∪ Finset.univ.biUnion Z =
        (X ∪ Finset.univ.biUnion (fun j : Fin m => Z j.castSucc)) ∪ Z (Fin.last m) := by
      ext x; simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and]
      exact ⟨fun h => h.elim (fun hx => Or.inl (Or.inl hx)) fun ⟨j, hxj⟩ =>
        Fin.lastCases Or.inr (fun i hxi => Or.inl (Or.inr ⟨i, hxi⟩)) j hxj,
        fun h => h.elim (fun h' => h'.elim Or.inl fun ⟨i, hxi⟩ => Or.inr ⟨i.castSucc, hxi⟩)
          fun hlast => Or.inr ⟨Fin.last m, hlast⟩⟩
    let S_m := X ∪ Finset.univ.biUnion (fun j : Fin m => Z j.castSucc)
    have hSm : 0 < S_m.card := hX.trans (Finset.card_le_card Finset.subset_union_left)
    have hlast : 0 < (Z (Fin.last m)).card := hZ (Fin.last m)
    have hunion_nat : (S_m ∪ Z (Fin.last m)).card ≤ 2 * S_m.card * (Z (Fin.last m)).card := by
      have hu := Finset.card_union_le S_m (Z (Fin.last m))
      have h1 := Nat.le_mul_of_pos_right S_m.card hlast
      have h2 := Nat.le_mul_of_pos_left (Z (Fin.last m)).card hSm
      linarith
    have ih := card_union_biUnion_le hX (fun j : Fin m => Z j.castSucc) (fun j => hZ j.castSucc)
    have h1 : ((X ∪ Finset.univ.biUnion Z).card : ℝ) ≤
        2 * (S_m.card : ℝ) * ((Z (Fin.last m)).card : ℝ) := by
      rw [hsplit]; exact_mod_cast hunion_nat
    exact (h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ih zero_le_two)
      (Nat.cast_nonneg _))).trans_eq (by rw [pow_succ', Fin.prod_univ_castSucc]; ring)

private def PrefixChain {L : Type*} [DecidableEq L] (X : Finset L) {r : ℕ}
    (Z : Fin r → Finset L) : Prop :=
  ∀ l : Fin r, ¬Disjoint (Z l) (X ∪ (Finset.univ.filter fun j : Fin r => j < l).biUnion Z)

private lemma prefixChain_snoc_iff {L : Type*} [DecidableEq L] (X : Finset L) {m : ℕ}
    (Z' : Fin m → Finset L) (U : Finset L) :
    PrefixChain X (Fin.snoc Z' U) ↔
      PrefixChain X Z' ∧ ¬Disjoint U (X ∪ Finset.univ.biUnion Z') := by
  have hfl : (Finset.univ.filter fun j : Fin (m + 1) => j < Fin.last m).biUnion (Fin.snoc Z' U) =
      Finset.univ.biUnion Z' := by
    ext x; simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun ⟨j, hj, hxj⟩ => ⟨⟨j.1, hj⟩, ?_⟩,
      fun ⟨q, hxq⟩ => ⟨q.castSucc, Fin.castSucc_lt_last q, by simpa using hxq⟩⟩
    have heq : j = (⟨j.1, hj⟩ : Fin m).castSucc := Fin.ext rfl
    rwa [heq, Fin.snoc_castSucc] at hxj
  have hfc : ∀ i : Fin m,
      (Finset.univ.filter fun j : Fin (m + 1) => j < i.castSucc).biUnion (Fin.snoc Z' U) =
      (Finset.univ.filter fun q : Fin m => q < i).biUnion Z' := fun i => by
    ext x; simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun ⟨j, hj, hxj⟩ => ⟨⟨j.1, Nat.lt_trans hj i.2⟩, hj, ?_⟩, fun ⟨q, hq, hxq⟩ =>
      ⟨q.castSucc, Fin.castSucc_lt_castSucc_iff.mpr hq, by simpa using hxq⟩⟩
    have heq : j = (⟨j.1, Nat.lt_trans hj i.2⟩ : Fin m).castSucc := Fin.ext rfl
    rwa [heq, Fin.snoc_castSucc] at hxj
  exact ⟨fun h => ⟨fun i => by simpa [Fin.snoc_castSucc, hfc i] using h i.castSucc,
      by simpa [Fin.snoc_last, hfl] using h (Fin.last m)⟩,
    fun ⟨hp, hl⟩ l => Fin.lastCases (by rwa [Fin.snoc_last, hfl])
      (fun i => by rw [Fin.snoc_castSucc, hfc i]; exact hp i) l⟩

private lemma split_prefixChain_weight_sum {L : Type*} [Fintype L] [DecidableEq L]
    {X : Finset L} {m k : ℕ}
    [DecidablePred (PrefixChain X (r := m))] [DecidablePred (PrefixChain X (r := m + 1))]
    (w : Fin (m + 1) → Finset L → ℝ) :
    (∑ Z ∈ Finset.univ.filter (PrefixChain X),
      (∏ j : Fin (m + 1), w j (Z j)) * (∏ j : Fin (m + 1), ((Z j).card : ℝ) ^ (k - (m + 1)))) =
    ∑ Z' ∈ Finset.univ.filter (PrefixChain X),
      ((∏ j : Fin m, w j.castSucc (Z' j)) * (∏ j : Fin m, ((Z' j).card : ℝ) ^ (k - (m + 1)))) *
      ∑ U ∈ Finset.univ.filter (fun U => ¬Disjoint U (X ∪ Finset.univ.biUnion Z')),
        w (Fin.last m) U * (U.card : ℝ) ^ (k - (m + 1)) := by
  classical
  symm; simp_rw [Finset.mul_sum]
  refine (Finset.sum_sigma' (β := ℝ) _ _ _).trans (Finset.sum_bij'
    (fun (p : Σ _ : Fin m → Finset L, Finset L) _ => Fin.snoc p.1 p.2)
    (fun Z _ => ⟨fun j : Fin m => Z j.castSucc, Z (Fin.last m)⟩)
    (fun p hp => by
      rw [Finset.mem_sigma, Finset.mem_filter, Finset.mem_filter] at hp
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (prefixChain_snoc_iff X p.1 p.2).mpr ⟨hp.1.2, hp.2.2⟩⟩)
    (fun Z hZ => by
      rw [Finset.mem_filter] at hZ
      have hsnoc : Fin.snoc (fun j : Fin m => Z j.castSucc) (Z (Fin.last m)) = Z :=
        funext fun j => Fin.lastCases (by simp) (fun _ => by simp) j
      rw [← hsnoc, prefixChain_snoc_iff] at hZ
      exact Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hZ.2.1⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hZ.2.2⟩⟩)
    (fun _ _ => Sigma.ext (funext fun _ => by simp) (by simp))
    (fun _ _ => funext fun j => Fin.lastCases (by simp) (fun _ => by simp) j)
    (fun _ _ => by simp only [Fin.prod_univ_castSucc, Fin.snoc_last, Fin.snoc_castSucc]; ring))

private lemma inner_prefixChain_norm_le {L S : Type*} [Fintype L] [DecidableEq L]
    [Fintype S] [DecidableEq S] (G : SimpleGraph L) {b p M₀ : ℝ}
    (hM₀_pos : 0 < M₀) {k m : ℕ} (hm1 : m + 1 ≤ k)
    (hmom : ∀ (z : L) (Z : Finset L), z ∈ Z →
      (Z.card : ℝ) ^ k * stretchedExp b p (subsetDiam G Z) ≤ M₀)
    {X : Finset L} (hX : 1 ≤ X.card) (Ψ : Interaction ℂ L S)
    (Z' : Fin m → Finset L) (hZ' : PrefixChain X Z') :
    (∑ U ∈ Finset.univ.filter (fun U => ¬Disjoint U (X ∪ Finset.univ.biUnion Z')),
      ‖Ψ U‖ * (U.card : ℝ) ^ (k - (m + 1))) ≤
    ((2 : ℝ) ^ k * M₀) * (X.card : ℝ) * sltInteractionNorm G b p Ψ *
      ∏ j : Fin m, ((Z' j).card : ℝ) := by
  classical
  let S_prev := X ∪ Finset.univ.biUnion Z'
  have hsub : Finset.univ.filter (fun U : Finset L => ¬Disjoint U S_prev) ⊆
      S_prev.biUnion (fun z => Finset.univ.filter (fun U : Finset L => z ∈ U)) := fun U hU => by
    obtain ⟨_, z, hzU, hzS⟩ := (Finset.mem_filter.mp hU).imp_right Finset.not_disjoint_iff.mp
    exact Finset.mem_biUnion.mpr ⟨z, hzS, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzU⟩⟩
  have hterm : ∀ z ∈ S_prev, ∀ U ∈ Finset.univ.filter (fun U : Finset L => z ∈ U),
      ‖Ψ U‖ * (U.card : ℝ) ^ (k - (m + 1)) ≤
        (‖Ψ U‖ / stretchedExp b p (subsetDiam G U)) * M₀ := fun z _ U hU => by
    rw [Finset.mem_filter] at hU
    have hU1 : (1 : ℝ) ≤ (U.card : ℝ) := Nat.one_le_cast.mpr (Finset.card_pos.mpr ⟨z, hU.2⟩)
    have hpos : 0 < stretchedExp b p (subsetDiam G U) := stretchedExp_pos b p _
    have hmomU : stretchedExp b p (subsetDiam G U) * (U.card : ℝ) ^ (k - (m + 1)) ≤ M₀ :=
      ((mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hU1 (Nat.sub_le k (m + 1))) hpos.le).trans_eq
        (by ring)).trans (hmom z U hU.2)
    rw [show ‖Ψ U‖ * (U.card : ℝ) ^ (k - (m + 1)) =
      (‖Ψ U‖ / stretchedExp b p (subsetDiam G U)) *
        (stretchedExp b p (subsetDiam G U) * (U.card : ℝ) ^ (k - (m + 1))) by
      rw [← mul_assoc, div_mul_cancel₀ _ hpos.ne']]
    exact mul_le_mul_of_nonneg_left hmomU (div_nonneg (norm_nonneg _) hpos.le)
  have hsum_U :
      (∑ U ∈ Finset.univ.filter (fun U : Finset L => ¬Disjoint U S_prev),
        ‖Ψ U‖ * (U.card : ℝ) ^ (k - (m + 1))) ≤
        (S_prev.card : ℝ) * (sltInteractionNorm G b p Ψ * M₀) := by
    have hnn : ∀ U : Finset L, 0 ≤ ‖Ψ U‖ * (U.card : ℝ) ^ (k - (m + 1)) := fun _ =>
      mul_nonneg (norm_nonneg _) (pow_nonneg (Nat.cast_nonneg _) _)
    refine ((Finset.sum_le_sum_of_subset_of_nonneg hsub fun U _ _ => hnn U).trans
      (sum_biUnion_le_of_nonneg S_prev _ _ hnn)).trans ((Finset.sum_le_sum fun z hz => ?_).trans_eq
        (by rw [Finset.sum_const, nsmul_eq_mul]))
    refine ((Finset.sum_le_sum fun U hU => hterm z hz U hU).trans_eq
      (Finset.sum_mul ..).symm).trans (mul_le_mul_of_nonneg_right ?_ hM₀_pos.le)
    exact (le_of_eq (siteSltNorm_def G b p Ψ z).symm).trans
      (siteSltNorm_le_sltInteractionNorm G b p Ψ z)
  have hZ'_card : ∀ j : Fin m, 1 ≤ (Z' j).card := fun j => by
    obtain ⟨z, hz, _⟩ := Finset.not_disjoint_iff.mp (hZ' j)
    exact Finset.card_pos.mpr ⟨z, hz⟩
  have hS_prev_card : (S_prev.card : ℝ) ≤
      (2 : ℝ) ^ k * (X.card : ℝ) * ∏ j : Fin m, ((Z' j).card : ℝ) :=
    (card_union_biUnion_le hX Z' hZ'_card).trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two (Nat.le_of_succ_le hm1))
          (Nat.cast_nonneg _)) (Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _))
  exact (hsum_U.trans (mul_le_mul_of_nonneg_right hS_prev_card
    (mul_nonneg (sltInteractionNorm_nonneg G b p _) hM₀_pos.le))).trans_eq (by ring)

private lemma sum_prefixChain_norm_le {L S : Type*} [Fintype L] [DecidableEq L]
    [Fintype S] [DecidableEq S] (G : SimpleGraph L) {b p M₀ : ℝ}
    (hM₀_pos : 0 < M₀) {k : ℕ}
    (hmom : ∀ (z : L) (Z : Finset L), z ∈ Z →
      (Z.card : ℝ) ^ k * stretchedExp b p (subsetDiam G Z) ≤ M₀)
    {X : Finset L} (hX : 1 ≤ X.card) :
    ∀ {r : ℕ}, r ≤ k → [DecidablePred (PrefixChain X (r := r))] →
      ∀ (Φ : Fin r → Interaction ℂ L S),
      ∑ Z ∈ Finset.univ.filter (PrefixChain X),
        (∏ j : Fin r, ‖Φ j (Z j)‖) * (∏ j : Fin r, ((Z j).card : ℝ) ^ (k - r)) ≤
      ((2 : ℝ) ^ k * M₀) ^ r * (X.card : ℝ) ^ r * ∏ j : Fin r, sltInteractionNorm G b p (Φ j)
  | 0, _, _, _ => by
    have huniv : (Finset.univ.filter (PrefixChain X) : Finset (Fin 0 → Finset L)) = Finset.univ :=
      Finset.filter_true_of_mem fun _ _ l => l.elim0
    rw [huniv]; simp
  | m + 1, hm1, _, Φ => by
    classical
    let Φ' : Fin m → Interaction ℂ L S := fun j => Φ j.castSucc
    have hexp : k - (m + 1) + 1 = k - m := by omega
    have hstep :
        (∑ Z ∈ Finset.univ.filter (PrefixChain X),
          (∏ j : Fin (m + 1), ‖Φ j (Z j)‖) *
            (∏ j : Fin (m + 1), ((Z j).card : ℝ) ^ (k - (m + 1)))) ≤
        ((2 : ℝ) ^ k * M₀) * (X.card : ℝ) * sltInteractionNorm G b p (Φ (Fin.last m)) *
          ∑ Z' ∈ Finset.univ.filter (PrefixChain X),
            (∏ j : Fin m, ‖Φ' j (Z' j)‖) * (∏ j : Fin m, ((Z' j).card : ℝ) ^ (k - m)) := by
      rw [split_prefixChain_weight_sum (fun j U => ‖Φ j U‖), Finset.mul_sum]
      refine Finset.sum_le_sum fun Z' hZ' => ?_
      refine (mul_le_mul_of_nonneg_left (inner_prefixChain_norm_le G hM₀_pos hm1 hmom hX
        (Φ (Fin.last m)) Z' (Finset.mem_filter.mp hZ').2)
        (mul_nonneg (Finset.prod_nonneg fun _ _ => norm_nonneg _)
          (Finset.prod_nonneg fun _ _ => pow_nonneg (Nat.cast_nonneg _) _))).trans_eq ?_
      have hprod : (∏ j : Fin m, ((Z' j).card : ℝ) ^ (k - (m + 1))) *
          (∏ j : Fin m, ((Z' j).card : ℝ)) = ∏ j : Fin m, ((Z' j).card : ℝ) ^ (k - m) := by
        rw [← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun j _ => by rw [← pow_succ, hexp]
      rw [← hprod]; ring
    have ih := sum_prefixChain_norm_le G hM₀_pos hmom hX (Nat.le_of_succ_le hm1) Φ'
    have hcoeff_nn : 0 ≤ ((2 : ℝ) ^ k * M₀) * (X.card : ℝ) *
        sltInteractionNorm G b p (Φ (Fin.last m)) :=
      mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg zero_le_two _) hM₀_pos.le)
        (Nat.cast_nonneg _)) (sltInteractionNorm_nonneg G b p _)
    exact (hstep.trans (mul_le_mul_of_nonneg_left ih hcoeff_nn)).trans_eq
      (by rw [pow_succ', pow_succ', Fin.prod_univ_castSucc]; dsimp [Φ']; ring)

/-- Volume-independent operator-norm bound for nested commutators of `(b, p)`-SLT Hamiltonians
with a local observable `A` supported on `X ⊆ Finset.univ`:
`‖iterCommMat (fun l => (Φ l).localHamiltonian Finset.univ) (inclusion hX A)‖ ≤`
`C_k * (∏ l, sltInteractionNorm G b p (Φ l)) * ‖A‖ * |X| ^ k`. -/
theorem norm_iterCommMat_slt_le.{u, v} {D k : ℕ} {Cvol b p : ℝ}
    (hCvol : 0 ≤ Cvol) (hb : 0 < b) (hp0 : 0 < p) :
    ∃ C_k > 0, ∀ {L : Type u} {S : Type v} [Fintype L] [DecidableEq L]
      [Fintype S] [DecidableEq S] (G : SimpleGraph L),
      G.Connected → IsVolumeGrowthGraph G D Cvol →
      ∀ (Φ : Fin k → Interaction ℂ L S)
        {X : Finset L} (hX : X ⊆ Finset.univ) (A : Matrix (X → S) (X → S) ℂ),
      ‖iterCommMat (fun l => (Φ l).localHamiltonian Finset.univ) (inclusion hX A)‖ ≤
        C_k * (∏ l : Fin k, sltInteractionNorm G b p (Φ l)) * ‖A‖ * (X.card : ℝ) ^ k := by
  cases k with
  | zero =>
    refine ⟨1, zero_lt_one, fun {L S} _ _ _ _ G _ _ Φ {X} hX A => ?_⟩
    simp only [iterCommMat_zero, Finset.univ_eq_empty, Finset.prod_empty, pow_zero, one_mul,
      mul_one]
    exact l2_opNorm_inclusion_le hX A
  | succ k' =>
    let k := k' + 1
    obtain ⟨M₀, hM₀_pos, hmom⟩ := stretchedExp_moment_bound.{u} (D := D) hCvol hb hp0 k
    let C_k : ℝ := (2 : ℝ) ^ k * ((2 : ℝ) ^ k * M₀) ^ k
    have hCk_pos : 0 < C_k := by positivity
    refine ⟨C_k, hCk_pos, fun {L S} _ _ _ _ G _ hvol Φ {X} hX A => ?_⟩
    classical
    let term : (Fin k → Finset L) → Matrix (↥(Finset.univ : Finset L) → S)
        (↥(Finset.univ : Finset L) → S) ℂ := fun Z =>
      iterCommMat (fun j => inclusion (Finset.subset_univ (Z j)) (Φ j (Z j))) (inclusion hX A)
    have hexpand :
        iterCommMat (fun l => (Φ l).localHamiltonian Finset.univ) (inclusion hX A) =
        ∑ Z ∈ Finset.univ.filter (PrefixChain X), term Z := by
      have hH : (fun l => (Φ l).localHamiltonian Finset.univ) =
          fun l => ∑ U ∈ (Finset.univ : Finset (Finset L)),
            inclusion (Finset.subset_univ U) (Φ l U) :=
        funext fun l => localHamiltonian_univ_eq_sum_univ (Φ l)
      have hpi : Fintype.piFinset (fun _ : Fin k => (Finset.univ : Finset (Finset L))) =
          Finset.univ := by ext Z; simp
      have hzero : (∑ Z ∈ Finset.univ.filter (fun Z => ¬PrefixChain X Z), term Z) = 0 :=
        Finset.sum_eq_zero fun Z hZ => by
          have hnot := (Finset.mem_filter.mp hZ).2
          dsimp [PrefixChain] at hnot; rw [not_forall] at hnot
          obtain ⟨l, hl⟩ := hnot; rw [not_not] at hl
          exact iterCommMat_inclusion_eq_zero_of_disjoint hX A Z (fun j => Φ j (Z j)) hl
      rw [hH, iterCommMat_sum, hpi, ← Finset.sum_filter_add_sum_filter_not Finset.univ
        (PrefixChain X) term, hzero, add_zero]
    by_cases hX_empty : X = ∅
    · subst hX_empty
      have hchain_empty : Finset.univ.filter (PrefixChain (∅ : Finset L) (r := k)) = ∅ := by
        rw [Finset.filter_eq_empty_iff]; intro Z _ hZ; have hzero := hZ ⟨0, Nat.succ_pos k'⟩
        have hfe : (Finset.univ.filter fun j : Fin k => j < ⟨0, Nat.succ_pos k'⟩) = ∅ :=
          Finset.filter_eq_empty_iff.mpr fun j _ => not_lt.mpr (Nat.zero_le j.1)
        rw [hfe, Finset.biUnion_empty, Finset.union_empty] at hzero
        exact hzero (disjoint_empty_right _)
      rw [hexpand, hchain_empty, Finset.sum_empty, norm_zero]
      exact mul_nonneg (mul_nonneg (mul_nonneg hCk_pos.le
        (Finset.prod_nonneg fun _ _ => sltInteractionNorm_nonneg G b p _))
        (norm_nonneg _)) (pow_nonneg (Nat.cast_nonneg _) _)
    · have hX_card : 1 ≤ X.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hX_empty)
      have hterm_norm : ∀ Z : Fin k → Finset L,
          ‖term Z‖ ≤ (2 : ℝ) ^ k * ‖A‖ * ∏ j : Fin k, ‖Φ j (Z j)‖ := fun Z => by
        have hprod :
            (∏ j : Fin k, ‖inclusion (Finset.subset_univ (Z j)) (Φ j (Z j))‖) ≤
              ∏ j : Fin k, ‖Φ j (Z j)‖ :=
          Finset.prod_le_prod₀ (fun j _ => norm_nonneg _)
            (fun j _ => l2_opNorm_inclusion_le (Finset.subset_univ (Z j)) (Φ j (Z j)))
        exact ((norm_iterCommMat_le _ _).trans (mul_le_mul
          (mul_le_mul_of_nonneg_left hprod (pow_nonneg zero_le_two _))
          (l2_opNorm_inclusion_le hX A) (norm_nonneg _)
          (mul_nonneg (pow_nonneg zero_le_two _)
            (Finset.prod_nonneg fun _ _ => norm_nonneg _)))).trans_eq (by ring)
      have hprefix := sum_prefixChain_norm_le G hM₀_pos (fun z Z hz => hmom G hvol z Z hz)
        hX_card (r := k) le_rfl Φ
      simp only [Nat.sub_self, pow_zero, Finset.prod_const_one, mul_one] at hprefix
      rw [hexpand]
      exact (((norm_sum_le _ _).trans (Finset.sum_le_sum fun Z _ => hterm_norm Z)).trans
        ((le_of_eq (Finset.mul_sum ..).symm).trans
          (mul_le_mul_of_nonneg_left hprefix
            (mul_nonneg (pow_nonneg zero_le_two _) (norm_nonneg _))))).trans_eq
        (by dsimp [C_k]; ring)

end SltBound

end IterCommMat

end PaperLib.QuantumSpin
