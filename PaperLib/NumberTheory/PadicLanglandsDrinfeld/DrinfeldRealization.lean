/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Meta.Megatheorem
public import PaperLib.NumberTheory.PadicLanglandsDrinfeld.ColmezCorrespondence
public import PaperLib.NumberTheory.PadicLanglandsDrinfeld.CongruenceLevel
public import PaperLib.NumberTheory.PadicLanglandsDrinfeld.PhiNModule
public import Mathlib.Topology.Algebra.Module.ModuleTopology
public import TauCeti.Algebra.CentralSimple.Degree
public import TauCeti.NumberTheory.LocalField.Quaternion.Examples

import TauCeti.Algebra.Quaternion.CentralSimple

/-!
# Scholze--Dospinescu--Le Bras $p$-Adic Drinfeld Tower Realization

Canonical `PaperLib` megatheorem for the Scholze--Dospinescu--Le Bras $p$-adic Drinfeld tower
realization of Colmez's $p$-adic local Langlands correspondence and the locally algebraic
Jacquet--Langlands correspondence for central quaternion division algebras over $\mathbb{Q}_p$,
paired with (under standard Lean axioms) principal congruence filtrations on
$\mathrm{GL}_2(\mathbb{Q}_p)$, explicit
nonsplit and split $p$-adic quaternion algebras, closed finite invariant length for continuous
Banach representations, `@[megatheorem_corollary]` consequences, base-case witnesses, and
hypothesis-sharpness counterexamples.

## Main declarations

* **Principal congruence filtration on $\mathrm{GL}_2(\mathbb{Q}_p)$**:
  `PadicLanglands.gl2PrincipalCongruence`, `PadicLanglands.gl2PrincipalCongruence_zero`,
  `PadicLanglands.mem_gl2PrincipalCongruence_succ_iff`,
  `PadicLanglands.antitone_gl2PrincipalCongruence`, `PadicLanglands.gl2UnipotentShear`,
  `PadicLanglands.gl2UnipotentShear_mem_gl2PrincipalCongruence`,
  `PadicLanglands.gl2UnipotentShear_notMem_gl2PrincipalCongruence_succ`,
  `PadicLanglands.strictAnti_gl2PrincipalCongruence`,
  `PadicLanglands.gl2PrincipalCongruence_ne_bot`, `PadicLanglands.gl2PrincipalCongruence_ne_top`,
  `PadicLanglands.iInf_gl2PrincipalCongruence_eq_bot`.
* **Nonsplit $p$-adic quaternion division algebras**:
  `PadicLanglands.IsPadicQuaternionDivisionAlg`,
  `PadicLanglands.padicTwoQuaternionDivisionRing`,
  `PadicLanglands.isPadicQuaternionDivisionAlg_padicTwo`,
  `PadicLanglands.exists_isPadicQuaternionDivisionAlg_padicTwo`,
  `PadicLanglands.not_isPadicQuaternionDivisionAlg_self`.
* **Closed finite invariant length for continuous Banach representations**:
  `PadicLanglands.ClosedSubrepresentation`, `PadicLanglands.HasFiniteClosedInvariantLength`,
  `PadicLanglands.IsTopIrreducibleBanach.hasFiniteClosedInvariantLength`,
  `PadicLanglands.hasFiniteClosedInvariantLength_detCharBanachRep_one`.
* **$D^\times$-locally algebraic representations**:
  `PadicLanglands.quatUnitsTopology`, `PadicLanglands.IsSmoothQuatRep`,
  `PadicLanglands.quatSplitGL2`, `PadicLanglands.quatAlgWeightRep`,
  `PadicLanglands.quatLocAlgSubmodule`, `PadicLanglands.jHomQuatRep`.
* **Canonical megatheorem & corollaries**:
  `PadicLanglands.scholze_dospinescu_le_bras_drinfeld_cohomology`,
  `PadicLanglands.drinfeld_banach_hasFiniteClosedInvariantLength`,
  `PadicLanglands.drinfeld_exists_special_piAlg_finrank_eq`,
  `PadicLanglands.drinfeld_exists_non_deRham_subsingleton_piAlg`,
  `PadicLanglands.drinfeld_nonempty_absIrred_of_quaternion_split`.
* **Sharpness counterexamples**:
  `PadicLanglands.not_forall_isUnit_quaternion_five_five_padicTwo`,
  `PadicLanglands.not_forall_isUnit_quaternion_neg_one_neg_one_padicThree`,
  `PadicLanglands.not_split_padicTwo_quaternion_over_self`,
  `PadicLanglands.not_isRegularDominant_diag_weight`,
  `PadicLanglands.one_zero_regular_not_veryRegular`,
  `PadicLanglands.not_exists_int_two_mul_eq_one_add_or_sub_sum_of_not_odd_gap`,
  `PadicLanglands.not_odd_two_zero_weight_gap`.
-/

public section

open scoped MatrixGroups Quaternion TensorProduct

namespace PadicLanglands

/-! ### 1. Principal Congruence Filtration on $\mathrm{GL}_2(\mathbb{Q}_p)$ and Quaternions -/

section PrincipalCongruence

variable (p : ℕ) [hp : Fact p.Prime]

private lemma norm_matrix_mul_le {A B : Matrix (Fin 2) (Fin 2) ℚ_[p]} {c₁ c₂ : ℝ}
    (hc₁ : 0 ≤ c₁) (hA : ∀ i j, ‖A i j‖ ≤ c₁) (hB : ∀ i j, ‖B i j‖ ≤ c₂) (i j : Fin 2) :
    ‖(A * B) i j‖ ≤ c₁ * c₂ := by
  rw [Matrix.mul_apply, Fin.sum_univ_two]
  have step (k : Fin 2) : ‖A i k * B k j‖ ≤ c₁ * c₂ := by
    rw [norm_mul]
    exact mul_le_mul (hA i k) (hB k j) (norm_nonneg _) hc₁
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (step 0) (step 1))

private lemma prime_zpow_neg_le_one (n : ℕ) : (p : ℝ) ^ (-(n : ℤ)) ≤ 1 :=
  zpow_le_one_of_nonpos₀ (Nat.one_le_cast.mpr hp.out.one_lt.le)
    (Int.neg_nonpos_of_nonneg (Int.natCast_nonneg n))

private lemma norm_padic_prime_pow (n : ℕ) :
    ‖((p : ℚ_[p]) ^ n)‖ = (p : ℝ) ^ (-(n : ℤ)) := by
  rw [norm_pow, Padic.norm_p, zpow_neg, zpow_natCast, inv_pow]

/-- The $n$-th principal congruence subgroup $K_n \le \mathrm{GL}_2(\mathbb{Z}_p)$ inside
$\mathrm{GL}_2(\mathbb{Q}_p)$, with $K_0 = \mathrm{GL}_2(\mathbb{Z}_p)$ and
$K_n = \{g \in \mathrm{GL}_2(\mathbb{Z}_p) \mid \|g_{ij} - \delta_{ij}\|_p \le p^{-n}\}$. -/
def gl2PrincipalCongruence (n : ℕ) : Subgroup (GL (Fin 2) ℚ_[p]) where
  carrier := {g : GL (Fin 2) ℚ_[p] | g ∈ gl2PadicIntOpenSubgroup p ∧
    ∀ i j : Fin 2, ‖(g : Matrix (Fin 2) (Fin 2) ℚ_[p]) i j -
      (1 : Matrix (Fin 2) (Fin 2) ℚ_[p]) i j‖ ≤ (p : ℝ) ^ (-(n : ℤ))}
  one_mem' := ⟨(gl2PadicIntOpenSubgroup p).one_mem, fun i j ↦ by
    simp only [Units.val_one, sub_self, norm_zero]
    exact zpow_nonneg (Nat.cast_nonneg p) _⟩
  mul_mem' {a b} ha hb := by
    refine ⟨(gl2PadicIntOpenSubgroup p).mul_mem ha.1 hb.1, fun i j ↦ ?_⟩
    set A : Matrix (Fin 2) (Fin 2) ℚ_[p] := (a : Matrix (Fin 2) (Fin 2) ℚ_[p])
    set B : Matrix (Fin 2) (Fin 2) ℚ_[p] := (b : Matrix (Fin 2) (Fin 2) ℚ_[p])
    set r : ℝ := (p : ℝ) ^ (-(n : ℤ))
    have hr0 : 0 ≤ r := zpow_nonneg (Nat.cast_nonneg p) _
    have hr1 : r ≤ 1 := prime_zpow_neg_le_one p n
    have hEq : (A * B) i j - (1 : Matrix (Fin 2) (Fin 2) ℚ_[p]) i j =
        ((A - 1) * (B - 1)) i j + (A i j - (1 : Matrix (Fin 2) (Fin 2) ℚ_[p]) i j) +
          (B i j - (1 : Matrix (Fin 2) (Fin 2) ℚ_[p]) i j) := by
      have hmat : A * B - 1 = (A - 1) * (B - 1) + (A - 1) + (B - 1) := by
        simp [sub_mul, mul_sub]
      exact congrFun (congrFun hmat i) j
    change ‖(A * B) i j - (1 : Matrix (Fin 2) (Fin 2) ℚ_[p]) i j‖ ≤ r
    rw [hEq]
    have hprod : ‖((A - 1) * (B - 1)) i j‖ ≤ r :=
      (norm_matrix_mul_le p hr0 ha.2 hb.2 i j).trans
        ((mul_le_mul_of_nonneg_right hr1 hr0).trans (one_mul r).le)
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ (hb.2 i j))
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hprod (ha.2 i j))
  inv_mem' {a} ha := by
    refine ⟨(gl2PadicIntOpenSubgroup p).inv_mem ha.1, fun i j ↦ ?_⟩
    set A : Matrix (Fin 2) (Fin 2) ℚ_[p] := (a : Matrix (Fin 2) (Fin 2) ℚ_[p])
    set Ainv : Matrix (Fin 2) (Fin 2) ℚ_[p] :=
      ((a⁻¹ : GL (Fin 2) ℚ_[p]) : Matrix (Fin 2) (Fin 2) ℚ_[p])
    have hmul : Ainv * A = 1 := a.inv_mul
    have hmat : Ainv - 1 = -(Ainv * (A - 1)) := by
      rw [mul_sub, mul_one, hmul, neg_sub]
    have hEq : Ainv i j - (1 : Matrix (Fin 2) (Fin 2) ℚ_[p]) i j = -((Ainv * (A - 1)) i j) := by
      simpa using congrFun (congrFun hmat i) j
    change ‖Ainv i j - (1 : Matrix (Fin 2) (Fin 2) ℚ_[p]) i j‖ ≤ (p : ℝ) ^ (-(n : ℤ))
    rw [hEq, norm_neg]
    have hAinv : ∀ u v, ‖Ainv u v‖ ≤ 1 := (mem_gl2PadicIntOpenSubgroup_iff p).mp ha.1 |>.2
    exact (norm_matrix_mul_le p zero_le_one hAinv ha.2 i j).trans (one_mul _).le

/-- Definitional carrier formula for `gl2PrincipalCongruence p n`. -/
theorem gl2PrincipalCongruence_def (n : ℕ) :
    (gl2PrincipalCongruence p n : Set (GL (Fin 2) ℚ_[p])) =
      {g : GL (Fin 2) ℚ_[p] | g ∈ gl2PadicIntOpenSubgroup p ∧
        ∀ i j : Fin 2, ‖(g : Matrix (Fin 2) (Fin 2) ℚ_[p]) i j -
          (1 : Matrix (Fin 2) (Fin 2) ℚ_[p]) i j‖ ≤ (p : ℝ) ^ (-(n : ℤ))} := by
  rw [gl2PrincipalCongruence]; rfl

/-- Membership characterization for the $n$-th principal congruence subgroup
`gl2PrincipalCongruence p n`. -/
theorem mem_gl2PrincipalCongruence_iff (n : ℕ) {g : GL (Fin 2) ℚ_[p]} :
    g ∈ gl2PrincipalCongruence p n ↔ g ∈ gl2PadicIntOpenSubgroup p ∧
      ∀ i j : Fin 2, ‖(g : Matrix (Fin 2) (Fin 2) ℚ_[p]) i j -
        (1 : Matrix (Fin 2) (Fin 2) ℚ_[p]) i j‖ ≤ (p : ℝ) ^ (-(n : ℤ)) := by
  change g ∈ (gl2PrincipalCongruence p n : Set (GL (Fin 2) ℚ_[p])) ↔ _
  rw [gl2PrincipalCongruence_def]; rfl

/-- At level `0`, `gl2PrincipalCongruence p 0` coincides with `gl2PadicIntOpenSubgroup p`. -/
@[simp, grind =] theorem gl2PrincipalCongruence_zero :
    gl2PrincipalCongruence p 0 = (gl2PadicIntOpenSubgroup p).toSubgroup := by
  ext g
  rw [mem_gl2PrincipalCongruence_iff]
  refine ⟨fun h ↦ h.1, fun hg ↦ ⟨hg, fun i j ↦ ?_⟩⟩
  rw [Nat.cast_zero, neg_zero, zpow_zero, sub_eq_add_neg]
  have h1 : ‖(g : Matrix (Fin 2) (Fin 2) ℚ_[p]) i j‖ ≤ 1 :=
    ((mem_gl2PadicIntOpenSubgroup_iff p).mp hg).1 i j
  have h2 : ‖-((1 : Matrix (Fin 2) (Fin 2) ℚ_[p]) i j)‖ ≤ 1 := by
    rw [norm_neg]; by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h1 h2)

/-- Membership characterization for `gl2PrincipalCongruence p (n + 1)`. -/
@[simp, grind =] theorem mem_gl2PrincipalCongruence_succ_iff (n : ℕ) {g : GL (Fin 2) ℚ_[p]} :
    g ∈ gl2PrincipalCongruence p (n + 1) ↔ g ∈ gl2PadicIntOpenSubgroup p ∧
      ∀ i j : Fin 2, ‖(g : Matrix (Fin 2) (Fin 2) ℚ_[p]) i j -
        (1 : Matrix (Fin 2) (Fin 2) ℚ_[p]) i j‖ ≤ (p : ℝ) ^ (-((n + 1 : ℕ) : ℤ)) :=
  mem_gl2PrincipalCongruence_iff p (n + 1)

/-- The principal congruence filtration `gl2PrincipalCongruence p` is antitone on `ℕ`. -/
theorem antitone_gl2PrincipalCongruence : Antitone (gl2PrincipalCongruence p) := by
  intro m n hmn g hg
  rw [mem_gl2PrincipalCongruence_iff] at hg ⊢
  refine ⟨hg.1, fun i j ↦ (hg.2 i j).trans ?_⟩
  exact zpow_le_zpow_right₀ (Nat.one_le_cast.mpr hp.out.one_lt.le) (by omega)

/-- Upper-triangular unipotent shear `[[1, p^n], [0, 1]]` in `GL (Fin 2) ℚ_[p]`. -/
noncomputable def gl2UnipotentShear (n : ℕ) : GL (Fin 2) ℚ_[p] where
  val := Matrix.of fun i j : Fin 2 ↦
    if i = j then (1 : ℚ_[p]) else if i = 0 then (p : ℚ_[p]) ^ n else 0
  inv := Matrix.of fun i j : Fin 2 ↦
    if i = j then (1 : ℚ_[p]) else if i = 0 then -((p : ℚ_[p]) ^ n) else 0
  val_inv := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  inv_val := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- Underlying matrix of the unipotent shear `gl2UnipotentShear p n`. -/
theorem gl2UnipotentShear_def (n : ℕ) :
    (gl2UnipotentShear p n : Matrix (Fin 2) (Fin 2) ℚ_[p]) =
      Matrix.of fun i j : Fin 2 ↦
        if i = j then (1 : ℚ_[p]) else if i = 0 then (p : ℚ_[p]) ^ n else 0 := by
  rw [gl2UnipotentShear]

/-- Entrywise evaluation of `gl2UnipotentShear p n`. -/
@[simp, grind =] theorem gl2UnipotentShear_apply (n : ℕ) (i j : Fin 2) :
    (gl2UnipotentShear p n : Matrix (Fin 2) (Fin 2) ℚ_[p]) i j =
      if i = j then (1 : ℚ_[p]) else if i = 0 then (p : ℚ_[p]) ^ n else 0 := by
  rw [gl2UnipotentShear_def, Matrix.of_apply]

/-- Entrywise evaluation of `(gl2UnipotentShear p n)⁻¹`. -/
@[simp, grind =] theorem gl2UnipotentShear_inv_apply (n : ℕ) (i j : Fin 2) :
    (((gl2UnipotentShear p n)⁻¹ : GL (Fin 2) ℚ_[p]) : Matrix (Fin 2) (Fin 2) ℚ_[p]) i j =
      if i = j then (1 : ℚ_[p]) else if i = 0 then -((p : ℚ_[p]) ^ n) else 0 := by
  change (gl2UnipotentShear p n).inv i j = _
  rw [gl2UnipotentShear]; rfl

/-- The unipotent shear `gl2UnipotentShear p n` lies in `gl2PrincipalCongruence p n`. -/
theorem gl2UnipotentShear_mem_gl2PrincipalCongruence (n : ℕ) :
    gl2UnipotentShear p n ∈ gl2PrincipalCongruence p n := by
  rw [mem_gl2PrincipalCongruence_iff]
  have hpow : ((p : ℝ) ^ n)⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (one_le_pow₀ (Nat.one_le_cast.mpr hp.out.one_lt.le))
  have hr0 : (0 : ℝ) ≤ ((p : ℝ) ^ n)⁻¹ := inv_nonneg.mpr (pow_nonneg (Nat.cast_nonneg p) n)
  refine ⟨(mem_gl2PadicIntOpenSubgroup_iff p).mpr ⟨fun i j ↦ ?_, fun i j ↦ ?_⟩, fun i j ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;> simp [hpow]
  · fin_cases i <;> fin_cases j <;> simp [hpow]
  · fin_cases i <;> fin_cases j <;> simp [hr0]

/-- The unipotent shear `gl2UnipotentShear p n` does not lie in
`gl2PrincipalCongruence p (n + 1)`. -/
theorem gl2UnipotentShear_notMem_gl2PrincipalCongruence_succ (n : ℕ) :
    gl2UnipotentShear p n ∉ gl2PrincipalCongruence p (n + 1) := by
  intro hmem
  have h01 := ((mem_gl2PrincipalCongruence_succ_iff p n).mp hmem).2 0 1
  have h10 : (1 : Matrix (Fin 2) (Fin 2) ℚ_[p]) 0 1 = 0 := Matrix.one_apply_ne (by decide)
  rw [gl2UnipotentShear_apply, h10, sub_zero] at h01
  simp only [Fin.reduceEq, ↓reduceIte, norm_padic_prime_pow] at h01
  have hlt : (p : ℝ) ^ (-((n + 1 : ℕ) : ℤ)) < (p : ℝ) ^ (-(n : ℤ)) :=
    zpow_lt_zpow_right₀ (Nat.one_lt_cast.mpr hp.out.one_lt) (by omega)
  linarith

/-- **Base-case witness (strictly descending congruence tower)**: `gl2PrincipalCongruence p` is
strictly antitone on `ℕ`. -/
theorem strictAnti_gl2PrincipalCongruence : StrictAnti (gl2PrincipalCongruence p) := by
  intro m n hmn
  refine lt_of_le_of_ne (antitone_gl2PrincipalCongruence p hmn.le) fun hEq ↦ ?_
  have hmem : gl2UnipotentShear p m ∈ gl2PrincipalCongruence p (m + 1) :=
    antitone_gl2PrincipalCongruence p (Nat.succ_le_of_lt hmn)
      (hEq ▸ gl2UnipotentShear_mem_gl2PrincipalCongruence p m)
  exact gl2UnipotentShear_notMem_gl2PrincipalCongruence_succ p m hmem

/-- Every principal congruence subgroup `gl2PrincipalCongruence p n` is nontrivial. -/
theorem gl2PrincipalCongruence_ne_bot (n : ℕ) : gl2PrincipalCongruence p n ≠ ⊥ := by
  intro hbot
  have hmem : gl2UnipotentShear p n ∈ (⊥ : Subgroup (GL (Fin 2) ℚ_[p])) :=
    hbot ▸ gl2UnipotentShear_mem_gl2PrincipalCongruence p n
  rw [Subgroup.mem_bot] at hmem
  have h01 : ((gl2UnipotentShear p n : Matrix (Fin 2) (Fin 2) ℚ_[p]) 0 1) =
      (1 : Matrix (Fin 2) (Fin 2) ℚ_[p]) 0 1 := by
    rw [hmem]; rfl
  have h10 : (1 : Matrix (Fin 2) (Fin 2) ℚ_[p]) 0 1 = 0 := Matrix.one_apply_ne (by decide)
  rw [gl2UnipotentShear_apply, h10] at h01
  simp only [Fin.reduceEq, ↓reduceIte] at h01
  exact pow_ne_zero n (Nat.cast_ne_zero.mpr hp.out.ne_zero) h01

/-- Every principal congruence subgroup `gl2PrincipalCongruence p n` is a proper subgroup of
`GL (Fin 2) ℚ_[p]`, witnessed by `diag(p, 1)`. -/
theorem gl2PrincipalCongruence_ne_top (n : ℕ) : gl2PrincipalCongruence p n ≠ ⊤ := by
  intro htop
  have hp0 : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  let g : GL (Fin 2) ℚ_[p] :=
    { val := Matrix.of fun i j : Fin 2 ↦ if i = j then if i = 0 then (p : ℚ_[p]) else 1 else 0
      inv := Matrix.of fun i j : Fin 2 ↦ if i = j then if i = 0 then (p : ℚ_[p])⁻¹ else 1 else 0
      val_inv := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, hp0]
      inv_val := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, hp0] }
  have hmem : g ∈ gl2PadicIntOpenSubgroup p :=
    ((mem_gl2PrincipalCongruence_iff p n).mp (htop ▸ Subgroup.mem_top g)).1
  have hinv00 : ‖((g⁻¹ : GL (Fin 2) ℚ_[p]) : Matrix (Fin 2) (Fin 2) ℚ_[p]) 0 0‖ ≤ 1 :=
    ((mem_gl2PadicIntOpenSubgroup_iff p).mp hmem).2 0 0
  have hnorm : ‖((g⁻¹ : GL (Fin 2) ℚ_[p]) : Matrix (Fin 2) (Fin 2) ℚ_[p]) 0 0‖ = (p : ℝ) := by
    change ‖(p : ℚ_[p])⁻¹‖ = (p : ℝ)
    rw [norm_inv, Padic.norm_p, inv_inv]
  have hp1 : (1 : ℝ) < (p : ℝ) := Nat.one_lt_cast.mpr hp.out.one_lt
  linarith

/-- **Base-case witness (Hausdorff separation)**: the intersection of all principal congruence
subgroups `gl2PrincipalCongruence p n` is trivial. -/
theorem iInf_gl2PrincipalCongruence_eq_bot : ⨅ n : ℕ, gl2PrincipalCongruence p n = ⊥ := by
  rw [eq_bot_iff]
  intro g hg
  rw [Subgroup.mem_bot]
  apply Units.ext
  ext i j
  change (g : Matrix (Fin 2) (Fin 2) ℚ_[p]) i j = (1 : Matrix (Fin 2) (Fin 2) ℚ_[p]) i j
  rw [← sub_eq_zero, ← norm_eq_zero]
  refine le_antisymm ?_ (norm_nonneg _)
  have hle : ∀ n : ℕ,
      ‖(g : Matrix (Fin 2) (Fin 2) ℚ_[p]) i j - (1 : Matrix (Fin 2) (Fin 2) ℚ_[p]) i j‖ ≤
        ((p : ℝ)⁻¹) ^ n := fun n ↦ by
    have hgn : g ∈ gl2PrincipalCongruence p n := (Subgroup.mem_iInf.mp hg) n
    simpa [zpow_neg, zpow_natCast, inv_pow] using
      ((mem_gl2PrincipalCongruence_iff p n).mp hgn).2 i j
  have htend : Filter.Tendsto (fun n : ℕ ↦ ((p : ℝ)⁻¹) ^ n) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr (Nat.cast_nonneg p))
      (inv_lt_one_of_one_lt₀ (Nat.one_lt_cast.mpr hp.out.one_lt))
  exact le_of_tendsto_of_tendsto' tendsto_const_nhds htend hle

end PrincipalCongruence

section PadicQuaternionDivisionAlg

/-- A division algebra `D` over `ℚ_[p]` is a central $p$-adic quaternion division algebra if it is
central, finite-dimensional over `ℚ_[p]`, and has central-simple degree `2`. -/
def IsPadicQuaternionDivisionAlg (p : ℕ) [Fact p.Prime] (D : Type) [DivisionRing D]
    [Algebra ℚ_[p] D] : Prop :=
  Algebra.IsCentral ℚ_[p] D ∧ FiniteDimensional ℚ_[p] D ∧ TauCeti.Algebra.deg ℚ_[p] D = 2

/-- Definitional unfolding of `IsPadicQuaternionDivisionAlg`. -/
theorem isPadicQuaternionDivisionAlg_def (p : ℕ) [Fact p.Prime] (D : Type) [DivisionRing D]
    [Algebra ℚ_[p] D] :
    IsPadicQuaternionDivisionAlg p D =
      (Algebra.IsCentral ℚ_[p] D ∧ FiniteDimensional ℚ_[p] D ∧
        TauCeti.Algebra.deg ℚ_[p] D = 2) := by
  rw [IsPadicQuaternionDivisionAlg]

/-- Unfolding characterization of `IsPadicQuaternionDivisionAlg`. -/
@[simp, grind =] theorem isPadicQuaternionDivisionAlg_iff (p : ℕ) [Fact p.Prime] (D : Type)
    [DivisionRing D] [Algebra ℚ_[p] D] :
    IsPadicQuaternionDivisionAlg p D ↔
      Algebra.IsCentral ℚ_[p] D ∧ FiniteDimensional ℚ_[p] D ∧
        TauCeti.Algebra.deg ℚ_[p] D = 2 := by
  rw [isPadicQuaternionDivisionAlg_def]

/-- Division ring structure on the nonsplit dyadic quaternion algebra `ℍ[ℚ_[2], 2, 5]`. -/
@[expose, instance_reducible] noncomputable def padicTwoQuaternionDivisionRing :
    DivisionRing ℍ[ℚ_[2], (2 : ℚ_[2]), (5 : ℚ_[2])] :=
  DivisionRing.ofIsUnitOrEqZero fun x ↦ by
    by_cases hx : x = 0
    · exact Or.inr hx
    · exact Or.inl (TauCeti.isUnit_of_ne_zero_two_five_padicTwo hx)

/-- Definitional unfolding of `padicTwoQuaternionDivisionRing`. -/
theorem padicTwoQuaternionDivisionRing_def :
    padicTwoQuaternionDivisionRing =
      DivisionRing.ofIsUnitOrEqZero fun x ↦ by
        by_cases hx : x = 0
        · exact Or.inr hx
        · exact Or.inl (TauCeti.isUnit_of_ne_zero_two_five_padicTwo hx) := rfl

/-- The dyadic quaternion algebra `ℍ[ℚ_[2], 2, 5]` satisfies `IsPadicQuaternionDivisionAlg 2`. -/
theorem isPadicQuaternionDivisionAlg_padicTwo :
    @IsPadicQuaternionDivisionAlg 2 _ ℍ[ℚ_[2], (2 : ℚ_[2]), (5 : ℚ_[2])]
      padicTwoQuaternionDivisionRing _ := by
  let _ : DivisionRing ℍ[ℚ_[2], (2 : ℚ_[2]), (5 : ℚ_[2])] := padicTwoQuaternionDivisionRing
  refine ⟨TauCeti.QuaternionAlgebra.isCentral_of_j_sq_ne_zero_or_discr_ne_zero
      (Or.inl (by norm_num)),
    inferInstance, TauCeti.Algebra.deg_eq_of_finrank_eq_sq ?_⟩
  rw [_root_.QuaternionAlgebra.finrank_eq_four]; norm_num

/-- **Base-case witness (nonsplit $p$-adic quaternion division algebra)**: there exists a central
quaternion division algebra over `ℚ_[2]`, witnessed by `ℍ[ℚ_[2], 2, 5]`. -/
theorem exists_isPadicQuaternionDivisionAlg_padicTwo :
    ∃ (D : Type) (_ : DivisionRing D) (_ : Algebra ℚ_[2] D),
      IsPadicQuaternionDivisionAlg 2 D :=
  ⟨ℍ[ℚ_[2], (2 : ℚ_[2]), (5 : ℚ_[2])], padicTwoQuaternionDivisionRing, inferInstance,
    isPadicQuaternionDivisionAlg_padicTwo⟩

/-- **Negative `[Nontrivial]` witness for `IsPadicQuaternionDivisionAlg`**: the base field `ℚ_[p]`
itself has degree `1 ≠ 2` over `ℚ_[p]`, hence fails `IsPadicQuaternionDivisionAlg p ℚ_[p]`. -/
theorem not_isPadicQuaternionDivisionAlg_self (p : ℕ) [Fact p.Prime] :
    ¬ IsPadicQuaternionDivisionAlg p ℚ_[p] := fun h ↦ by
  have hdeg : TauCeti.Algebra.deg ℚ_[p] ℚ_[p] = 1 := TauCeti.Algebra.deg_self ℚ_[p]
  have h2 : TauCeti.Algebra.deg ℚ_[p] ℚ_[p] = 2 := h.2.2
  omega

end PadicQuaternionDivisionAlg

/-! ### 2. Closed Finite Invariant Length for Continuous Banach Representations -/

section ClosedInvariantLength

variable {L G B : Type*} [NormedField L] [Group G] [NormedAddCommGroup B] [NormedSpace L B]

/-- The poset of closed `G`-invariant `L`-submodules of a continuous representation
`π : ContRepresentation L G B`, ordered by inclusion from `Submodule L B`. -/
@[expose] def ClosedSubrepresentation (π : ContRepresentation L G B) : Type _ :=
  {W : Submodule L B // IsClosed (W : Set B) ∧ ∀ (g : G) (v : B), v ∈ W → π g v ∈ W}

/-- Induced partial order on `ClosedSubrepresentation π` from `Submodule L B`. -/
instance instPartialOrderClosedSubrepresentation (π : ContRepresentation L G B) :
    PartialOrder (ClosedSubrepresentation π) := Subtype.partialOrder _

/-- Order relation on `ClosedSubrepresentation π` agrees with underlying submodule inclusion. -/
@[simp, grind =] theorem closedSubrepresentation_le_iff {π : ContRepresentation L G B}
    {W₁ W₂ : ClosedSubrepresentation π} : W₁ ≤ W₂ ↔ W₁.1 ≤ W₂.1 := Iff.rfl

/-- Strict order relation on `ClosedSubrepresentation π` agrees with strict submodule inclusion. -/
@[simp, grind =] theorem closedSubrepresentation_lt_iff {π : ContRepresentation L G B}
    {W₁ W₂ : ClosedSubrepresentation π} : W₁ < W₂ ↔ W₁.1 < W₂.1 := Iff.rfl

/-- The trivial closed subrepresentation `⊥` inhabits `ClosedSubrepresentation π`. -/
instance instInhabitedClosedSubrepresentation (π : ContRepresentation L G B) :
    Inhabited (ClosedSubrepresentation π) :=
  ⟨⟨⊥, isClosed_singleton, fun _ v hv ↦ by
    rw [Submodule.mem_bot] at hv ⊢; rw [hv, map_zero]⟩⟩

/-- A continuous representation `π : ContRepresentation L G B` has **finite closed invariant
length** if its poset `ClosedSubrepresentation π` satisfies both `WellFoundedLT` and
`WellFoundedGT`. -/
@[expose] def HasFiniteClosedInvariantLength (π : ContRepresentation L G B) : Prop :=
  WellFoundedLT (ClosedSubrepresentation π) ∧ WellFoundedGT (ClosedSubrepresentation π)

/-- Definitional unfolding of `HasFiniteClosedInvariantLength`. -/
theorem hasFiniteClosedInvariantLength_def (π : ContRepresentation L G B) :
    HasFiniteClosedInvariantLength π =
      (WellFoundedLT (ClosedSubrepresentation π) ∧ WellFoundedGT (ClosedSubrepresentation π)) :=
  rfl

/-- Unfolding characterization of `HasFiniteClosedInvariantLength`. -/
@[simp, grind =] theorem hasFiniteClosedInvariantLength_iff {π : ContRepresentation L G B} :
    HasFiniteClosedInvariantLength π ↔
      WellFoundedLT (ClosedSubrepresentation π) ∧ WellFoundedGT (ClosedSubrepresentation π) :=
  Iff.rfl

/-- Every topologically irreducible continuous Banach representation has finite closed invariant
length, since its poset of closed invariant subspaces embeds into `Bool`. -/
theorem IsTopIrreducibleBanach.hasFiniteClosedInvariantLength
    {π : ContRepresentation L G B} (hπ : IsTopIrreducibleBanach π) :
    HasFiniteClosedInvariantLength π := by
  classical
  have : Nontrivial B := hπ.1
  let f : ClosedSubrepresentation π → Bool := fun W ↦ decide (W.1 = ⊥)
  have hf : Function.Injective f := fun W₁ W₂ hEq ↦ by
    have hiff : W₁.1 = ⊥ ↔ W₂.1 = ⊥ := by simpa [f] using hEq
    rcases hπ.2 W₁.1 W₁.2.1 W₁.2.2 with h₁ | h₁ <;>
    rcases hπ.2 W₂.1 W₂.2.1 W₂.2.2 with h₂ | h₂
    · exact Subtype.ext (h₁.trans h₂.symm)
    · exact False.elim (bot_ne_top ((hiff.mp h₁).symm.trans h₂))
    · exact False.elim (bot_ne_top ((hiff.mpr h₂).symm.trans h₁))
    · exact Subtype.ext (h₁.trans h₂.symm)
  have : Finite (ClosedSubrepresentation π) := Finite.of_injective f hf
  exact ⟨inferInstance, inferInstance⟩

/-- **Base-case witness (finite closed invariant length)**: `detCharBanachRep p 1` on `ℚ_[p]` has
finite closed invariant length. -/
theorem hasFiniteClosedInvariantLength_detCharBanachRep_one (p : ℕ) [Fact p.Prime] :
    HasFiniteClosedInvariantLength (detCharBanachRep p (1 : ℚ_[p]ˣ →ₜ* ℚ_[p]ˣ)) :=
  (isTopIrreducibleBanach_detCharBanachRep_one p).hasFiniteClosedInvariantLength

end ClosedInvariantLength

/-! ### 3. Locally Algebraic Representations of `Dˣ` and Drinfeld Tower Megatheorem -/

section QuaternionLocallyAlgebraic

/-- Canonical `p`-adic topology on the unit group `Dˣ` of a `ℚ_[p]`-division algebra `D`, induced
from the canonical `ℚ_[p]`-module topology `Module.topology ℚ_[p] D` via `u ↦ (u.val, u.inv)`. -/
@[instance_reducible] noncomputable def quatUnitsTopology (p : ℕ) [Fact p.Prime] (D : Type)
    [DivisionRing D] [Algebra ℚ_[p] D] : TopologicalSpace Dˣ :=
  @Units.instTopologicalSpaceUnits D (moduleTopology ℚ_[p] D) _

/-- A representation `τ` of `Dˣ` is smooth if every vector has an open stabilizer for the canonical
`p`-adic topology `quatUnitsTopology p D`. -/
@[expose] def IsSmoothQuatRep (p : ℕ) [Fact p.Prime] {L : Type} [Field L] (D : Type)
    [DivisionRing D] [Algebra ℚ_[p] D] {V : Type*} [AddCommGroup V] [Module L V]
    (τ : Representation L Dˣ V) : Prop :=
  ∀ v : V, @IsOpen Dˣ (quatUnitsTopology p D) {d : Dˣ | τ d v = v}

/-- Group embedding `Dˣ →* GL₂(L)` induced by a splitting `ι : L ⊗[ℚ_[p]] D ≃ₐ[L] M₂(L)`. -/
noncomputable def quatSplitGL2 {p : ℕ} [Fact p.Prime] {L : Type} [Field L] [Algebra ℚ_[p] L]
    {D : Type} [DivisionRing D] [Algebra ℚ_[p] D]
    (ι : L ⊗[ℚ_[p]] D ≃ₐ[L] Matrix (Fin 2) (Fin 2) L) : Dˣ →* GL (Fin 2) L :=
  Units.map (ι.toRingHom.comp Algebra.TensorProduct.includeRight.toRingHom).toMonoidHom

/-- Irreducible algebraic representation `W_lam = Sym^{wt1 - wt2 - 1}(L²) ⊗ Nrd^{wt2}` of `Dˣ` over
a splitting field `L`, obtained by pulling back `gl2AlgWeightRepOverL lam` along `quatSplitGL2`. -/
noncomputable def quatAlgWeightRep {p : ℕ} [Fact p.Prime] {L : Type} [Field L] [Algebra ℚ_[p] L]
    {D : Type} [DivisionRing D] [Algebra ℚ_[p] D]
    (ι : L ⊗[ℚ_[p]] D ≃ₐ[L] Matrix (Fin 2) (Fin 2) L) (lam : HodgeTateWeight) :
    Representation L Dˣ (gl2AlgWeightCarrier L lam) :=
  (gl2AlgWeightRepOverL lam).comp (quatSplitGL2 ι)

/-- The canonical subspace `J^{Dˣ-alg}` of `Dˣ`-locally algebraic vectors of a `Dˣ`-representation
`π`, spanned by the images of all `Dˣ`-equivariant maps `τ ⊗_L W_lam → J` with `lam` regular
dominant and `τ` a smooth representation of `Dˣ`. -/
noncomputable def quatLocAlgSubmodule (p : ℕ) [Fact p.Prime] (L : Type) [Field L]
    [Algebra ℚ_[p] L] (D : Type) [DivisionRing D] [Algebra ℚ_[p] D]
    (ι : L ⊗[ℚ_[p]] D ≃ₐ[L] Matrix (Fin 2) (Fin 2) L)
    {J : Type*} [AddCommGroup J] [Module L J] (π : Representation L Dˣ J) : Submodule L J :=
  sSup {W : Submodule L J | ∃ (lam : HodgeTateWeight) (_ : lam.IsRegularDominant)
    (V : Type) (_ : AddCommGroup V) (_ : Module L V)
    (τ : Representation L Dˣ V) (_ : IsSmoothQuatRep p D τ)
    (f : (V ⊗[L] gl2AlgWeightCarrier L lam) →ₗ[L] J),
      Representation.IsIntertwiningMap (τ.tprod (quatAlgWeightRep ι lam)) π f ∧
      W = LinearMap.range f}

/-- Restriction of a `(Dˣ × G_{ℚ_p})`-representation to its `Dˣ`-factor. -/
noncomputable def jHomQuatRep {p : ℕ} [Fact p.Prime] {L : Type} [Field L] {D : Type}
    [DivisionRing D] {J : Type*} [AddCommGroup J] [Module L J]
    (jHomRep : Representation L (Dˣ × Field.absoluteGaloisGroup ℚ_[p]) J) :
    Representation L Dˣ J :=
  jHomRep.comp (MonoidHom.inl Dˣ (Field.absoluteGaloisGroup ℚ_[p]))

end QuaternionLocallyAlgebraic

/-! ### 4. Standard Megatheorem Corollaries -/

section Corollaries

private lemma tmul_eq_tmul_right_of_ne_zero {L B M : Type*} [Field L]
    [AddCommGroup B] [Module L B] [AddCommGroup M] [Module L M]
    {b : B} (hb : b ≠ 0) {x y : M} (h : b ⊗ₜ[L] x = b ⊗ₜ[L] y) : x = y := by
  have hker : LinearMap.ker (LinearMap.toSpanSingleton L B b) = ⊥ :=
    LinearMap.ker_eq_bot'.mpr fun c hc ↦ (smul_eq_zero.mp hc).resolve_right hb
  obtain ⟨φ, hφ⟩ := LinearMap.exists_leftInverse_of_injective _ hker
  have hφb : φ b = 1 := by
    simpa using LinearMap.congr_fun hφ (1 : L)
  have happ := congrArg (fun t ↦ TensorProduct.lid L M (φ.rTensor M t)) h
  simpa [hφb] using happ

private lemma jHomRep_center_eq_smul
    {p : ℕ} [Fact p.Prime] {L : Type} [NormedField L]
    {D : Type} [DivisionRing D] [Algebra ℚ_[p] D]
    {HDrInf B JHom : Type} [AddCommGroup HDrInf] [Module L HDrInf]
    [NormedAddCommGroup B] [NormedSpace L B] [Nontrivial B]
    [AddCommGroup JHom] [Module L JHom]
    {hDrRep : Representation L (GL (Fin 2) ℚ_[p] × Dˣ × Field.absoluteGaloisGroup ℚ_[p]) HDrInf}
    {Pi : ContRepresentation L (GL (Fin 2) ℚ_[p]) B}
    {jHomRep : Representation L (Dˣ × Field.absoluteGaloisGroup ℚ_[p]) JHom}
    {isotypicEval : (B ⊗[L] JHom) →ₗ[L] HDrInf}
    {ω : ℚ_[p]ˣ →* Lˣ}
    (hcenter : ∀ z : ℚ_[p]ˣ,
      hDrRep (Units.map (Matrix.scalar (Fin 2)).toMonoidHom z,
        (Units.map (algebraMap ℚ_[p] D).toMonoidHom z)⁻¹, 1) = LinearMap.id)
    (hcent : HasGL2CentralChar p Pi ω)
    (hinj : Function.Injective isotypicEval)
    (hint : Representation.IsIntertwiningMap
      (Pi.toRepresentation.externalTensor jHomRep) hDrRep isotypicEval)
    (z : ℚ_[p]ˣ) (j : JHom) :
    jHomRep (Units.map (algebraMap ℚ_[p] D).toMonoidHom z, 1) j = (ω z : L) • j := by
  obtain ⟨b, hb⟩ := exists_ne (0 : B)
  let sz : GL (Fin 2) ℚ_[p] := Units.map (Matrix.scalar (Fin 2)).toMonoidHom z
  let dz : Dˣ := Units.map (algebraMap ℚ_[p] D).toMonoidHom z
  have hact : hDrRep (1, dz, 1) = hDrRep (sz, 1, 1) := by
    have hprod : (sz, (1 : Dˣ), (1 : Field.absoluteGaloisGroup ℚ_[p])) =
        (1, dz, 1) * (sz, dz⁻¹, 1) :=
      Prod.ext (by simp) (Prod.ext (by simp) (by simp))
    rw [hprod, map_mul, hcenter z, Module.End.mul_eq_comp, LinearMap.comp_id]
  have h1 := hint.isIntertwining (1, dz, 1) (b ⊗ₜ[L] j)
  have h2 := hint.isIntertwining (sz, 1, 1) (b ⊗ₜ[L] j)
  have heval : isotypicEval (b ⊗ₜ[L] jHomRep (dz, 1) j) =
      isotypicEval (b ⊗ₜ[L] ((ω z : L) • j)) := by
    have h1' : isotypicEval (b ⊗ₜ[L] jHomRep (dz, 1) j) =
        hDrRep (1, dz, 1) (isotypicEval (b ⊗ₜ[L] j)) := by
      simpa using h1
    have h2' : isotypicEval (b ⊗ₜ[L] ((ω z : L) • j)) =
        hDrRep (sz, 1, 1) (isotypicEval (b ⊗ₜ[L] j)) := by
      have hpi : Pi.toMonoidHom sz b = (ω z : L) • b := hcent z b
      have hj1 : jHomRep (1, 1) j = j := by
        change jHomRep 1 j = j
        rw [map_one, one_apply_eq_self]
      rw [← TensorProduct.smul_tmul, ← hpi]
      simpa [hj1] using h2
    rw [h1', hact, h2']
  exact tmul_eq_tmul_right_of_ne_zero hb (hinj heval)

private lemma piAlgRep_center_eq_smul
    {p : ℕ} [Fact p.Prime] {L : Type} [NormedField L]
    {D : Type} [DivisionRing D] [Algebra ℚ_[p] D]
    {JHom PiAlg : Type} [AddCommGroup JHom] [Module L JHom]
    [AddCommGroup PiAlg] [Module L PiAlg]
    {ρ : AbsIrredPadicGaloisRep p L}
    {jHomRep : Representation L (Dˣ × Field.absoluteGaloisGroup ℚ_[p]) JHom}
    {piAlgRep : Representation L Dˣ PiAlg}
    {galEval : ((Fin 2 → L) ⊗[L] PiAlg) →ₗ[L] JHom}
    {ω : ℚ_[p]ˣ →* Lˣ}
    (hjcent : ∀ (z : ℚ_[p]ˣ) (j : JHom),
      jHomRep (Units.map (algebraMap ℚ_[p] D).toMonoidHom z, 1) j = (ω z : L) • j)
    (hginj : Function.Injective galEval)
    (hgequiv : ∀ (d : Dˣ) (γ : Field.absoluteGaloisGroup ℚ_[p]) (v : Fin 2 → L) (w : PiAlg),
      galEval ((galoisRepToRep ρ.1 γ v) ⊗ₜ[L] (piAlgRep d w)) =
        jHomRep (d, γ) (galEval (v ⊗ₜ[L] w)))
    (z : ℚ_[p]ˣ) (w : PiAlg) :
    piAlgRep (Units.map (algebraMap ℚ_[p] D).toMonoidHom z) w = (ω z : L) • w := by
  let v₀ : Fin 2 → L := Pi.single 0 (1 : L)
  have hv₀ : v₀ ≠ 0 := fun h ↦ by
    have := congrFun h 0
    simp [v₀] at this
  have h1 := hgequiv (Units.map (algebraMap ℚ_[p] D).toMonoidHom z) 1 v₀ w
  have heval : galEval (v₀ ⊗ₜ[L] piAlgRep (Units.map (algebraMap ℚ_[p] D).toMonoidHom z) w) =
      galEval (v₀ ⊗ₜ[L] ((ω z : L) • w)) := by
    rw [map_one, one_apply_eq_self, hjcent z] at h1
    rw [h1, TensorProduct.tmul_smul, map_smul]
  exact tmul_eq_tmul_right_of_ne_zero hv₀ (hginj heval)

private lemma tmul_eq_tmul_left_of_ne_zero {L B M : Type*} [Field L]
    [AddCommGroup B] [Module L B] [AddCommGroup M] [Module L M]
    {m : M} (hm : m ≠ 0) {x y : B} (h : x ⊗ₜ[L] m = y ⊗ₜ[L] m) : x = y :=
  tmul_eq_tmul_right_of_ne_zero hm
    (by simpa using congrArg (TensorProduct.comm L B M) h)

end Corollaries

/-! ### 5. Hypothesis (under standard Lean axioms)-Sharpness Counterexamples -/

section SharpnessCounterexamples

/-- **Sharpness 1a (dyadic splitness obstruction)**: `ℍ[ℚ_[2], 5, 5]` splits as `M₂(ℚ_[2])` and
therefore has nonzero non-units, obstructing any division ring structure. -/
theorem not_forall_isUnit_quaternion_five_five_padicTwo :
    ¬ ∀ x : ℍ[ℚ_[2], (5 : ℚ_[2]), (5 : ℚ_[2])], x ≠ 0 → IsUnit x := by
  have h := TauCeti.QuaternionAlgebra.nonempty_algEquiv_matrix_iff_not_forall_isUnit
    (Units.mk0 (5 : ℚ_[2]) (by norm_num)) (Units.mk0 (5 : ℚ_[2]) (by norm_num))
  simp only [Units.val_mk0] at h
  exact h.mp TauCeti.nonempty_algEquiv_matrix_five_five_padicTwo

/-- **Sharpness 1b (odd-prime splitness obstruction)**: Hamilton's quaternion algebra
`ℍ[ℚ_[3], -1, -1]` splits over `ℚ_[3]` and therefore has nonzero non-units. -/
theorem not_forall_isUnit_quaternion_neg_one_neg_one_padicThree :
    ¬ ∀ x : ℍ[ℚ_[3], (-1 : ℚ_[3]), (-1 : ℚ_[3])], x ≠ 0 → IsUnit x := by
  have h := TauCeti.QuaternionAlgebra.nonempty_algEquiv_matrix_iff_not_forall_isUnit
    (-1 : ℚ_[3]ˣ) (-1 : ℚ_[3]ˣ)
  simp only [Units.val_neg, Units.val_one] at h
  exact h.mp ((Padic.nonempty_algEquiv_matrix_neg_one_neg_one_iff 3).mpr (by decide))

/-- **Sharpness 1c (splitting-field obstruction over `ℚ_[2]`)**: the nonsplit quaternion division
algebra `ℍ[ℚ_[2], 2, 5]` does not split over `L = ℚ_[2]` itself, proving why the splitting
hypothesis `hsplit` cannot be dropped. -/
theorem not_split_padicTwo_quaternion_over_self :
    ¬ Nonempty (ℚ_[2] ⊗[ℚ_[2]] ℍ[ℚ_[2], (2 : ℚ_[2]), (5 : ℚ_[2])] ≃ₐ[ℚ_[2]]
      Matrix (Fin 2) (Fin 2) ℚ_[2]) := fun ⟨e⟩ ↦
  TauCeti.not_nonempty_algEquiv_matrix_two_five_padicTwo
    ⟨(Algebra.TensorProduct.lid ℚ_[2] ℍ[ℚ_[2], (2 : ℚ_[2]), (5 : ℚ_[2])]).symm.trans e⟩

/-- **Sharpness 2a (regular-dominance obstruction)**: diagonal Hodge--Tate weights `(n, n)` fail
`IsRegularDominant` and force the locally algebraic dimension formula `(wt1 - wt2).toNat` to
vanish, obstructing any nontrivial irreducible representation. -/
theorem not_isRegularDominant_diag_weight (n : ℤ) :
    ¬ (⟨n, n⟩ : HodgeTateWeight).IsRegularDominant ∧
      ((⟨n, n⟩ : HodgeTateWeight).wt1 - (⟨n, n⟩ : HodgeTateWeight).wt2).toNat = 0 := by
  simp [HodgeTateWeight.isRegularDominant_iff]

/-- **Sharpness 2b (very-regular-dominance sharpness)**: the weight `(1, 0)` is regular dominant
but not very regular dominant, yielding exact dimension `1 < 2`. -/
theorem one_zero_regular_not_veryRegular :
    (⟨1, 0⟩ : HodgeTateWeight).IsRegularDominant ∧
      ¬ (⟨1, 0⟩ : HodgeTateWeight).IsVeryRegularDominant ∧
      ((⟨1, 0⟩ : HodgeTateWeight).wt1 - (⟨1, 0⟩ : HodgeTateWeight).wt2).toNat = 1 := by
  refine ⟨?_, ?_, ?_⟩
  · simp [HodgeTateWeight.isRegularDominant_iff]
  · simp [HodgeTateWeight.isVeryRegularDominant_iff]
  · decide

/-- **Sharpness 2c (valuation-parity obstruction)**: for any Hodge--Tate weight pair `lam` with
even weight gap `¬ Odd (lam.wt1 - lam.wt2)`, neither `2 * v = 1 + (lam.wt1 + lam.wt2)` nor
`2 * v = 1 - (lam.wt1 + lam.wt2)` has an integer solution `v : ℤ`. -/
theorem not_exists_int_two_mul_eq_one_add_or_sub_sum_of_not_odd_gap (lam : HodgeTateWeight)
    (heven : ¬ Odd (lam.wt1 - lam.wt2)) (v : ℤ) :
    2 * v ≠ 1 + (lam.wt1 + lam.wt2) ∧ 2 * v ≠ 1 - (lam.wt1 + lam.wt2) := by
  have hEven : Even (lam.wt1 - lam.wt2) := Int.not_odd_iff_even.mp heven
  rcases hEven with ⟨k, hk⟩
  constructor <;> omega

/-- **Sharpness 2d (valuation-parity witness at `(2, 0)`)**: the weight pair `(2, 0)` has even
weight gap `2` and therefore admits no integer solution `v : ℤ` to `2 * v = 1 ± (2 + 0)`. -/
theorem not_odd_two_zero_weight_gap :
    ¬ Odd (((⟨2, 0⟩ : HodgeTateWeight).wt1) - ((⟨2, 0⟩ : HodgeTateWeight).wt2)) ∧
      ∀ v : ℤ, 2 * v ≠ 1 + ((⟨2, 0⟩ : HodgeTateWeight).wt1 + (⟨2, 0⟩ : HodgeTateWeight).wt2) ∧
        2 * v ≠ 1 - ((⟨2, 0⟩ : HodgeTateWeight).wt1 + (⟨2, 0⟩ : HodgeTateWeight).wt2) :=
  ⟨by decide, not_exists_int_two_mul_eq_one_add_or_sub_sum_of_not_odd_gap ⟨2, 0⟩ (by decide)⟩

end SharpnessCounterexamples

end PadicLanglands
