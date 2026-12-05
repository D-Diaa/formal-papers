/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumericalAnalysis.TimeIntegration.DIRKTableaus

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# IMEX Runge–Kutta Type Classification and Stiff-Relaxation Asymptotics

Type A, Type CK (Carpenter–Kennedy), and Type ARS (Ascher–Ruuth–Spiteri) structural
classifications for composite implicit–explicit (IMEX) Runge–Kutta Butcher tableaus,
lower-triangular forward-elimination lemmas in real vector spaces, singular-perturbation stage
convergence lemmas for stiff relaxation and Helmholtz stage equations, Type ARS characterizations
of `ars111Tableau`, `ars222Tableau`, and `ars443Tableau`, the Boscarino–Pareschi–Russo
three-stage second-order GSA IMEX-RK family `bpr222GSATableau`, and a four-stage second-order
Type A GSA IMEX-RK tableau `typeAGSA2Tableau`.

All results are proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

- `IMEXButcherTableau.IsTypeA`, `IMEXButcherTableau.IsTypeCK`, `IMEXButcherTableau.IsTypeARS`:
  invertibility and zero-first-row / zero-first-column structural predicates for implicit Butcher
  tableaus.
- `bpr222GSATableau`: Boscarino–Pareschi–Russo 3-stage second-order GSA ARS IMEX-RK tableau family.
- `typeAGSA2Tableau`: 4-stage second-order Type A GSA SDIRK–explicit IMEX-RK tableau.

## Main results

- `IMEXButcherTableau.isTypeA_iff_forall_diag_ne_zero`,
  `IMEXButcherTableau.isTypeCK_iff_of_isDiagonallyImplicit`,
  `IMEXButcherTableau.isTypeARS_iff_of_isDiagonallyImplicit`,
  `IMEXButcherTableau.IsTypeARS.isTypeCK`, `IMEXButcherTableau.not_isTypeA_of_isTypeCK`,
  `IMEXButcherTableau.not_hasSharedNodes_of_isTypeA`: equivalences between matrix invertibility
  and nonvanishing diagonal entries for diagonally implicit tableaus, and node separation for
  Type A schemes.
- `IMEXButcherTableau.eq_zero_of_isTypeA_of_isDiagonallyImplicit`,
  `IMEXButcherTableau.eq_zero_of_isTypeCK_of_isDiagonallyImplicit`,
  `IMEXButcherTableau.stiff_relaxation_stage_solve`,
  `IMEXButcherTableau.tendsto_stiff_relaxation_stage`,
  `IMEXButcherTableau.tendsto_stiff_relaxation_stage_const`,
  `IMEXButcherTableau.tendsto_helmholtz_relaxation_stage`: triangular forward-elimination and
  singular-perturbation stage convergence lemmas for stiff relaxation and Helmholtz systems.
- `ars111Tableau_isTypeARS`, `ars222Tableau_isTypeARS`, `ars443Tableau_isTypeARS`,
  `bpr222GSATableau_isIMEXOrderTwo`, `bpr222GSATableau_isTypeARS`,
  `typeAGSA2Tableau_isTypeA`, `typeAGSA2Tableau_isStifflyAccurate`,
  `typeAGSA2Tableau_isIMEXOrderTwo`: canonical Type ARS and Type A GSA IMEX-RK characterizations
  and order verifications.

## References

- U. M. Ascher, S. J. Ruuth, and R. J. Spiteri, *Implicit–explicit Runge–Kutta methods for
  time-dependent partial differential equations*, Appl. Numer. Math. **25** (1997), no. 2–3,
  151–167.
- S. Boscarino, L. Pareschi, and G. Russo, *Implicit-Explicit Methods for Evolutionary Partial
  Differential Equations*, SIAM, 2024.
- E. Hairer and G. Wanner, *Solving Ordinary Differential Equations II: Stiff and
  Differential-Algebraic Problems*, 2nd rev. ed., Springer Series in Computational Mathematics
  **14**, Springer-Verlag, Berlin, 1996, Chapters IV and VI, ISBN 978-3-540-60452-5.
- C. A. Kennedy and M. H. Carpenter, *Additive Runge–Kutta schemes for
  convection–diffusion–reaction equations*, Appl. Numer. Math. **44** (2003), no. 1–2, 139–181.

## Tags

IMEX Runge-Kutta, Type A, Type CK, Type ARS, Butcher tableau, stiff relaxation,
asymptotic-preserving
-/

public section

open Filter Topology

namespace IMEXButcherTableau

/-! ### Type A, Type CK, and Type ARS Structural Classifications -/

section TypeClassification

/-- An `s`-stage IMEX Butcher tableau `T` is of Type A if its implicit Butcher matrix
`T.implicit.matrix` is invertible (`IsUnit T.implicit.matrix`). -/
@[expose] def IsTypeA {s : ℕ} (T : IMEXButcherTableau s) : Prop :=
  IsUnit T.implicit.matrix

/-- Definitional unfolding of `IMEXButcherTableau.IsTypeA`. -/
lemma isTypeA_def {s : ℕ} (T : IMEXButcherTableau s) :
    T.IsTypeA = IsUnit T.implicit.matrix := rfl

@[simp, grind =] lemma isTypeA_iff {s : ℕ} {T : IMEXButcherTableau s} :
    T.IsTypeA ↔ IsUnit T.implicit.matrix := Iff.rfl

/-- An `(s + 1)`-stage IMEX Butcher tableau `T` is of Type CK if the first row of its implicit
matrix vanishes and the `s × s` lower-right submatrix `(a_{i+1, j+1})` is invertible. -/
@[expose] def IsTypeCK {s : ℕ} (T : IMEXButcherTableau (s + 1)) : Prop :=
  (∀ j : Fin (s + 1), T.implicit.matrix 0 j = 0) ∧
    IsUnit (Matrix.of fun i j : Fin s ↦ T.implicit.matrix i.succ j.succ)

/-- Definitional unfolding of `IMEXButcherTableau.IsTypeCK`. -/
lemma isTypeCK_def {s : ℕ} (T : IMEXButcherTableau (s + 1)) :
    T.IsTypeCK =
      ((∀ j : Fin (s + 1), T.implicit.matrix 0 j = 0) ∧
        IsUnit (Matrix.of fun i j : Fin s ↦ T.implicit.matrix i.succ j.succ)) := rfl

@[simp, grind =] lemma isTypeCK_iff {s : ℕ} {T : IMEXButcherTableau (s + 1)} :
    T.IsTypeCK ↔
      (∀ j : Fin (s + 1), T.implicit.matrix 0 j = 0) ∧
        IsUnit (Matrix.of fun i j : Fin s ↦ T.implicit.matrix i.succ j.succ) := Iff.rfl

/-- An `(s + 1)`-stage IMEX Butcher tableau `T` is of Type ARS if it is of Type CK and the first
column of its implicit matrix vanishes identically (`a_{i, 0} = 0` for all `i`). -/
@[expose] def IsTypeARS {s : ℕ} (T : IMEXButcherTableau (s + 1)) : Prop :=
  T.IsTypeCK ∧ ∀ i : Fin (s + 1), T.implicit.matrix i 0 = 0

/-- Definitional unfolding of `IMEXButcherTableau.IsTypeARS`. -/
lemma isTypeARS_def {s : ℕ} (T : IMEXButcherTableau (s + 1)) :
    T.IsTypeARS = (T.IsTypeCK ∧ ∀ i : Fin (s + 1), T.implicit.matrix i 0 = 0) := rfl

@[simp, grind =] lemma isTypeARS_iff {s : ℕ} {T : IMEXButcherTableau (s + 1)} :
    T.IsTypeARS ↔ T.IsTypeCK ∧ ∀ i : Fin (s + 1), T.implicit.matrix i 0 = 0 := Iff.rfl

/-- Every Type ARS IMEX Butcher tableau is of Type CK. -/
theorem IsTypeARS.isTypeCK {s : ℕ} {T : IMEXButcherTableau (s + 1)} (h : T.IsTypeARS) :
    T.IsTypeCK := h.1

/-- For a diagonally implicit Butcher tableau, `T.implicit.matrix` is lower triangular. -/
private lemma isLowerTriangular_of_isDiagonallyImplicit {s : ℕ} {T : ButcherTableau s}
    (hDI : T.IsDiagonallyImplicit) : T.matrix.IsLowerTriangular :=
  fun _ _ hij ↦ hDI _ _ hij

/-- For a diagonally implicit IMEX Butcher tableau, Type A is equivalent to nonvanishing of all
diagonal entries `a_{ii} ≠ 0`. -/
theorem isTypeA_iff_forall_diag_ne_zero {s : ℕ} {T : IMEXButcherTableau s}
    (hDI : T.implicit.IsDiagonallyImplicit) :
    T.IsTypeA ↔ ∀ i : Fin s, T.implicit.matrix i i ≠ 0 := by
  rw [isTypeA_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  exact (isLowerTriangular_of_isDiagonallyImplicit hDI).det_ne_zero_iff

/-- For a diagonally implicit `(s + 1)`-stage IMEX Butcher tableau, Type CK is equivalent to
`a_{00} = 0` together with `a_{i+1, i+1} ≠ 0` for every `i : Fin s`. -/
theorem isTypeCK_iff_of_isDiagonallyImplicit {s : ℕ} {T : IMEXButcherTableau (s + 1)}
    (hDI : T.implicit.IsDiagonallyImplicit) :
    T.IsTypeCK ↔
      T.implicit.matrix 0 0 = 0 ∧ ∀ i : Fin s, T.implicit.matrix i.succ i.succ ≠ 0 := by
  rw [isTypeCK_iff]
  have hrow : (∀ j : Fin (s + 1), T.implicit.matrix 0 j = 0) ↔ T.implicit.matrix 0 0 = 0 := by
    refine ⟨fun h ↦ h 0, fun h0 j ↦ ?_⟩
    rcases eq_or_ne j 0 with rfl | hj
    · exact h0
    · exact hDI 0 j (Fin.pos_of_ne_zero hj)
  let Ahat : Matrix (Fin s) (Fin s) ℝ :=
    Matrix.of fun i j : Fin s ↦ T.implicit.matrix i.succ j.succ
  have hlt : Ahat.IsLowerTriangular := fun i j hij ↦
    hDI i.succ j.succ (Fin.succ_lt_succ_iff.mpr hij)
  have hunit : IsUnit Ahat ↔ ∀ i : Fin s, T.implicit.matrix i.succ i.succ ≠ 0 := by
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
    exact hlt.det_ne_zero_iff
  rw [hrow, hunit]

/-- For a diagonally implicit `(s + 1)`-stage IMEX Butcher tableau, Type ARS is equivalent to
`a_{i, 0} = 0` for all `i : Fin (s + 1)` and `a_{i+1, i+1} ≠ 0` for all `i : Fin s`. -/
theorem isTypeARS_iff_of_isDiagonallyImplicit {s : ℕ} {T : IMEXButcherTableau (s + 1)}
    (hDI : T.implicit.IsDiagonallyImplicit) :
    T.IsTypeARS ↔
      (∀ i : Fin (s + 1), T.implicit.matrix i 0 = 0) ∧
        ∀ i : Fin s, T.implicit.matrix i.succ i.succ ≠ 0 := by
  rw [isTypeARS_iff, isTypeCK_iff_of_isDiagonallyImplicit hDI]
  refine ⟨fun ⟨⟨_, hdiag⟩, hcol⟩ ↦ ⟨hcol, hdiag⟩, fun ⟨hcol, hdiag⟩ ↦ ⟨⟨hcol 0, hdiag⟩, hcol⟩⟩

/-- No `(s + 1)`-stage IMEX Butcher tableau can simultaneously be of Type A and Type CK. -/
theorem not_isTypeA_of_isTypeCK {s : ℕ} {T : IMEXButcherTableau (s + 1)} (hCK : T.IsTypeCK) :
    ¬ T.IsTypeA := by
  intro hA
  have hdet0 : T.implicit.matrix.det = 0 :=
    Matrix.det_eq_zero_of_row_eq_zero 0 fun j ↦ hCK.1 j
  have hunit : IsUnit T.implicit.matrix.det := (Matrix.isUnit_iff_isUnit_det _).mp hA
  rw [hdet0] at hunit
  exact not_isUnit_zero hunit

/-- No `(s + 1)`-stage node-consistent DIRK–explicit IMEX tableau of Type A can have shared stage
nodes (`c = ĉ`), because `ĉ₀ = 0` while `c₀ = a₀₀ ≠ 0`. -/
theorem not_hasSharedNodes_of_isTypeA {s : ℕ} {T : IMEXButcherTableau (s + 1)}
    (hDIRK : T.IsDIRKExplicit) (hInc : T.implicit.IsNodeConsistent)
    (hEnc : T.explicit.IsNodeConsistent) (hA : T.IsTypeA) : ¬ T.HasSharedNodes := by
  intro hsh
  have hc0 : T.implicit.nodes 0 = T.implicit.matrix 0 0 := by
    rw [hInc 0]
    refine Finset.sum_eq_single 0 (fun j _ hj ↦ hDIRK.1 0 j (Fin.pos_of_ne_zero hj))
      (fun hm ↦ absurd (Finset.mem_univ 0) hm)
  have hchat0 : T.explicit.nodes 0 = 0 := by
    rw [hEnc 0]
    exact Finset.sum_eq_zero fun j _ ↦ hDIRK.2 0 j (Nat.zero_le j.1)
  have ha00 : T.implicit.matrix 0 0 ≠ 0 :=
    (isTypeA_iff_forall_diag_ne_zero hDIRK.1).mp hA 0
  have heq : T.implicit.nodes 0 = T.explicit.nodes 0 := hsh.apply 0
  rw [hc0, hchat0] at heq
  exact ha00 heq

end TypeClassification

/-! ### Lower-Triangular Forward Elimination and Stiff-Relaxation Stage Limits -/

section ForwardElimination

variable {s : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Single step of lower-triangular forward elimination on a `ButcherTableau`. -/
private lemma eq_zero_of_lt_eq_zero_of_isDiagonallyImplicit {m : ℕ} {T : ButcherTableau m}
    (hDI : T.IsDiagonallyImplicit) {i : Fin m} (hdiag : T.matrix i i ≠ 0) {x : Fin m → E}
    (hprev : ∀ j : Fin m, j < i → x j = 0)
    (hsum : (∑ j : Fin m, T.matrix i j • x j) = 0) : x i = 0 := by
  have hdiag_sum : (∑ j : Fin m, T.matrix i j • x j) = T.matrix i i • x i := by
    refine Finset.sum_eq_single i (fun j _ hji ↦ ?_)
      (fun hmem ↦ absurd (Finset.mem_univ i) hmem)
    rcases lt_or_gt_of_ne hji with hj_lt | hi_lt
    · rw [hprev j hj_lt, smul_zero]
    · rw [hDI i j hi_lt, zero_smul]
  exact (smul_eq_zero.mp (hdiag_sum.symm.trans hsum)).resolve_left hdiag

/-- **Type A triangular forward elimination**: if `T.implicit` is diagonally implicit of Type A
and `∑ j, a_{ij} • x_j = 0` for all stages `i : Fin s`, then `x_i = 0` for all `i : Fin s`. -/
theorem eq_zero_of_isTypeA_of_isDiagonallyImplicit {T : IMEXButcherTableau s}
    (hDI : T.implicit.IsDiagonallyImplicit) (hA : T.IsTypeA) {x : Fin s → E}
    (hx : ∀ i : Fin s, (∑ j : Fin s, T.implicit.matrix i j • x j) = 0) :
    ∀ i : Fin s, x i = 0 := by
  have hdiag := (isTypeA_iff_forall_diag_ne_zero hDI).mp hA
  suffices hstrong : ∀ n : ℕ, ∀ i : Fin s, i.1 < n → x i = 0 from
    fun i ↦ hstrong (i.1 + 1) i (Nat.lt_succ_self i.1)
  intro n
  induction n with
  | zero => intro i hi; exact absurd hi (Nat.not_lt_zero i.1)
  | succ n ih =>
    intro i hi
    exact eq_zero_of_lt_eq_zero_of_isDiagonallyImplicit hDI (hdiag i)
      (fun j hj_lt ↦ ih j (Nat.lt_of_lt_of_le hj_lt (Nat.lt_succ_iff.mp hi))) (hx i)

/-- **Type CK triangular forward elimination**: if `T.implicit` is diagonally implicit of Type CK,
`x_0 = 0`, and `∑ j, a_{i+1, j} • x_j = 0` for all `i : Fin s`, then `x_i = 0` for all
`i : Fin (s + 1)`. -/
theorem eq_zero_of_isTypeCK_of_isDiagonallyImplicit {T : IMEXButcherTableau (s + 1)}
    (hDI : T.implicit.IsDiagonallyImplicit) (hCK : T.IsTypeCK) {x : Fin (s + 1) → E}
    (hx0 : x 0 = 0)
    (hx : ∀ i : Fin s, (∑ j : Fin (s + 1), T.implicit.matrix i.succ j • x j) = 0) :
    ∀ i : Fin (s + 1), x i = 0 := by
  have hdiag := ((isTypeCK_iff_of_isDiagonallyImplicit hDI).mp hCK).2
  suffices hstrong : ∀ n : ℕ, ∀ i : Fin (s + 1), i.1 < n → x i = 0 from
    fun i ↦ hstrong (i.1 + 1) i (Nat.lt_succ_self i.1)
  intro n
  induction n with
  | zero => intro i hi; exact absurd hi (Nat.not_lt_zero i.1)
  | succ n ih =>
    intro i hi
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨k, rfl⟩
    · exact hx0
    · exact eq_zero_of_lt_eq_zero_of_isDiagonallyImplicit hDI (hdiag k)
        (fun j hj_lt ↦ ih j (Nat.lt_of_lt_of_le hj_lt (Nat.lt_succ_iff.mp hi))) (hx k)

/-- **Algebraic stiff-relaxation stage solver**: given a relaxation scale `τ * ε ^ 2 ≠ 0`, step
size `dt`, and diagonal entry `a_ii` with `τ * ε ^ 2 + dt * a_ii ≠ 0`, the implicit relaxation
stage equation
`v_i = v_0 + dt • (E_i - (τ * ε ^ 2)⁻¹ • (a_ii • v_i + S_i))` is equivalent to
`v_i = (τ * ε ^ 2 / (τ * ε ^ 2 + dt * a_ii)) • v_0 +`
`(dt / (τ * ε ^ 2 + dt * a_ii)) • ((τ * ε ^ 2) • E_i - S_i)`. -/
theorem stiff_relaxation_stage_solve {τ ε dt a_ii : ℝ} (hτ : τ ≠ 0) (hε : ε ≠ 0)
    (hden : τ * ε ^ 2 + dt * a_ii ≠ 0) (v₀ v_i E_i S_i : E) :
    v_i = v₀ + dt • (E_i - (τ * ε ^ 2)⁻¹ • (a_ii • v_i + S_i)) ↔
      v_i = (τ * ε ^ 2 / (τ * ε ^ 2 + dt * a_ii)) • v₀ +
        (dt / (τ * ε ^ 2 + dt * a_ii)) • ((τ * ε ^ 2) • E_i - S_i) := by
  have hte : τ * ε ^ 2 ≠ 0 := mul_ne_zero hτ (pow_ne_zero 2 hε)
  have h1 : 1 + dt * (τ * ε ^ 2)⁻¹ * a_ii = (τ * ε ^ 2 + dt * a_ii) / (τ * ε ^ 2) := by
    field_simp [hte]
  have hunit : 1 + dt * (τ * ε ^ 2)⁻¹ * a_ii ≠ 0 := by
    rw [h1]
    exact div_ne_zero hden hte
  have hcoeff1 : (1 + dt * (τ * ε ^ 2)⁻¹ * a_ii)⁻¹ = τ * ε ^ 2 / (τ * ε ^ 2 + dt * a_ii) := by
    rw [h1, inv_div]
  have hcoeff2 :
      (1 + dt * (τ * ε ^ 2)⁻¹ * a_ii)⁻¹ * dt =
        (dt / (τ * ε ^ 2 + dt * a_ii)) * (τ * ε ^ 2) := by
    rw [hcoeff1]
    ring
  have hcoeff3 :
      (1 + dt * (τ * ε ^ 2)⁻¹ * a_ii)⁻¹ * (dt * (τ * ε ^ 2)⁻¹) =
        dt / (τ * ε ^ 2 + dt * a_ii) := by
    rw [hcoeff1]
    field_simp [hte]
  constructor
  · intro hv
    have hlin : (1 + dt * (τ * ε ^ 2)⁻¹ * a_ii) • v_i =
        v₀ + dt • E_i - (dt * (τ * ε ^ 2)⁻¹) • S_i := by
      rw [add_smul, one_smul]
      nth_rw 1 [hv]
      simp only [smul_sub, smul_add, smul_smul]
      rw [mul_assoc]
      abel
    have hinv := congrArg ((1 + dt * (τ * ε ^ 2)⁻¹ * a_ii)⁻¹ • ·) hlin
    simp only [smul_add, smul_sub, smul_smul] at hinv
    rw [inv_mul_cancel₀ hunit, one_smul, hcoeff2, hcoeff3, hcoeff1] at hinv
    rw [hinv, smul_sub, smul_smul]
    abel
  · intro hv
    have hinv := congrArg ((1 + dt * (τ * ε ^ 2)⁻¹ * a_ii) • ·) hv
    have hm1 : (1 + dt * (τ * ε ^ 2)⁻¹ * a_ii) * (τ * ε ^ 2 / (τ * ε ^ 2 + dt * a_ii)) = 1 := by
      rw [h1]
      field_simp [hte, hden]
    have hm2 :
        (1 + dt * (τ * ε ^ 2)⁻¹ * a_ii) * (dt / (τ * ε ^ 2 + dt * a_ii)) * (τ * ε ^ 2) = dt := by
      rw [h1]
      field_simp [hte, hden]
    have hm3 :
        (1 + dt * (τ * ε ^ 2)⁻¹ * a_ii) * (dt / (τ * ε ^ 2 + dt * a_ii)) =
          dt * (τ * ε ^ 2)⁻¹ := by
      rw [h1]
      field_simp [hte, hden]
    simp only [smul_add, smul_sub, smul_smul] at hinv
    rw [hm1, one_smul, ← mul_assoc _ (dt / _), hm2, hm3, add_smul, one_smul] at hinv
    have hsub := eq_sub_of_add_eq hinv
    conv_lhs => rw [hsub]
    simp only [smul_sub, smul_add, smul_smul]
    rw [mul_assoc dt (τ * ε ^ 2)⁻¹ a_ii, mul_comm dt ((τ * ε ^ 2)⁻¹ * a_ii)]
    abel

/-- **Filter-general asymptotic limit of the stiff relaxation stage update**: along any filter
`l : Filter α` with `ε x → 0`, if `v₀ x → v₀'`, `C_i x → C_i'`, and `Q_i x → Q_i'`, then for fixed
`τ`, `dt ≠ 0`, and `a_ii ≠ 0`, the solved relaxation stage converges to `-a_ii⁻¹ • C_i'`. -/
theorem tendsto_stiff_relaxation_stage {α V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {l : Filter α} {τ dt a_ii : ℝ} (hdt : dt ≠ 0) (ha : a_ii ≠ 0)
    {ε : α → ℝ} {v₀ C_i Q_i : α → V} {v₀' C_i' Q_i' : V}
    (hε : Tendsto ε l (𝓝 0)) (hv₀ : Tendsto v₀ l (𝓝 v₀'))
    (hC : Tendsto C_i l (𝓝 C_i')) (hQ : Tendsto Q_i l (𝓝 Q_i')) :
    Tendsto (fun x ↦
      (τ * ε x ^ 2 / (τ * ε x ^ 2 + dt * a_ii)) • v₀ x +
        (dt / (τ * ε x ^ 2 + dt * a_ii)) • (ε x ^ 2 • Q_i x - C_i x))
      l (𝓝 (-a_ii⁻¹ • C_i')) := by
  have hte : Tendsto (fun x ↦ τ * ε x ^ 2) l (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := τ)).mul (hε.pow 2)
  have hden : Tendsto (fun x ↦ τ * ε x ^ 2 + dt * a_ii) l (𝓝 (dt * a_ii)) := by
    simpa using hte.add tendsto_const_nhds
  have hden_ne : dt * a_ii ≠ 0 := mul_ne_zero hdt ha
  have h1 : Tendsto (fun x ↦ τ * ε x ^ 2 / (τ * ε x ^ 2 + dt * a_ii)) l (𝓝 0) := by
    convert hte.div hden hden_ne
    simp
  have h2 : Tendsto (fun x ↦ dt / (τ * ε x ^ 2 + dt * a_ii)) l (𝓝 (dt / (dt * a_ii))) :=
    tendsto_const_nhds.div hden hden_ne
  have h3 : Tendsto (fun x ↦ ε x ^ 2 • Q_i x - C_i x) l (𝓝 (-C_i')) := by
    have hq0 : Tendsto (fun x ↦ ε x ^ 2 • Q_i x) l (𝓝 ((0 : ℝ) ^ 2 • Q_i')) :=
      (hε.pow 2).smul hQ
    simpa using hq0.sub hC
  have hlim := (h1.smul hv₀).add (h2.smul h3)
  simp only [zero_smul, zero_add] at hlim
  have hdiv : dt / (dt * a_ii) = a_ii⁻¹ := by field_simp [hdt, ha]
  rwa [hdiv, smul_neg, ← neg_smul] at hlim

/-- **Constant-state asymptotic limit of the stiff relaxation stage update**: as `ε → 0`, for fixed
`dt ≠ 0`, `a_ii ≠ 0`, and vectors `v₀, C_i, Q_i : V`, the solved relaxation stage converges to
`-a_ii⁻¹ • C_i`. -/
theorem tendsto_stiff_relaxation_stage_const {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {τ dt a_ii : ℝ} (hdt : dt ≠ 0) (ha : a_ii ≠ 0) (v₀ C_i Q_i : V) :
    Tendsto (fun ε : ℝ ↦
      (τ * ε ^ 2 / (τ * ε ^ 2 + dt * a_ii)) • v₀ +
        (dt / (τ * ε ^ 2 + dt * a_ii)) • (ε ^ 2 • Q_i - C_i))
      (𝓝 0) (𝓝 (-a_ii⁻¹ • C_i)) :=
  tendsto_stiff_relaxation_stage hdt ha tendsto_id tendsto_const_nhds tendsto_const_nhds
    tendsto_const_nhds

/-- **Asymptotic limit of the Helmholtz relaxation stage equation**: along any nontrivial filter
`l : Filter α` with `ε x → 0`, if `Lθ x → Lθ'`, `θ x → θ'`, `rhs x → rhs'`, and
`Lθ x - (2 * ε x ^ 2 / (dt ^ 2 * a_ii ^ 2)) • θ x =`
`-(2 * ε x ^ 2 / (dt ^ 2 * a_ii ^ 2)) • θ₀ + rhs x` eventually along `l`, then `Lθ' = rhs'`. -/
theorem tendsto_helmholtz_relaxation_stage {α V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {l : Filter α} [l.NeBot] (dt a_ii : ℝ) {ε : α → ℝ} {Lθ θ rhs : α → V} {Lθ' θ' rhs' : V}
    (θ₀ : V) (hε : Tendsto ε l (𝓝 0)) (hLθ : Tendsto Lθ l (𝓝 Lθ')) (hθ : Tendsto θ l (𝓝 θ'))
    (hrhs : Tendsto rhs l (𝓝 rhs'))
    (heq : ∀ᶠ x in l,
      Lθ x - (2 * ε x ^ 2 / (dt ^ 2 * a_ii ^ 2)) • θ x =
        -(2 * ε x ^ 2 / (dt ^ 2 * a_ii ^ 2)) • θ₀ + rhs x) :
    Lθ' = rhs' := by
  have hcoeff : Tendsto (fun x ↦ 2 * ε x ^ 2 / (dt ^ 2 * a_ii ^ 2)) l (𝓝 0) := by
    simpa using ((tendsto_const_nhds (x := (2 : ℝ))).mul (hε.pow 2)).div_const (dt ^ 2 * a_ii ^ 2)
  have hlhs : Tendsto (fun x ↦ Lθ x - (2 * ε x ^ 2 / (dt ^ 2 * a_ii ^ 2)) • θ x) l (𝓝 Lθ') := by
    simpa using hLθ.sub (hcoeff.smul hθ)
  have hrhs_lim :
      Tendsto (fun x ↦ -(2 * ε x ^ 2 / (dt ^ 2 * a_ii ^ 2)) • θ₀ + rhs x) l (𝓝 rhs') := by
    simpa using (hcoeff.smul_const θ₀).neg.add hrhs
  exact tendsto_nhds_unique (hlhs.congr' heq) hrhs_lim

end ForwardElimination

end IMEXButcherTableau

/-! ### Canonical Type ARS and Type A GSA IMEX-RK Tableaus -/

section CanonicalAsymptoticTableaus

/-- `ars111Tableau` is of Type ARS. -/
theorem ars111Tableau_isTypeARS : ars111Tableau.IsTypeARS := by
  rw [IMEXButcherTableau.isTypeARS_iff_of_isDiagonallyImplicit ars111Tableau_isDIRKExplicit.1]
  refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩ <;> fin_cases i <;> simp

/-- `ars111Tableau` is of Type CK. -/
theorem ars111Tableau_isTypeCK : ars111Tableau.IsTypeCK :=
  ars111Tableau_isTypeARS.isTypeCK

/-- `ars222Tableau` is of Type ARS. -/
theorem ars222Tableau_isTypeARS : ars222Tableau.IsTypeARS := by
  rw [IMEXButcherTableau.isTypeARS_iff_of_isDiagonallyImplicit ars222Tableau_isDIRKExplicit.1]
  refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
  · fin_cases i <;> rfl
  · fin_cases i <;> exact dirk2Nu_ne_zero

/-- `ars222Tableau` is of Type CK. -/
theorem ars222Tableau_isTypeCK : ars222Tableau.IsTypeCK :=
  ars222Tableau_isTypeARS.isTypeCK

/-- `ars443Tableau` is of Type ARS. -/
theorem ars443Tableau_isTypeARS : ars443Tableau.IsTypeARS := by
  rw [IMEXButcherTableau.isTypeARS_iff_of_isDiagonallyImplicit ars443Tableau_isDIRKExplicit.1]
  refine ⟨ars443Tableau_implicit_col_zero, fun i ↦ ?_⟩
  rw [ars443Tableau_implicit_diag_succ]
  norm_num

/-- `ars443Tableau` is of Type CK. -/
theorem ars443Tableau_isTypeCK : ars443Tableau.IsTypeCK :=
  ars443Tableau_isTypeARS.isTypeCK

/-- Boscarino–Pareschi–Russo 3-stage second-order globally stiffly accurate (GSA) ARS IMEX-RK
tableau `bpr222GSATableau c` parameterized by `c : ℝ`, with `γ = (c - 1/2) / (c - 1)`. -/
@[expose] noncomputable def bpr222GSATableau (c : ℝ) : IMEXButcherTableau 3 :=
  let γ : ℝ := (c - 1 / 2) / (c - 1)
  { implicit :=
      { matrix := Matrix.of fun i j ↦
          match i.1, j.1 with
          | 1, 1 => c
          | 2, 1 => 1 - γ
          | 2, 2 => γ
          | _, _ => 0
        weights := fun i ↦ match i.1 with | 0 => 0 | 1 => 1 - γ | _ => γ
        nodes := fun i ↦ match i.1 with | 0 => 0 | 1 => c | _ => 1 }
    explicit :=
      { matrix := Matrix.of fun i j ↦
          match i.1, j.1 with
          | 1, 0 => c
          | 2, 0 => 1 - 1 / (2 * c)
          | 2, 1 => 1 / (2 * c)
          | _, _ => 0
        weights := fun i ↦ match i.1 with | 0 => 1 - 1 / (2 * c) | 1 => 1 / (2 * c) | _ => 0
        nodes := fun i ↦ match i.1 with | 0 => 0 | 1 => c | _ => 1 } }

/-- Definitional unfolding of `bpr222GSATableau`. -/
lemma bpr222GSATableau_def (c : ℝ) :
    bpr222GSATableau c =
      let γ : ℝ := (c - 1 / 2) / (c - 1)
      ⟨⟨Matrix.of fun i j ↦
            match i.1, j.1 with
            | 1, 1 => c
            | 2, 1 => 1 - γ
            | 2, 2 => γ
            | _, _ => 0,
          fun i ↦ match i.1 with | 0 => 0 | 1 => 1 - γ | _ => γ,
          fun i ↦ match i.1 with | 0 => 0 | 1 => c | _ => 1⟩,
        ⟨Matrix.of fun i j ↦
            match i.1, j.1 with
            | 1, 0 => c
            | 2, 0 => 1 - 1 / (2 * c)
            | 2, 1 => 1 / (2 * c)
            | _, _ => 0,
          fun i ↦ match i.1 with | 0 => 1 - 1 / (2 * c) | 1 => 1 / (2 * c) | _ => 0,
          fun i ↦ match i.1 with | 0 => 0 | 1 => c | _ => 1⟩⟩ := rfl

@[simp, grind =] lemma bpr222GSATableau_implicit_matrix_zero_zero (c : ℝ) :
    (bpr222GSATableau c).implicit.matrix 0 0 = 0 := rfl

@[simp, grind =] lemma bpr222GSATableau_implicit_matrix_zero_one (c : ℝ) :
    (bpr222GSATableau c).implicit.matrix 0 1 = 0 := rfl

@[simp, grind =] lemma bpr222GSATableau_implicit_matrix_zero_two (c : ℝ) :
    (bpr222GSATableau c).implicit.matrix 0 2 = 0 := rfl

@[simp, grind =] lemma bpr222GSATableau_implicit_matrix_one_zero (c : ℝ) :
    (bpr222GSATableau c).implicit.matrix 1 0 = 0 := rfl

@[simp, grind =] lemma bpr222GSATableau_implicit_matrix_one_one (c : ℝ) :
    (bpr222GSATableau c).implicit.matrix 1 1 = c := rfl

@[simp, grind =] lemma bpr222GSATableau_implicit_matrix_one_two (c : ℝ) :
    (bpr222GSATableau c).implicit.matrix 1 2 = 0 := rfl

@[simp, grind =] lemma bpr222GSATableau_implicit_matrix_two_zero (c : ℝ) :
    (bpr222GSATableau c).implicit.matrix 2 0 = 0 := rfl

@[simp, grind =] lemma bpr222GSATableau_implicit_matrix_two_one (c : ℝ) :
    (bpr222GSATableau c).implicit.matrix 2 1 = 1 - (c - 1 / 2) / (c - 1) := rfl

@[simp, grind =] lemma bpr222GSATableau_implicit_matrix_two_two (c : ℝ) :
    (bpr222GSATableau c).implicit.matrix 2 2 = (c - 1 / 2) / (c - 1) := rfl

@[simp, grind =] lemma bpr222GSATableau_implicit_weights_zero (c : ℝ) :
    (bpr222GSATableau c).implicit.weights 0 = 0 := rfl

@[simp, grind =] lemma bpr222GSATableau_implicit_weights_one (c : ℝ) :
    (bpr222GSATableau c).implicit.weights 1 = 1 - (c - 1 / 2) / (c - 1) := rfl

@[simp, grind =] lemma bpr222GSATableau_implicit_weights_two (c : ℝ) :
    (bpr222GSATableau c).implicit.weights 2 = (c - 1 / 2) / (c - 1) := rfl

@[simp, grind =] lemma bpr222GSATableau_implicit_nodes_zero (c : ℝ) :
    (bpr222GSATableau c).implicit.nodes 0 = 0 := rfl

@[simp, grind =] lemma bpr222GSATableau_implicit_nodes_one (c : ℝ) :
    (bpr222GSATableau c).implicit.nodes 1 = c := rfl

@[simp, grind =] lemma bpr222GSATableau_implicit_nodes_two (c : ℝ) :
    (bpr222GSATableau c).implicit.nodes 2 = 1 := rfl

@[simp, grind =] lemma bpr222GSATableau_explicit_matrix_zero_zero (c : ℝ) :
    (bpr222GSATableau c).explicit.matrix 0 0 = 0 := rfl

@[simp, grind =] lemma bpr222GSATableau_explicit_matrix_zero_one (c : ℝ) :
    (bpr222GSATableau c).explicit.matrix 0 1 = 0 := rfl

@[simp, grind =] lemma bpr222GSATableau_explicit_matrix_zero_two (c : ℝ) :
    (bpr222GSATableau c).explicit.matrix 0 2 = 0 := rfl

@[simp, grind =] lemma bpr222GSATableau_explicit_matrix_one_zero (c : ℝ) :
    (bpr222GSATableau c).explicit.matrix 1 0 = c := rfl

@[simp, grind =] lemma bpr222GSATableau_explicit_matrix_one_one (c : ℝ) :
    (bpr222GSATableau c).explicit.matrix 1 1 = 0 := rfl

@[simp, grind =] lemma bpr222GSATableau_explicit_matrix_one_two (c : ℝ) :
    (bpr222GSATableau c).explicit.matrix 1 2 = 0 := rfl

@[simp, grind =] lemma bpr222GSATableau_explicit_matrix_two_zero (c : ℝ) :
    (bpr222GSATableau c).explicit.matrix 2 0 = 1 - 1 / (2 * c) := rfl

@[simp, grind =] lemma bpr222GSATableau_explicit_matrix_two_one (c : ℝ) :
    (bpr222GSATableau c).explicit.matrix 2 1 = 1 / (2 * c) := rfl

@[simp, grind =] lemma bpr222GSATableau_explicit_matrix_two_two (c : ℝ) :
    (bpr222GSATableau c).explicit.matrix 2 2 = 0 := rfl

@[simp, grind =] lemma bpr222GSATableau_explicit_weights_zero (c : ℝ) :
    (bpr222GSATableau c).explicit.weights 0 = 1 - 1 / (2 * c) := rfl

@[simp, grind =] lemma bpr222GSATableau_explicit_weights_one (c : ℝ) :
    (bpr222GSATableau c).explicit.weights 1 = 1 / (2 * c) := rfl

@[simp, grind =] lemma bpr222GSATableau_explicit_weights_two (c : ℝ) :
    (bpr222GSATableau c).explicit.weights 2 = 0 := rfl

@[simp, grind =] lemma bpr222GSATableau_explicit_nodes_zero (c : ℝ) :
    (bpr222GSATableau c).explicit.nodes 0 = 0 := rfl

@[simp, grind =] lemma bpr222GSATableau_explicit_nodes_one (c : ℝ) :
    (bpr222GSATableau c).explicit.nodes 1 = c := rfl

@[simp, grind =] lemma bpr222GSATableau_explicit_nodes_two (c : ℝ) :
    (bpr222GSATableau c).explicit.nodes 2 = 1 := rfl

/-- `bpr222GSATableau c` has shared stage nodes `c_vec = ĉ`. -/
theorem bpr222GSATableau_hasSharedNodes (c : ℝ) : (bpr222GSATableau c).HasSharedNodes := rfl

/-- `bpr222GSATableau c` is node-consistent for every `c : ℝ`. -/
theorem bpr222GSATableau_isNodeConsistent (c : ℝ) : (bpr222GSATableau c).IsNodeConsistent := by
  rw [IMEXButcherTableau.isNodeConsistent_iff, ButcherTableau.isNodeConsistent_iff,
    ButcherTableau.isNodeConsistent_iff]
  refine ⟨fun i ↦ ?_, fun i ↦ ?_, bpr222GSATableau_hasSharedNodes c⟩ <;>
    fin_cases i <;> simp [Fin.sum_univ_three]

/-- `bpr222GSATableau c` is DIRK–explicit for every `c : ℝ`. -/
theorem bpr222GSATableau_isDIRKExplicit (c : ℝ) : (bpr222GSATableau c).IsDIRKExplicit := by
  rw [IMEXButcherTableau.isDIRKExplicit_iff, ButcherTableau.isDiagonallyImplicit_iff,
    ButcherTableau.isExplicit_iff]
  refine ⟨fun i j hij ↦ ?_, fun i j hij ↦ ?_⟩ <;>
    fin_cases i <;> fin_cases j <;> simp_all

/-- `bpr222GSATableau c` is globally stiffly accurate (GSA) for every `c : ℝ`. -/
theorem bpr222GSATableau_isStifflyAccurate (c : ℝ) :
    (bpr222GSATableau c).IsStifflyAccurate := by
  rw [IMEXButcherTableau.isStifflyAccurate_iff, ButcherTableau.isStifflyAccurate_iff,
    ButcherTableau.isStifflyAccurate_iff]
  refine ⟨fun j ↦ ?_, fun j ↦ ?_⟩ <;> fin_cases j <;> rfl

/-- `bpr222GSATableau c` is of Type ARS whenever `c ≠ 0`, `c ≠ 1 / 2`, and `c ≠ 1`. -/
theorem bpr222GSATableau_isTypeARS {c : ℝ} (hc0 : c ≠ 0) (hcHalf : c ≠ 1 / 2) (hc1 : c ≠ 1) :
    (bpr222GSATableau c).IsTypeARS := by
  rw [IMEXButcherTableau.isTypeARS_iff_of_isDiagonallyImplicit
    (bpr222GSATableau_isDIRKExplicit c).1]
  refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
  · fin_cases i <;> rfl
  · fin_cases i
    · simpa using hc0
    · change (c - 1 / 2) / (c - 1) ≠ 0
      exact div_ne_zero (sub_ne_zero.mpr hcHalf) (sub_ne_zero.mpr hc1)

/-- `bpr222GSATableau c` satisfies the classical and coupled order-2 IMEX Butcher conditions
whenever `c ≠ 0` and `c ≠ 1`. -/
theorem bpr222GSATableau_isIMEXOrderTwo {c : ℝ} (hc0 : c ≠ 0) (hc1 : c ≠ 1) :
    (bpr222GSATableau c).IsIMEXOrderTwo := by
  rw [IMEXButcherTableau.isIMEXOrderTwo_iff_of_hasSharedNodes (bpr222GSATableau_hasSharedNodes c),
    ButcherTableau.isOrderTwo_iff, ButcherTableau.isOrderOne_iff,
    ButcherTableau.isOrderTwo_iff, ButcherTableau.isOrderOne_iff]
  simp only [Fin.sum_univ_three, bpr222GSATableau_implicit_weights_zero,
    bpr222GSATableau_implicit_weights_one, bpr222GSATableau_implicit_weights_two,
    bpr222GSATableau_implicit_nodes_zero, bpr222GSATableau_implicit_nodes_one,
    bpr222GSATableau_implicit_nodes_two, bpr222GSATableau_explicit_weights_zero,
    bpr222GSATableau_explicit_weights_one, bpr222GSATableau_explicit_weights_two,
    bpr222GSATableau_explicit_nodes_zero, bpr222GSATableau_explicit_nodes_one,
    bpr222GSATableau_explicit_nodes_two]
  have hc1' : c - 1 ≠ 0 := sub_ne_zero.mpr hc1
  refine ⟨⟨by ring, ?_⟩, ⟨by ring, ?_⟩⟩
  · field_simp [hc1']
    ring
  · field_simp [hc0]
    ring

/-- Canonical 4-stage, 2nd-order SDIRK–explicit Type A globally stiffly accurate (GSA) IMEX-RK
tableau with uniform implicit diagonal `1 / 2`. -/
@[expose] noncomputable def typeAGSA2Tableau : IMEXButcherTableau 4 where
  implicit :=
    { matrix := Matrix.of fun i j ↦
        match i.1, j.1 with
        | 0, 0 => 1 / 2
        | 1, 0 => 1 / 2
        | 1, 1 => 1 / 2
        | 2, 1 => -2
        | 2, 2 => 1 / 2
        | 3, 0 => 7 / 12
        | 3, 1 => -1 / 6
        | 3, 2 => 1 / 12
        | 3, 3 => 1 / 2
        | _, _ => 0
      weights := fun i ↦
        match i.1 with
        | 0 => 7 / 12
        | 1 => -1 / 6
        | 2 => 1 / 12
        | _ => 1 / 2
      nodes := fun i ↦
        match i.1 with
        | 0 => 1 / 2
        | 1 => 1
        | 2 => -3 / 2
        | _ => 1 }
  explicit :=
    { matrix := Matrix.of fun i j ↦
        match i.1, j.1 with
        | 1, 0 => 1 / 2
        | 2, 1 => 1
        | 3, 0 => 1 / 6
        | 3, 1 => 2 / 3
        | 3, 2 => 1 / 6
        | _, _ => 0
      weights := fun i ↦
        match i.1 with
        | 0 => 1 / 6
        | 1 => 2 / 3
        | 2 => 1 / 6
        | _ => 0
      nodes := fun i ↦
        match i.1 with
        | 0 => 0
        | 1 => 1 / 2
        | _ => 1 }

/-- Definitional unfolding of `typeAGSA2Tableau`. -/
lemma typeAGSA2Tableau_def :
    typeAGSA2Tableau =
      ⟨⟨Matrix.of fun i j ↦
            match i.1, j.1 with
            | 0, 0 => 1 / 2
            | 1, 0 => 1 / 2
            | 1, 1 => 1 / 2
            | 2, 1 => -2
            | 2, 2 => 1 / 2
            | 3, 0 => 7 / 12
            | 3, 1 => -1 / 6
            | 3, 2 => 1 / 12
            | 3, 3 => 1 / 2
            | _, _ => 0,
          fun i ↦ match i.1 with | 0 => 7 / 12 | 1 => -1 / 6 | 2 => 1 / 12 | _ => 1 / 2,
          fun i ↦ match i.1 with | 0 => 1 / 2 | 1 => 1 | 2 => -3 / 2 | _ => 1⟩,
        ⟨Matrix.of fun i j ↦
            match i.1, j.1 with
            | 1, 0 => 1 / 2
            | 2, 1 => 1
            | 3, 0 => 1 / 6
            | 3, 1 => 2 / 3
            | 3, 2 => 1 / 6
            | _, _ => 0,
          fun i ↦ match i.1 with | 0 => 1 / 6 | 1 => 2 / 3 | 2 => 1 / 6 | _ => 0,
          fun i ↦ match i.1 with | 0 => 0 | 1 => 1 / 2 | _ => 1⟩⟩ := rfl

@[simp, grind =] lemma typeAGSA2Tableau_implicit_diag (i : Fin 4) :
    typeAGSA2Tableau.implicit.matrix i i = 1 / 2 := by fin_cases i <;> rfl

/-- `typeAGSA2Tableau` is DIRK–explicit. -/
theorem typeAGSA2Tableau_isDIRKExplicit : typeAGSA2Tableau.IsDIRKExplicit := by
  rw [IMEXButcherTableau.isDIRKExplicit_iff, ButcherTableau.isDiagonallyImplicit_iff,
    ButcherTableau.isExplicit_iff]
  refine ⟨fun i j hij ↦ ?_, fun i j hij ↦ ?_⟩ <;>
    fin_cases i <;> fin_cases j <;> simp_all [typeAGSA2Tableau]

/-- Both implicit and explicit components of `typeAGSA2Tableau` are node-consistent. -/
theorem typeAGSA2Tableau_nodeConsistent :
    typeAGSA2Tableau.implicit.IsNodeConsistent ∧ typeAGSA2Tableau.explicit.IsNodeConsistent := by
  rw [ButcherTableau.isNodeConsistent_iff, ButcherTableau.isNodeConsistent_iff]
  refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩ <;>
    fin_cases i <;> simp only [Fin.sum_univ_four, typeAGSA2Tableau] <;> norm_num

/-- `typeAGSA2Tableau` is of Type A. -/
theorem typeAGSA2Tableau_isTypeA : typeAGSA2Tableau.IsTypeA := by
  rw [IMEXButcherTableau.isTypeA_iff_forall_diag_ne_zero typeAGSA2Tableau_isDIRKExplicit.1]
  intro i
  rw [typeAGSA2Tableau_implicit_diag]
  norm_num

/-- `typeAGSA2Tableau` is globally stiffly accurate (GSA). -/
theorem typeAGSA2Tableau_isStifflyAccurate : typeAGSA2Tableau.IsStifflyAccurate := by
  rw [IMEXButcherTableau.isStifflyAccurate_iff, ButcherTableau.isStifflyAccurate_iff,
    ButcherTableau.isStifflyAccurate_iff]
  refine ⟨fun j ↦ ?_, fun j ↦ ?_⟩ <;> fin_cases j <;> rfl

/-- `typeAGSA2Tableau` satisfies all classical and coupled order-2 IMEX Butcher conditions. -/
theorem typeAGSA2Tableau_isIMEXOrderTwo : typeAGSA2Tableau.IsIMEXOrderTwo := by
  rw [IMEXButcherTableau.isIMEXOrderTwo_iff,
    ButcherTableau.isOrderTwo_iff, ButcherTableau.isOrderOne_iff,
    ButcherTableau.isOrderTwo_iff, ButcherTableau.isOrderOne_iff]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;>
    simp only [Fin.sum_univ_four, typeAGSA2Tableau] <;>
    norm_num

/-- `typeAGSA2Tableau` does not have shared stage nodes `c = ĉ`. -/
theorem not_typeAGSA2Tableau_hasSharedNodes : ¬ typeAGSA2Tableau.HasSharedNodes :=
  IMEXButcherTableau.not_hasSharedNodes_of_isTypeA typeAGSA2Tableau_isDIRKExplicit
    typeAGSA2Tableau_nodeConsistent.1 typeAGSA2Tableau_nodeConsistent.2 typeAGSA2Tableau_isTypeA

end CanonicalAsymptoticTableaus
