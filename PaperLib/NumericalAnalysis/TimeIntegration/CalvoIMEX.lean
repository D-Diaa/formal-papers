/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumericalAnalysis.TimeIntegration.DIRKTableaus

/-!
# Calvo–de Frutos–Novo Third-Order IMEX-RK Tableau `Calvo(3,4,3)`

Defines the 4-stage (3-implicit, 3-explicit, order-3) Calvo–de Frutos–Novo IMEX Runge–Kutta
tableau family `calvoIMEX3Tableau α₁` and its canonical instance `calvo343Tableau` (`α₁ = -0.35`),
and proves node consistency, DIRK–explicit triangular structure, stiff accuracy of the implicit
part (and non-stiff-accuracy of the explicit part), all classical and coupled order-3 IMEX Butcher
conditions, unconditional DAE constraint preservation at implicit stages, and the `10 ^ (-24)`
rational approximation bound for `γ = 1767732205903 / 4055673282236`. All results are proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

- `NumericalAnalysis.TimeIntegration.calvo343Alpha1`: canonical parameter choice `-(7 / 20)`.
- `NumericalAnalysis.TimeIntegration.calvoIMEX3Alpha2`: dependent explicit stage weight `α₂(α₁)`.
- `NumericalAnalysis.TimeIntegration.calvoIMEX3Tableau`: 4-stage order-3 IMEX-RK tableau family
  parameterized by `α₁ : ℝ`.
- `NumericalAnalysis.TimeIntegration.calvo343Tableau`: canonical `Calvo(3,4,3)` IMEX-RK tableau.

## Main results

- `NumericalAnalysis.TimeIntegration.dirk3Nu_mul_one_sub_ne_zero`,
  `NumericalAnalysis.TimeIntegration.dirk3Nu_mul_one_sub_mul_calvoIMEX3Alpha2`: denominator
  nonvanishing and cancellation identity for `α₂(α₁)`.
- `NumericalAnalysis.TimeIntegration.calvoIMEX3Tableau_hasSharedNodes`,
  `NumericalAnalysis.TimeIntegration.calvoIMEX3Tableau_isNodeConsistent`,
  `NumericalAnalysis.TimeIntegration.calvoIMEX3Tableau_isDIRKExplicit`: shared nodes, node
  consistency, and DIRK–explicit structure for all `α₁ : ℝ`.
- `NumericalAnalysis.TimeIntegration.calvoIMEX3Tableau_implicit_isStifflyAccurate`,
  `NumericalAnalysis.TimeIntegration.not_calvoIMEX3Tableau_explicit_isStifflyAccurate`: stiff
  accuracy of the implicit part and failure of stiff accuracy for the explicit part.
- `NumericalAnalysis.TimeIntegration.calvoIMEX3Tableau_isIMEXOrderThree`,
  `NumericalAnalysis.TimeIntegration.calvoIMEX3Tableau_snd_comp_succ_eq_zero`: classical and
  coupled order-3 IMEX Butcher conditions and unconditional DAE algebraic constraint preservation.
- `NumericalAnalysis.TimeIntegration.calvo343Tableau_isNodeConsistent`,
  `NumericalAnalysis.TimeIntegration.calvo343Tableau_isDIRKExplicit`,
  `NumericalAnalysis.TimeIntegration.calvo343Tableau_implicit_isStifflyAccurate`,
  `NumericalAnalysis.TimeIntegration.not_calvo343Tableau_explicit_isStifflyAccurate`,
  `NumericalAnalysis.TimeIntegration.calvo343Tableau_isIMEXOrderThree`,
  `NumericalAnalysis.TimeIntegration.calvo343Tableau_snd_comp_last_eq_zero`: canonical
  `Calvo(3,4,3)` specializations.
- `NumericalAnalysis.TimeIntegration.abs_gamma_rat_sub_dirk3Nu_lt`: `10 ^ (-24)` rational
  approximation bound `|(1767732205903 / 4055673282236 : ℝ) - dirk3Nu| < 10 ^ (-24 : ℤ)`.

## References

- M. P. Calvo, J. de Frutos, and J. Novo, *Linearly implicit Runge–Kutta methods for
  advection–reaction–diffusion equations*, Appl. Numer. Math. **37** (2001), no. 4, 535–549.
- U. M. Ascher, S. J. Ruuth, and R. J. Spiteri, *Implicit–explicit Runge–Kutta methods for
  time-dependent partial differential equations*, Appl. Numer. Math. **25** (1997), no. 2–3,
  151–167.
- E. Hairer and G. Wanner, *Solving Ordinary Differential Equations II: Stiff and
  Differential-Algebraic Problems*, 2nd rev. ed., Springer Series in Computational Mathematics
  **14**, Springer-Verlag, Berlin, 1996, Chapters IV and VI, ISBN 978-3-540-60452-5.

## Tags

IMEX Runge-Kutta, SDIRK, Butcher tableau, stiff accuracy, differential-algebraic equations
-/

public section

namespace NumericalAnalysis.TimeIntegration

/-! ### Calvo(3,4,3) Family Parameters and Butcher Tableau -/

section CalvoFamily

/-- Standard choice `α₁ = -0.35 = -(7 / 20)` in the Calvo–de Frutos–Novo `(3,4,3)` IMEX-RK
tableau. -/
@[expose] noncomputable def calvo343Alpha1 : ℝ := -(7 / 20)

/-- Definitional unfolding of `calvo343Alpha1`. -/
lemma calvo343Alpha1_def : calvo343Alpha1 = -(7 / 20) := rfl

/-- Dependent explicit stage weight
`α₂(α₁) = (1 / 3 - 2 * dirk3Nu^2 - 2 * dirk3Beta2 * α₁ * dirk3Nu) / (dirk3Nu * (1 - dirk3Nu))`
in the Calvo–de Frutos–Novo 3rd-order IMEX-RK family. -/
@[expose] noncomputable def calvoIMEX3Alpha2 (α₁ : ℝ) : ℝ :=
  (1 / 3 - 2 * dirk3Nu ^ 2 - 2 * dirk3Beta2 * α₁ * dirk3Nu) / (dirk3Nu * (1 - dirk3Nu))

/-- Definitional unfolding of `calvoIMEX3Alpha2`. -/
lemma calvoIMEX3Alpha2_def (α₁ : ℝ) :
    calvoIMEX3Alpha2 α₁ =
      (1 / 3 - 2 * dirk3Nu ^ 2 - 2 * dirk3Beta2 * α₁ * dirk3Nu) / (dirk3Nu * (1 - dirk3Nu)) :=
  rfl

/-- Nonvanishing of the denominator `dirk3Nu * (1 - dirk3Nu)` in `calvoIMEX3Alpha2`. -/
theorem dirk3Nu_mul_one_sub_ne_zero : dirk3Nu * (1 - dirk3Nu) ≠ 0 :=
  mul_ne_zero dirk3Nu_ne_zero (sub_ne_zero.mpr (by linarith [dirk3Nu_mem_Icc.2]))

/-- Key cancellation identity `dirk3Nu * (1 - dirk3Nu) * calvoIMEX3Alpha2 α₁ = ...` ensuring
exact order-3 tall cross-tree consistency for every `α₁ : ℝ`. -/
theorem dirk3Nu_mul_one_sub_mul_calvoIMEX3Alpha2 (α₁ : ℝ) :
    dirk3Nu * (1 - dirk3Nu) * calvoIMEX3Alpha2 α₁ =
      1 / 3 - 2 * dirk3Nu ^ 2 - 2 * dirk3Beta2 * α₁ * dirk3Nu := by
  rw [calvoIMEX3Alpha2_def]
  exact mul_div_cancel₀ _ dirk3Nu_mul_one_sub_ne_zero

/-- The 4-stage (3-implicit, 3-explicit, order-3) Calvo–de Frutos–Novo IMEX-RK tableau family
parameterized by the free explicit weight `α₁ : ℝ`, pairing the ARS-padded `dirk3Tableau` with a
3rd-order explicit tableau sharing the same nodes `c = ĉ = [0, ν, (1 + ν)/2, 1]` and weights
`b = b̂ = [0, β₁, β₂, ν]`. -/
@[expose] noncomputable def calvoIMEX3Tableau (α₁ : ℝ) : IMEXButcherTableau 4 where
  implicit :=
    { matrix := Matrix.of fun i j ↦
        match i.1, j.1 with
        | 1, 1 => dirk3Nu
        | 2, 1 => (1 - dirk3Nu) / 2
        | 2, 2 => dirk3Nu
        | 3, 1 => dirk3Beta1
        | 3, 2 => dirk3Beta2
        | 3, 3 => dirk3Nu
        | _, _ => 0
      weights := fun i ↦
        match i.1 with | 0 => 0 | 1 => dirk3Beta1 | 2 => dirk3Beta2 | _ => dirk3Nu
      nodes := fun i ↦
        match i.1 with | 0 => 0 | 1 => dirk3Nu | 2 => (1 + dirk3Nu) / 2 | _ => 1 }
  explicit :=
    { matrix := Matrix.of fun i j ↦
        match i.1, j.1 with
        | 1, 0 => dirk3Nu
        | 2, 0 => (1 + dirk3Nu) / 2 - α₁
        | 2, 1 => α₁
        | 3, 1 => 1 - calvoIMEX3Alpha2 α₁
        | 3, 2 => calvoIMEX3Alpha2 α₁
        | _, _ => 0
      weights := fun i ↦
        match i.1 with | 0 => 0 | 1 => dirk3Beta1 | 2 => dirk3Beta2 | _ => dirk3Nu
      nodes := fun i ↦
        match i.1 with | 0 => 0 | 1 => dirk3Nu | 2 => (1 + dirk3Nu) / 2 | _ => 1 }

/-- Definitional unfolding of `calvoIMEX3Tableau`. -/
lemma calvoIMEX3Tableau_def (α₁ : ℝ) :
    calvoIMEX3Tableau α₁ =
      ⟨⟨Matrix.of fun i j ↦
            match i.1, j.1 with
            | 1, 1 => dirk3Nu
            | 2, 1 => (1 - dirk3Nu) / 2
            | 2, 2 => dirk3Nu
            | 3, 1 => dirk3Beta1
            | 3, 2 => dirk3Beta2
            | 3, 3 => dirk3Nu
            | _, _ => 0,
          fun i ↦ match i.1 with | 0 => 0 | 1 => dirk3Beta1 | 2 => dirk3Beta2 | _ => dirk3Nu,
          fun i ↦ match i.1 with | 0 => 0 | 1 => dirk3Nu | 2 => (1 + dirk3Nu) / 2 | _ => 1⟩,
        ⟨Matrix.of fun i j ↦
            match i.1, j.1 with
            | 1, 0 => dirk3Nu
            | 2, 0 => (1 + dirk3Nu) / 2 - α₁
            | 2, 1 => α₁
            | 3, 1 => 1 - calvoIMEX3Alpha2 α₁
            | 3, 2 => calvoIMEX3Alpha2 α₁
            | _, _ => 0,
          fun i ↦ match i.1 with | 0 => 0 | 1 => dirk3Beta1 | 2 => dirk3Beta2 | _ => dirk3Nu,
          fun i ↦ match i.1 with | 0 => 0 | 1 => dirk3Nu | 2 => (1 + dirk3Nu) / 2 | _ => 1⟩⟩ :=
  rfl

/-- Canonical Calvo–de Frutos–Novo `(3,4,3)` IMEX-RK tableau with `α₁ = -0.35`. -/
@[expose] noncomputable def calvo343Tableau : IMEXButcherTableau 4 :=
  calvoIMEX3Tableau calvo343Alpha1

/-- Definitional unfolding of `calvo343Tableau`. -/
lemma calvo343Tableau_def : calvo343Tableau = calvoIMEX3Tableau calvo343Alpha1 := rfl

/-- Entrywise formula for the implicit matrix of `calvoIMEX3Tableau α₁`. -/
@[simp, grind =] theorem calvoIMEX3Tableau_implicit_matrix (α₁ : ℝ) (i j : Fin 4) :
    (calvoIMEX3Tableau α₁).implicit.matrix i j =
      match i.1, j.1 with
      | 1, 1 => dirk3Nu
      | 2, 1 => (1 - dirk3Nu) / 2
      | 2, 2 => dirk3Nu
      | 3, 1 => dirk3Beta1
      | 3, 2 => dirk3Beta2
      | 3, 3 => dirk3Nu
      | _, _ => 0 := rfl

/-- Entrywise formula for the implicit weights of `calvoIMEX3Tableau α₁`. -/
@[simp, grind =] theorem calvoIMEX3Tableau_implicit_weights (α₁ : ℝ) (i : Fin 4) :
    (calvoIMEX3Tableau α₁).implicit.weights i =
      match i.1 with | 0 => 0 | 1 => dirk3Beta1 | 2 => dirk3Beta2 | _ => dirk3Nu := rfl

/-- Entrywise formula for the implicit nodes of `calvoIMEX3Tableau α₁`. -/
@[simp, grind =] theorem calvoIMEX3Tableau_implicit_nodes (α₁ : ℝ) (i : Fin 4) :
    (calvoIMEX3Tableau α₁).implicit.nodes i =
      match i.1 with | 0 => 0 | 1 => dirk3Nu | 2 => (1 + dirk3Nu) / 2 | _ => 1 := rfl

/-- Entrywise formula for the explicit matrix of `calvoIMEX3Tableau α₁`. -/
@[simp, grind =] theorem calvoIMEX3Tableau_explicit_matrix (α₁ : ℝ) (i j : Fin 4) :
    (calvoIMEX3Tableau α₁).explicit.matrix i j =
      match i.1, j.1 with
      | 1, 0 => dirk3Nu
      | 2, 0 => (1 + dirk3Nu) / 2 - α₁
      | 2, 1 => α₁
      | 3, 1 => 1 - calvoIMEX3Alpha2 α₁
      | 3, 2 => calvoIMEX3Alpha2 α₁
      | _, _ => 0 := rfl

/-- Entrywise formula for the explicit weights of `calvoIMEX3Tableau α₁`. -/
@[simp, grind =] theorem calvoIMEX3Tableau_explicit_weights (α₁ : ℝ) (i : Fin 4) :
    (calvoIMEX3Tableau α₁).explicit.weights i =
      match i.1 with | 0 => 0 | 1 => dirk3Beta1 | 2 => dirk3Beta2 | _ => dirk3Nu := rfl

/-- Entrywise formula for the explicit nodes of `calvoIMEX3Tableau α₁`. -/
@[simp, grind =] theorem calvoIMEX3Tableau_explicit_nodes (α₁ : ℝ) (i : Fin 4) :
    (calvoIMEX3Tableau α₁).explicit.nodes i =
      match i.1 with | 0 => 0 | 1 => dirk3Nu | 2 => (1 + dirk3Nu) / 2 | _ => 1 := rfl

end CalvoFamily

/-! ### Structural, Order-3, and DAE Constraint Properties -/

section FamilyProperties

/-- All three implicit stages `1, 2, 3` of `calvoIMEX3Tableau α₁` share diagonal entry `dirk3Nu`.
-/
theorem calvoIMEX3Tableau_implicit_diag_succ (α₁ : ℝ) (i : Fin 3) :
    (calvoIMEX3Tableau α₁).implicit.matrix i.succ i.succ = dirk3Nu := by
  fin_cases i <;> rfl

/-- Column `0` of the implicit matrix of `calvoIMEX3Tableau α₁` vanishes identically. -/
theorem calvoIMEX3Tableau_implicit_col_zero (α₁ : ℝ) (i : Fin 4) :
    (calvoIMEX3Tableau α₁).implicit.matrix i 0 = 0 := by
  fin_cases i <;> rfl

/-- `calvoIMEX3Tableau α₁` has shared stage nodes `c = ĉ`. -/
theorem calvoIMEX3Tableau_hasSharedNodes (α₁ : ℝ) : (calvoIMEX3Tableau α₁).HasSharedNodes := rfl

/-- `calvoIMEX3Tableau α₁` is node-consistent (including shared nodes `c = ĉ`) for every `α₁`. -/
theorem calvoIMEX3Tableau_isNodeConsistent (α₁ : ℝ) : (calvoIMEX3Tableau α₁).IsNodeConsistent := by
  rw [IMEXButcherTableau.isNodeConsistent_iff, ButcherTableau.isNodeConsistent_iff,
    ButcherTableau.isNodeConsistent_iff]
  refine ⟨fun i ↦ ?_, fun i ↦ ?_, calvoIMEX3Tableau_hasSharedNodes α₁⟩ <;>
    fin_cases i <;>
    simp [Fin.sum_univ_four, dirk3Beta1_def, dirk3Beta2_def] <;>
    ring

/-- `calvoIMEX3Tableau α₁` is DIRK–explicit for every `α₁`. -/
theorem calvoIMEX3Tableau_isDIRKExplicit (α₁ : ℝ) : (calvoIMEX3Tableau α₁).IsDIRKExplicit := by
  rw [IMEXButcherTableau.isDIRKExplicit_iff, ButcherTableau.isDiagonallyImplicit_iff,
    ButcherTableau.isExplicit_iff]
  refine ⟨fun i j hij ↦ ?_, fun i j hij ↦ ?_⟩ <;>
    fin_cases i <;> fin_cases j <;> simp_all

/-- The implicit component of `calvoIMEX3Tableau α₁` is stiffly accurate. -/
theorem calvoIMEX3Tableau_implicit_isStifflyAccurate (α₁ : ℝ) :
    (calvoIMEX3Tableau α₁).implicit.IsStifflyAccurate := by
  rw [ButcherTableau.isStifflyAccurate_iff]
  intro j
  fin_cases j <;> rfl

/-- The explicit component of `calvoIMEX3Tableau α₁` is not stiffly accurate (since `â_{3,3} = 0`
whereas `b̂₃ = dirk3Nu ≠ 0`), which necessitates computing the terminal readout independently. -/
theorem not_calvoIMEX3Tableau_explicit_isStifflyAccurate (α₁ : ℝ) :
    ¬ (calvoIMEX3Tableau α₁).explicit.IsStifflyAccurate := by
  intro h
  have h3 := h (Fin.last 3)
  simp only [calvoIMEX3Tableau_explicit_matrix, calvoIMEX3Tableau_explicit_weights,
    Fin.val_last] at h3
  exact dirk3Nu_ne_zero h3.symm

/-- `calvoIMEX3Tableau α₁` satisfies all classical and coupled order-3 IMEX Butcher conditions
for every choice of free explicit parameter `α₁ : ℝ`. -/
theorem calvoIMEX3Tableau_isIMEXOrderThree (α₁ : ℝ) :
    (calvoIMEX3Tableau α₁).IsIMEXOrderThree := by
  rw [IMEXButcherTableau.isIMEXOrderThree_iff_of_hasSharedNodes
    (calvoIMEX3Tableau_hasSharedNodes α₁)]
  have hpoly := dirk3Nu_poly
  have hα2 := dirk3Nu_mul_one_sub_mul_calvoIMEX3Alpha2 α₁
  have hv0 : ((0 : Fin 4) : ℕ) = 0 := rfl
  have hv1 : ((1 : Fin 4) : ℕ) = 1 := rfl
  have hv2 : ((2 : Fin 4) : ℕ) = 2 := rfl
  have hv3 : ((3 : Fin 4) : ℕ) = 3 := rfl
  -- Step 1: Classical order-3 Butcher conditions for the padded implicit tableau.
  have himp : (calvoIMEX3Tableau α₁).implicit.IsOrderThree := by
    rw [ButcherTableau.isOrderThree_iff, ButcherTableau.isOrderTwo_iff,
      ButcherTableau.isOrderOne_iff]
    simp only [Fin.sum_univ_four, calvoIMEX3Tableau_implicit_weights,
      calvoIMEX3Tableau_implicit_nodes, calvoIMEX3Tableau_implicit_matrix,
      hv0, hv1, hv2, hv3, dirk3Beta1_def, dirk3Beta2_def]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · ring
    · linear_combination -(1 / 8 : ℝ) * hpoly
    · linear_combination (-(3 / 16 : ℝ) * dirk3Nu + 1 / 48) * hpoly
    · linear_combination (-(3 / 8 : ℝ) * dirk3Nu + 1 / 6) * hpoly
  -- Step 2: Explicit tall cubic sum and classical order-3 Butcher conditions.
  have hexp3 : (∑ i : Fin 4, ∑ j : Fin 4,
      (calvoIMEX3Tableau α₁).explicit.weights i *
        (calvoIMEX3Tableau α₁).explicit.matrix i j *
        (calvoIMEX3Tableau α₁).explicit.nodes j) = 1 / 6 := by
    simp only [Fin.sum_univ_four, calvoIMEX3Tableau_explicit_weights,
      calvoIMEX3Tableau_explicit_nodes, calvoIMEX3Tableau_explicit_matrix, hv0, hv1, hv2, hv3]
    linear_combination (1 / 2 : ℝ) * hα2
  have hexp : (calvoIMEX3Tableau α₁).explicit.IsOrderThree := by
    rw [ButcherTableau.isOrderThree_iff, ButcherTableau.isOrderTwo_iff,
      ButcherTableau.isOrderOne_iff]
    refine ⟨⟨?_, ?_⟩, ?_, hexp3⟩ <;>
      simp only [Fin.sum_univ_four, calvoIMEX3Tableau_explicit_weights,
        calvoIMEX3Tableau_explicit_nodes, hv0, hv1, hv2, hv3, dirk3Beta1_def, dirk3Beta2_def]
    · ring
    · linear_combination -(1 / 8 : ℝ) * hpoly
    · linear_combination (-(3 / 16 : ℝ) * dirk3Nu + 1 / 48) * hpoly
  -- Step 3: Remaining coupled cross-tree tall sums reduce via shared weights and nodes.
  have hcross1 : (∑ i : Fin 4, ∑ j : Fin 4,
      (calvoIMEX3Tableau α₁).implicit.weights i *
        (calvoIMEX3Tableau α₁).explicit.matrix i j *
        (calvoIMEX3Tableau α₁).implicit.nodes j) = 1 / 6 := by
    simpa only [calvoIMEX3Tableau_implicit_weights, calvoIMEX3Tableau_explicit_weights,
      calvoIMEX3Tableau_implicit_nodes, calvoIMEX3Tableau_explicit_nodes] using hexp3
  have hcross2 : (∑ i : Fin 4, ∑ j : Fin 4,
      (calvoIMEX3Tableau α₁).explicit.weights i *
        (calvoIMEX3Tableau α₁).implicit.matrix i j *
        (calvoIMEX3Tableau α₁).implicit.nodes j) = 1 / 6 := by
    have himp3 := (ButcherTableau.isOrderThree_iff.mp himp).2.2
    simpa only [calvoIMEX3Tableau_explicit_weights, calvoIMEX3Tableau_implicit_weights] using himp3
  exact ⟨himp, hexp, hcross1, hcross2⟩

/-- Unconditional algebraic constraint preservation at stages `1, 2, 3` of `calvoIMEX3Tableau α₁`
for singular block mass matrices `daeMassOp V P` when `dt ≠ 0` and `(N x).2 = 0`. -/
theorem calvoIMEX3Tableau_snd_comp_succ_eq_zero {α₁ : ℝ} {V P : Type*} [AddCommGroup V]
    [Module ℝ V] [AddCommGroup P] [Module ℝ P] {L : (V × P) →ₗ[ℝ] (V × P)}
    {N : (V × P) → (V × P)} {dt : ℝ} {u₀ : V × P} {X : Fin 4 → V × P} (hdt : dt ≠ 0)
    (hN : ∀ x, (N x).2 = 0)
    (hX : (calvoIMEX3Tableau α₁).IsDAEStageSolution (daeMassOp V P) L N dt u₀ X)
    (i : Fin 3) :
    ((LinearMap.snd ℝ V P).comp L) (X i.succ) = 0 :=
  (calvoIMEX3Tableau α₁).snd_comp_succ_eq_zero_of_first_col_zero
    (calvoIMEX3Tableau_isDIRKExplicit α₁).1
    (fun j ↦ calvoIMEX3Tableau_implicit_col_zero α₁ j.succ)
    (fun j ↦ by rw [calvoIMEX3Tableau_implicit_diag_succ]; exact dirk3Nu_ne_zero)
    hdt hN hX i

end FamilyProperties

/-! ### Canonical Specialization `Calvo(3,4,3)` (`α₁ = -0.35`) -/

section Calvo343

/-- `calvo343Tableau` is node-consistent (including shared nodes `c = ĉ`). -/
theorem calvo343Tableau_isNodeConsistent : calvo343Tableau.IsNodeConsistent :=
  calvoIMEX3Tableau_isNodeConsistent calvo343Alpha1

/-- `calvo343Tableau` is DIRK–explicit. -/
theorem calvo343Tableau_isDIRKExplicit : calvo343Tableau.IsDIRKExplicit :=
  calvoIMEX3Tableau_isDIRKExplicit calvo343Alpha1

/-- The implicit component of `calvo343Tableau` is stiffly accurate. -/
theorem calvo343Tableau_implicit_isStifflyAccurate :
    calvo343Tableau.implicit.IsStifflyAccurate :=
  calvoIMEX3Tableau_implicit_isStifflyAccurate calvo343Alpha1

/-- The explicit component of `calvo343Tableau` is not stiffly accurate. -/
theorem not_calvo343Tableau_explicit_isStifflyAccurate :
    ¬ calvo343Tableau.explicit.IsStifflyAccurate :=
  not_calvoIMEX3Tableau_explicit_isStifflyAccurate calvo343Alpha1

/-- `calvo343Tableau` satisfies all classical and coupled order-3 IMEX Butcher conditions. -/
theorem calvo343Tableau_isIMEXOrderThree : calvo343Tableau.IsIMEXOrderThree :=
  calvoIMEX3Tableau_isIMEXOrderThree calvo343Alpha1

/-- Unconditional algebraic constraint preservation at the final internal stage `X 3` of
`calvo343Tableau` for singular block mass matrices `daeMassOp V P`. -/
theorem calvo343Tableau_snd_comp_last_eq_zero {V P : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup P] [Module ℝ P] {L : (V × P) →ₗ[ℝ] (V × P)} {N : (V × P) → (V × P)}
    {dt : ℝ} {u₀ : V × P} {X : Fin 4 → V × P} (hdt : dt ≠ 0) (hN : ∀ x, (N x).2 = 0)
    (hX : calvo343Tableau.IsDAEStageSolution (daeMassOp V P) L N dt u₀ X) :
    ((LinearMap.snd ℝ V P).comp L) (X (Fin.last 3)) = 0 :=
  calvoIMEX3Tableau_snd_comp_succ_eq_zero hdt hN hX (Fin.last 2)

end Calvo343

/-! ### Rational Approximation Bound for `dirk3Nu` -/

section GammaApproximation

private def dirk3Poly (x : ℝ) : ℝ := 6 * x ^ 3 - 18 * x ^ 2 + 9 * x - 1

private lemma dirk3Poly_dirk3Nu : dirk3Poly dirk3Nu = 0 := dirk3Nu_poly

private lemma dirk3Poly_strictAntiOn :
    StrictAntiOn dirk3Poly (Set.Icc (1 / 3 : ℝ) (1 / 2)) := by
  intro x hx y hy hxy
  have hdiff : dirk3Poly y - dirk3Poly x =
      (y - x) * (6 * ((1 - x) ^ 2 + (1 - y) ^ 2 + (1 - x) * (1 - y)) - 9) := by
    dsimp only [dirk3Poly]
    ring
  have hux : 0 ≤ 1 - x := by linarith [hx.2]
  have huy : 0 ≤ 1 - y := by linarith [hy.2]
  have hux_le : 1 - x ≤ 2 / 3 := by linarith [hx.1]
  have huy_le : 1 - y ≤ 2 / 3 := by linarith [hy.1]
  have hquad : 6 * ((1 - x) ^ 2 + (1 - y) ^ 2 + (1 - x) * (1 - y)) - 9 < 0 := by nlinarith
  have hpos : 0 < y - x := sub_pos.mpr hxy
  have hlt : (y - x) * (6 * ((1 - x) ^ 2 + (1 - y) ^ 2 + (1 - x) * (1 - y)) - 9) < 0 :=
    mul_neg_of_pos_of_neg hpos hquad
  linarith

/-- The 13-digit rational constant `1767732205903 / 4055673282236` used for the Calvo–de Frutos–
Novo scheme approximates the exact cubic root `dirk3Nu` to within `10 ^ (-24)`. -/
theorem abs_gamma_rat_sub_dirk3Nu_lt :
    |(1767732205903 / 4055673282236 : ℝ) - dirk3Nu| < (10 : ℝ) ^ (-24 : ℤ) := by
  set r : ℝ := 1767732205903 / 4055673282236
  set eps : ℝ := (10 : ℝ) ^ (-25 : ℤ)
  have hr_lo_mem : r - eps ∈ Set.Icc (1 / 3 : ℝ) (1 / 2) := by norm_num [r, eps]
  have hr_hi_mem : r + eps ∈ Set.Icc (1 / 3 : ℝ) (1 / 2) := by norm_num [r, eps]
  have hpa : 0 < dirk3Poly (r - eps) := by unfold dirk3Poly; norm_num [r, eps]
  have hpb : dirk3Poly (r + eps) < 0 := by unfold dirk3Poly; norm_num [r, eps]
  have hlt_left : r - eps < dirk3Nu :=
    (dirk3Poly_strictAntiOn.lt_iff_gt dirk3Nu_mem_Icc hr_lo_mem).mp
      (by linarith [dirk3Poly_dirk3Nu])
  have hlt_right : dirk3Nu < r + eps :=
    (dirk3Poly_strictAntiOn.lt_iff_gt hr_hi_mem dirk3Nu_mem_Icc).mp
      (by linarith [dirk3Poly_dirk3Nu])
  have habs_lt : |r - dirk3Nu| < eps := abs_lt.mpr ⟨by linarith, by linarith⟩
  have heps_lt : eps < (10 : ℝ) ^ (-24 : ℤ) := by norm_num [eps]
  exact habs_lt.trans heps_lt

end GammaApproximation

end NumericalAnalysis.TimeIntegration
