/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumericalAnalysis.TimeIntegration.DIRKTableaus

/-!
# Stiffly Accurate Boscarino–Pareschi–Russo Type II IMEX Runge–Kutta Tableaus

Stiffly accurate Type II implicit–explicit (IMEX) Runge–Kutta Butcher tableaus of
Boscarino–Pareschi–Russo, featuring non-padded implicit initial stages (`c ≠ ĉ`):

1. The 2-stage, 2nd-order BPR Type II IMEX tableau `bpr2Tableau` with parameter
   `η = 1 / √2` and coupling parameter `δ = 1 - 1 / (2 * η) = 1 - η = dirk2Nu`.
2. The unique cubic parameter `bpr3Gamma ∈ [2 / 5, 1 / 2]` solving `6 x^3 - 18 x^2 + 9 x - 1 = 0`
   together with its tight 12-digit rational enclosure.
3. The exact 4-stage, 3rd-order BPR Type II IMEX tableau `bpr3Tableau` in `ℚ[γ]` (implicitly
   stiffly accurate, DIRK–explicit, satisfying all classical and coupled order-3 IMEX conditions)
   and its 12-digit decimal approximation `bpr3ApproxTableau` with entrywise distance
   `< 10 ^ (-9 : ℤ)`.

All results are proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

- `bpr2Eta`, `bpr2Delta`, `bpr2Tableau`: 2-stage, 2nd-order BPR Type II IMEX parameter and tableau.
- `bpr3Gamma`, `bpr3Tableau`: unique cubic parameter `γ ∈ [2 / 5, 1 / 2]` and exact 4-stage,
  3rd-order BPR Type II IMEX tableau.
- `bpr3ApproxTableau`: 12-digit decimal approximation of `bpr3Tableau`.

## Main results

- `bpr2Delta_eq_sub_eta`, `bpr2Delta_eq_dirk2Nu`, `bpr2Tableau_implicit_isNodeConsistent`,
  `bpr2Tableau_explicit_isNodeConsistent`, `bpr2Tableau_isDIRKExplicit`,
  `bpr2Tableau_isIMEXOrderTwo`, `bpr2Tableau_isIMEXOrderOne`, `not_bpr2Tableau_hasSharedNodes`,
  `not_bpr2Tableau_isIMEXOrderThree`, `bpr2Tableau_snd_comp_eq_zero`: order, non-shared nodes, and
  unconditional DAE constraint preservation for `bpr2Tableau`.
- `existsUnique_bpr3Gamma_root`, `bpr3Gamma_mem_Icc`, `bpr3Gamma_poly`, `bpr3Gamma_eq_of_mem_Icc`,
  `bpr3Gamma_eq_dirk3Nu`, `bpr3Gamma_ne_zero`, `bpr3Gamma_gt`, `bpr3Gamma_lt`: uniqueness, SDIRK
  identification, and 12-digit rational enclosure for `bpr3Gamma`.
- `bpr3Tableau_implicit_diag`, `bpr3Tableau_implicit_isNodeConsistent`,
  `bpr3Tableau_explicit_isNodeConsistent`, `bpr3Tableau_isDIRKExplicit`,
  `bpr3Tableau_isStifflyAccurate`, `not_bpr3Tableau_explicit_isStifflyAccurate`,
  `bpr3Tableau_isIMEXOrderThree`, `bpr3Tableau_isIMEXOrderTwo`, `bpr3Tableau_isIMEXOrderOne`,
  `not_bpr3Tableau_hasSharedNodes`, `bpr3Tableau_snd_comp_eq_zero`: stiff accuracy, order-3 IMEX
  conditions, and unconditional DAE constraint preservation for `bpr3Tableau`.
- `bpr3ApproxTableau_implicit_isNodeConsistent`, `bpr3ApproxTableau_explicit_isNodeConsistent`,
  `bpr3ApproxTableau_isDIRKExplicit`, `bpr3ApproxTableau_isStifflyAccurate`,
  `not_bpr3ApproxTableau_hasSharedNodes`, `bpr3ApproxTableau_implicit_matrix_dist_lt`,
  `bpr3ApproxTableau_implicit_weights_dist_lt`, `bpr3ApproxTableau_implicit_nodes_dist_lt`,
  `bpr3ApproxTableau_explicit_matrix_dist_lt`, `bpr3ApproxTableau_explicit_weights_dist_lt`,
  `bpr3ApproxTableau_explicit_nodes_dist_lt`: structural verification and `< 10 ^ (-9 : ℤ)`
  entrywise perturbation bounds for `bpr3ApproxTableau`.

## References

- S. Boscarino, L. Pareschi, and G. Russo, *Implicit-Explicit Methods for Evolutionary Partial
  Differential Equations*, SIAM, 2024.
- U. M. Ascher, S. J. Ruuth, and R. J. Spiteri, *Implicit–explicit Runge–Kutta methods for
  time-dependent partial differential equations*, Appl. Numer. Math. **25** (1997), no. 2–3,
  151–167.
- E. Hairer and G. Wanner, *Solving Ordinary Differential Equations II: Stiff and
  Differential-Algebraic Problems*, 2nd rev. ed., Springer Series in Computational Mathematics
  **14**, Springer-Verlag, Berlin, 1996, Chapters IV and VI, ISBN 978-3-540-60452-5.

## Tags

IMEX Runge-Kutta, Boscarino-Pareschi-Russo, Butcher tableau, stiff accuracy,
differential-algebraic equations
-/

public section

/-! ### Two-Stage Second-Order BPR Type II IMEX Tableau -/

section BPR2

/-- Stage parameter `η = 1 / √2` of the 2-stage, 2nd-order Boscarino–Pareschi–Russo Type II
IMEX Runge–Kutta tableau. -/
@[expose] noncomputable def bpr2Eta : ℝ := 1 / Real.sqrt 2

/-- Definitional unfolding of `bpr2Eta`. -/
lemma bpr2Eta_def : bpr2Eta = 1 / Real.sqrt 2 := rfl

/-- Positivity `0 < bpr2Eta`. -/
theorem bpr2Eta_pos : 0 < bpr2Eta := by
  rw [bpr2Eta_def]
  positivity

/-- Nonvanishing `bpr2Eta ≠ 0`. -/
theorem bpr2Eta_ne_zero : bpr2Eta ≠ 0 := bpr2Eta_pos.ne'

/-- Quadratic identity `bpr2Eta ^ 2 = 1 / 2`. -/
theorem bpr2Eta_sq : bpr2Eta ^ 2 = 1 / 2 := by
  rw [bpr2Eta_def, div_pow, one_pow, Real.sq_sqrt (by norm_num)]

/-- Rationalized form `bpr2Eta = √2 / 2`. -/
theorem bpr2Eta_eq_sqrt_div_two : bpr2Eta = Real.sqrt 2 / 2 := by
  rw [bpr2Eta_def]
  have hsqrt : Real.sqrt 2 ≠ 0 := by positivity
  field_simp
  rw [Real.sq_sqrt (by norm_num)]

/-- Implicit coupling parameter `δ = 1 - 1 / (2 * bpr2Eta)` of `bpr2Tableau`. -/
@[expose] noncomputable def bpr2Delta : ℝ := 1 - 1 / (2 * bpr2Eta)

/-- Definitional unfolding of `bpr2Delta`. -/
lemma bpr2Delta_def : bpr2Delta = 1 - 1 / (2 * bpr2Eta) := rfl

/-- Identity `bpr2Delta = 1 - bpr2Eta` (since `2 * bpr2Eta ^ 2 = 1`). -/
theorem bpr2Delta_eq_sub_eta : bpr2Delta = 1 - bpr2Eta := by
  rw [bpr2Delta_def]
  have hne : bpr2Eta ≠ 0 := bpr2Eta_ne_zero
  have hsq : bpr2Eta ^ 2 = 1 / 2 := bpr2Eta_sq
  field_simp
  linear_combination 2 * hsq

/-- Equality `bpr2Delta = dirk2Nu` with the 2-stage SDIRK parameter `1 - √2 / 2`. -/
theorem bpr2Delta_eq_dirk2Nu : bpr2Delta = dirk2Nu := by
  rw [bpr2Delta_eq_sub_eta, bpr2Eta_eq_sqrt_div_two, dirk2Nu_def]

/-- The 2-stage, 2nd-order Boscarino–Pareschi–Russo Type II IMEX Runge–Kutta tableau with
implicit `A = [[1 - η, 0], [η - δ, δ]]`, `b = [1/2, 1/2]`, `c = [1 - η, η]` and explicit
`Â = [[0, 0], [1, 0]]`, `b̂ = [1/2, 1/2]`, `ĉ = [0, 1]`. -/
@[expose] noncomputable def bpr2Tableau : IMEXButcherTableau 2 where
  implicit :=
    { matrix := Matrix.of fun i j ↦
        match i.1, j.1 with
        | 0, 0 => 1 - bpr2Eta
        | 1, 0 => bpr2Eta - bpr2Delta
        | 1, 1 => bpr2Delta
        | _, _ => 0
      weights := fun i ↦ match i.1 with | 0 => 1 / 2 | _ => 1 / 2
      nodes := fun i ↦ match i.1 with | 0 => 1 - bpr2Eta | _ => bpr2Eta }
  explicit :=
    { matrix := Matrix.of fun i j ↦
        match i.1, j.1 with
        | 1, 0 => 1
        | _, _ => 0
      weights := fun i ↦ match i.1 with | 0 => 1 / 2 | _ => 1 / 2
      nodes := fun i ↦ match i.1 with | 0 => 0 | _ => 1 }

/-- Definitional unfolding of `bpr2Tableau`. -/
lemma bpr2Tableau_def :
    bpr2Tableau =
      ⟨⟨Matrix.of fun i j ↦
          match i.1, j.1 with
          | 0, 0 => 1 - bpr2Eta
          | 1, 0 => bpr2Eta - bpr2Delta
          | 1, 1 => bpr2Delta
          | _, _ => 0,
        fun i ↦ match i.1 with | 0 => 1 / 2 | _ => 1 / 2,
        fun i ↦ match i.1 with | 0 => 1 - bpr2Eta | _ => bpr2Eta⟩,
       ⟨Matrix.of fun i j ↦
          match i.1, j.1 with
          | 1, 0 => 1
          | _, _ => 0,
        fun i ↦ match i.1 with | 0 => 1 / 2 | _ => 1 / 2,
        fun i ↦ match i.1 with | 0 => 0 | _ => 1⟩⟩ := rfl

@[simp, grind =] lemma bpr2Tableau_implicit_matrix_zero_zero :
    bpr2Tableau.implicit.matrix 0 0 = 1 - bpr2Eta := rfl

@[simp, grind =] lemma bpr2Tableau_implicit_matrix_zero_one :
    bpr2Tableau.implicit.matrix 0 1 = 0 := rfl

@[simp, grind =] lemma bpr2Tableau_implicit_matrix_one_zero :
    bpr2Tableau.implicit.matrix 1 0 = bpr2Eta - bpr2Delta := rfl

@[simp, grind =] lemma bpr2Tableau_implicit_matrix_one_one :
    bpr2Tableau.implicit.matrix 1 1 = bpr2Delta := rfl

@[simp, grind =] lemma bpr2Tableau_implicit_weights_zero :
    bpr2Tableau.implicit.weights 0 = 1 / 2 := rfl

@[simp, grind =] lemma bpr2Tableau_implicit_weights_one :
    bpr2Tableau.implicit.weights 1 = 1 / 2 := rfl

@[simp, grind =] lemma bpr2Tableau_implicit_nodes_zero :
    bpr2Tableau.implicit.nodes 0 = 1 - bpr2Eta := rfl

@[simp, grind =] lemma bpr2Tableau_implicit_nodes_one :
    bpr2Tableau.implicit.nodes 1 = bpr2Eta := rfl

@[simp, grind =] lemma bpr2Tableau_explicit_matrix_zero_zero :
    bpr2Tableau.explicit.matrix 0 0 = 0 := rfl

@[simp, grind =] lemma bpr2Tableau_explicit_matrix_zero_one :
    bpr2Tableau.explicit.matrix 0 1 = 0 := rfl

@[simp, grind =] lemma bpr2Tableau_explicit_matrix_one_zero :
    bpr2Tableau.explicit.matrix 1 0 = 1 := rfl

@[simp, grind =] lemma bpr2Tableau_explicit_matrix_one_one :
    bpr2Tableau.explicit.matrix 1 1 = 0 := rfl

@[simp, grind =] lemma bpr2Tableau_explicit_weights_zero :
    bpr2Tableau.explicit.weights 0 = 1 / 2 := rfl

@[simp, grind =] lemma bpr2Tableau_explicit_weights_one :
    bpr2Tableau.explicit.weights 1 = 1 / 2 := rfl

@[simp, grind =] lemma bpr2Tableau_explicit_nodes_zero :
    bpr2Tableau.explicit.nodes 0 = 0 := rfl

@[simp, grind =] lemma bpr2Tableau_explicit_nodes_one :
    bpr2Tableau.explicit.nodes 1 = 1 := rfl

/-- The implicit Butcher tableau of `bpr2Tableau` is node-consistent. -/
theorem bpr2Tableau_implicit_isNodeConsistent : bpr2Tableau.implicit.IsNodeConsistent := by
  rw [ButcherTableau.isNodeConsistent_iff]
  intro i
  fin_cases i <;> simp [Fin.sum_univ_two]

/-- The explicit Butcher tableau of `bpr2Tableau` is node-consistent. -/
theorem bpr2Tableau_explicit_isNodeConsistent : bpr2Tableau.explicit.IsNodeConsistent := by
  rw [ButcherTableau.isNodeConsistent_iff]
  intro i
  fin_cases i <;> simp [Fin.sum_univ_two]

/-- `bpr2Tableau` is DIRK–explicit. -/
theorem bpr2Tableau_isDIRKExplicit : bpr2Tableau.IsDIRKExplicit := by
  rw [IMEXButcherTableau.isDIRKExplicit_iff, ButcherTableau.isDiagonallyImplicit_iff,
    ButcherTableau.isExplicit_iff]
  refine ⟨fun i j hij ↦ ?_, fun i j hij ↦ ?_⟩ <;>
    fin_cases i <;> fin_cases j <;> simp_all

/-- `bpr2Tableau` satisfies all classical and coupled order-2 IMEX Butcher conditions. -/
theorem bpr2Tableau_isIMEXOrderTwo : bpr2Tableau.IsIMEXOrderTwo := by
  rw [IMEXButcherTableau.isIMEXOrderTwo_iff, ButcherTableau.isOrderTwo_iff,
    ButcherTableau.isOrderOne_iff, ButcherTableau.isOrderTwo_iff,
    ButcherTableau.isOrderOne_iff]
  simp only [Fin.sum_univ_two, bpr2Tableau_implicit_weights_zero,
    bpr2Tableau_implicit_weights_one, bpr2Tableau_implicit_nodes_zero,
    bpr2Tableau_implicit_nodes_one, bpr2Tableau_explicit_weights_zero,
    bpr2Tableau_explicit_weights_one, bpr2Tableau_explicit_nodes_zero,
    bpr2Tableau_explicit_nodes_one]
  refine ⟨⟨by ring, by ring⟩, ⟨by ring, by ring⟩, by ring, by ring⟩

/-- `bpr2Tableau` satisfies the classical order-1 IMEX Butcher conditions. -/
theorem bpr2Tableau_isIMEXOrderOne : bpr2Tableau.IsIMEXOrderOne :=
  bpr2Tableau_isIMEXOrderTwo.isIMEXOrderOne

/-- `bpr2Tableau` does not have shared stage nodes (`c 0 = 1 - η ≠ 0 = ĉ 0`). -/
theorem not_bpr2Tableau_hasSharedNodes : ¬ bpr2Tableau.HasSharedNodes := by
  rw [IMEXButcherTableau.hasSharedNodes_iff]
  intro h
  have h0 := congrFun h 0
  simp only [bpr2Tableau_implicit_nodes_zero, bpr2Tableau_explicit_nodes_zero] at h0
  have hpos : 0 < 1 - bpr2Eta := by
    rw [← bpr2Delta_eq_sub_eta, bpr2Delta_eq_dirk2Nu]
    exact dirk2Nu_pos
  linarith

/-- `bpr2Tableau` does not satisfy the order-3 IMEX Butcher conditions. -/
theorem not_bpr2Tableau_isIMEXOrderThree : ¬ bpr2Tableau.IsIMEXOrderThree := by
  intro h
  have h3 := (ButcherTableau.isOrderThree_iff.mp
    (IMEXButcherTableau.isIMEXOrderThree_iff.mp h).2.2.1).2.1
  simp only [Fin.sum_univ_two, bpr2Tableau_explicit_weights_zero,
    bpr2Tableau_explicit_weights_one, bpr2Tableau_explicit_nodes_zero,
    bpr2Tableau_explicit_nodes_one] at h3
  norm_num at h3

/-- Every stage `X i` (`i = 0, 1`) of a semi-discrete DAE solution for `bpr2Tableau` with
`daeMassOp V P` satisfies the algebraic constraint `((LinearMap.snd ℝ V P).comp L) (X i) = 0`
unconditionally whenever `dt ≠ 0` and `(N x).2 = 0`. -/
theorem bpr2Tableau_snd_comp_eq_zero {V P : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup P] [Module ℝ P] {L : (V × P) →ₗ[ℝ] (V × P)} {N : (V × P) → (V × P)}
    {dt : ℝ} {u₀ : V × P} {X : Fin 2 → V × P} (hdt : dt ≠ 0)
    (hN : ∀ x : V × P, (N x).2 = 0)
    (hX : bpr2Tableau.IsDAEStageSolution (daeMassOp V P) L N dt u₀ X) (i : Fin 2) :
    ((LinearMap.snd ℝ V P).comp L) (X i) = 0 := by
  refine IMEXButcherTableau.snd_comp_eq_zero_of_isDiagonallyImplicit
    bpr2Tableau_isDIRKExplicit.1 (fun j ↦ ?_) hdt hN hX i
  fin_cases j
  · simp only [Fin.zero_eta, Fin.isValue, bpr2Tableau_implicit_matrix_zero_zero,
      ← bpr2Delta_eq_sub_eta, bpr2Delta_eq_dirk2Nu]
    exact dirk2Nu_ne_zero
  · simp only [Fin.mk_one, Fin.isValue, bpr2Tableau_implicit_matrix_one_one, bpr2Delta_eq_dirk2Nu]
    exact dirk2Nu_ne_zero

end BPR2

/-! ### Four-Stage Third-Order BPR Type II Cubic Root and Tableau -/

section BPR3

/-- Existence and uniqueness of the root of `6 * x ^ 3 - 18 * x ^ 2 + 9 * x - 1 = 0` in
`Set.Icc (2 / 5 : ℝ) (1 / 2)`. -/
theorem existsUnique_bpr3Gamma_root :
    ∃! x ∈ Set.Icc (2 / 5 : ℝ) (1 / 2), 6 * x ^ 3 - 18 * x ^ 2 + 9 * x - 1 = 0 := by
  refine ⟨dirk3Nu, ⟨⟨by linarith [dirk3Nu_gt], dirk3Nu_mem_Icc.2⟩, dirk3Nu_poly⟩,
    fun y ⟨hy_mem, hy_poly⟩ ↦
      dirk3Nu_eq_of_mem_Icc ⟨by linarith [hy_mem.1], hy_mem.2⟩ hy_poly⟩

/-- Unique real root `γ ∈ [2 / 5, 1 / 2]` of `6 x ^ 3 - 18 x ^ 2 + 9 x - 1 = 0` for the
4-stage, 3rd-order Boscarino–Pareschi–Russo Type II IMEX tableau. -/
@[expose] noncomputable def bpr3Gamma : ℝ := Classical.choose existsUnique_bpr3Gamma_root.exists

/-- Definitional unfolding of `bpr3Gamma`. -/
lemma bpr3Gamma_def : bpr3Gamma = Classical.choose existsUnique_bpr3Gamma_root.exists := rfl

/-- Membership `bpr3Gamma ∈ Set.Icc (2 / 5 : ℝ) (1 / 2)`. -/
theorem bpr3Gamma_mem_Icc : bpr3Gamma ∈ Set.Icc (2 / 5 : ℝ) (1 / 2) :=
  (Classical.choose_spec existsUnique_bpr3Gamma_root.exists).1

/-- Defining cubic polynomial identity
`6 * bpr3Gamma ^ 3 - 18 * bpr3Gamma ^ 2 + 9 * bpr3Gamma - 1 = 0`. -/
theorem bpr3Gamma_poly : 6 * bpr3Gamma ^ 3 - 18 * bpr3Gamma ^ 2 + 9 * bpr3Gamma - 1 = 0 :=
  (Classical.choose_spec existsUnique_bpr3Gamma_root.exists).2

/-- Uniqueness characterization of `bpr3Gamma` on `Set.Icc (2 / 5 : ℝ) (1 / 2)`. -/
theorem bpr3Gamma_eq_of_mem_Icc {x : ℝ} (hx : x ∈ Set.Icc (2 / 5 : ℝ) (1 / 2))
    (hpoly : 6 * x ^ 3 - 18 * x ^ 2 + 9 * x - 1 = 0) : x = bpr3Gamma :=
  existsUnique_bpr3Gamma_root.unique ⟨hx, hpoly⟩ ⟨bpr3Gamma_mem_Icc, bpr3Gamma_poly⟩

/-- Identification `bpr3Gamma = dirk3Nu` with the 3-stage stiffly accurate SDIRK parameter. -/
theorem bpr3Gamma_eq_dirk3Nu : bpr3Gamma = dirk3Nu :=
  dirk3Nu_eq_of_mem_Icc ⟨by linarith [bpr3Gamma_mem_Icc.1], bpr3Gamma_mem_Icc.2⟩ bpr3Gamma_poly

/-- Nonvanishing `bpr3Gamma ≠ 0`. -/
theorem bpr3Gamma_ne_zero : bpr3Gamma ≠ 0 := by
  linarith [bpr3Gamma_mem_Icc.1]

/-- Tight rational lower bound `(435866521508 : ℝ) / 10 ^ 12 < bpr3Gamma`. -/
theorem bpr3Gamma_gt : (435866521508 : ℝ) / 10 ^ 12 < bpr3Gamma := by
  rw [bpr3Gamma_eq_dirk3Nu]
  exact lt_trans (by norm_num) dirk3Nu_gt

/-- Tight rational upper bound `bpr3Gamma < (435866521509 : ℝ) / 10 ^ 12`. -/
theorem bpr3Gamma_lt : bpr3Gamma < (435866521509 : ℝ) / 10 ^ 12 := by
  rw [bpr3Gamma_eq_dirk3Nu]
  exact lt_trans dirk3Nu_lt (by norm_num)

/-- The exact 4-stage, 3rd-order Boscarino–Pareschi–Russo Type II IMEX Runge–Kutta tableau
`bpr3Tableau` in `ℚ[γ]` with `γ = bpr3Gamma`. -/
@[expose] noncomputable def bpr3Tableau : IMEXButcherTableau 4 where
  implicit :=
    { matrix := Matrix.of fun i j ↦
        match i.1, j.1 with
        | 0, 0 => bpr3Gamma
        | 1, 1 => bpr3Gamma
        | 2, 1 => (1 - bpr3Gamma) / 2
        | 2, 2 => bpr3Gamma
        | 3, 1 => (-6 * bpr3Gamma ^ 2 + 16 * bpr3Gamma - 1) / 4
        | 3, 2 => (6 * bpr3Gamma ^ 2 - 20 * bpr3Gamma + 5) / 4
        | 3, 3 => bpr3Gamma
        | _, _ => 0
      weights := fun i ↦
        match i.1 with
        | 0 => 0
        | 1 => (-6 * bpr3Gamma ^ 2 + 16 * bpr3Gamma - 1) / 4
        | 2 => (6 * bpr3Gamma ^ 2 - 20 * bpr3Gamma + 5) / 4
        | _ => bpr3Gamma
      nodes := fun i ↦
        match i.1 with
        | 0 => bpr3Gamma
        | 1 => bpr3Gamma
        | 2 => (1 + bpr3Gamma) / 2
        | _ => 1 }
  explicit :=
    { matrix := Matrix.of fun i j ↦
        match i.1, j.1 with
        | 1, 0 => bpr3Gamma
        | 2, 0 => (-8 + 35 * bpr3Gamma - 12 * bpr3Gamma ^ 2) / 4
        | 2, 1 => (10 - 33 * bpr3Gamma + 12 * bpr3Gamma ^ 2) / 4
        | 3, 0 => (41 - 84 * bpr3Gamma + 30 * bpr3Gamma ^ 2) / 16
        | 3, 1 => (-65 + 212 * bpr3Gamma - 78 * bpr3Gamma ^ 2) / 16
        | 3, 2 => (5 - 16 * bpr3Gamma + 6 * bpr3Gamma ^ 2) / 2
        | _, _ => 0
      weights := fun i ↦
        match i.1 with
        | 0 => 0
        | 1 => (-6 * bpr3Gamma ^ 2 + 16 * bpr3Gamma - 1) / 4
        | 2 => (6 * bpr3Gamma ^ 2 - 20 * bpr3Gamma + 5) / 4
        | _ => bpr3Gamma
      nodes := fun i ↦
        match i.1 with
        | 0 => 0
        | 1 => bpr3Gamma
        | 2 => (1 + bpr3Gamma) / 2
        | _ => 1 }

/-- Definitional unfolding of `bpr3Tableau`. -/
lemma bpr3Tableau_def :
    bpr3Tableau =
      ⟨⟨Matrix.of fun i j ↦
          match i.1, j.1 with
          | 0, 0 => bpr3Gamma
          | 1, 1 => bpr3Gamma
          | 2, 1 => (1 - bpr3Gamma) / 2
          | 2, 2 => bpr3Gamma
          | 3, 1 => (-6 * bpr3Gamma ^ 2 + 16 * bpr3Gamma - 1) / 4
          | 3, 2 => (6 * bpr3Gamma ^ 2 - 20 * bpr3Gamma + 5) / 4
          | 3, 3 => bpr3Gamma
          | _, _ => 0,
        fun i ↦
          match i.1 with
          | 0 => 0
          | 1 => (-6 * bpr3Gamma ^ 2 + 16 * bpr3Gamma - 1) / 4
          | 2 => (6 * bpr3Gamma ^ 2 - 20 * bpr3Gamma + 5) / 4
          | _ => bpr3Gamma,
        fun i ↦
          match i.1 with
          | 0 => bpr3Gamma
          | 1 => bpr3Gamma
          | 2 => (1 + bpr3Gamma) / 2
          | _ => 1⟩,
       ⟨Matrix.of fun i j ↦
          match i.1, j.1 with
          | 1, 0 => bpr3Gamma
          | 2, 0 => (-8 + 35 * bpr3Gamma - 12 * bpr3Gamma ^ 2) / 4
          | 2, 1 => (10 - 33 * bpr3Gamma + 12 * bpr3Gamma ^ 2) / 4
          | 3, 0 => (41 - 84 * bpr3Gamma + 30 * bpr3Gamma ^ 2) / 16
          | 3, 1 => (-65 + 212 * bpr3Gamma - 78 * bpr3Gamma ^ 2) / 16
          | 3, 2 => (5 - 16 * bpr3Gamma + 6 * bpr3Gamma ^ 2) / 2
          | _, _ => 0,
        fun i ↦
          match i.1 with
          | 0 => 0
          | 1 => (-6 * bpr3Gamma ^ 2 + 16 * bpr3Gamma - 1) / 4
          | 2 => (6 * bpr3Gamma ^ 2 - 20 * bpr3Gamma + 5) / 4
          | _ => bpr3Gamma,
        fun i ↦
          match i.1 with
          | 0 => 0
          | 1 => bpr3Gamma
          | 2 => (1 + bpr3Gamma) / 2
          | _ => 1⟩⟩ := rfl

/-- All four implicit stages `0, 1, 2, 3` of `bpr3Tableau` share the uniform diagonal entry
`bpr3Gamma`. -/
@[simp, grind =] theorem bpr3Tableau_implicit_diag (i : Fin 4) :
    bpr3Tableau.implicit.matrix i i = bpr3Gamma := by
  fin_cases i <;> rfl

@[simp, grind =] lemma bpr3Tableau_implicit_matrix_zero_one :
    bpr3Tableau.implicit.matrix 0 1 = 0 := rfl

@[simp, grind =] lemma bpr3Tableau_implicit_matrix_zero_two :
    bpr3Tableau.implicit.matrix 0 2 = 0 := rfl

@[simp, grind =] lemma bpr3Tableau_implicit_matrix_zero_three :
    bpr3Tableau.implicit.matrix 0 3 = 0 := rfl

@[simp, grind =] lemma bpr3Tableau_implicit_matrix_one_zero :
    bpr3Tableau.implicit.matrix 1 0 = 0 := rfl

@[simp, grind =] lemma bpr3Tableau_implicit_matrix_one_two :
    bpr3Tableau.implicit.matrix 1 2 = 0 := rfl

@[simp, grind =] lemma bpr3Tableau_implicit_matrix_one_three :
    bpr3Tableau.implicit.matrix 1 3 = 0 := rfl

@[simp, grind =] lemma bpr3Tableau_implicit_matrix_two_zero :
    bpr3Tableau.implicit.matrix 2 0 = 0 := rfl

@[simp, grind =] lemma bpr3Tableau_implicit_matrix_two_one :
    bpr3Tableau.implicit.matrix 2 1 = (1 - bpr3Gamma) / 2 := rfl

@[simp, grind =] lemma bpr3Tableau_implicit_matrix_two_three :
    bpr3Tableau.implicit.matrix 2 3 = 0 := rfl

@[simp, grind =] lemma bpr3Tableau_implicit_matrix_three_zero :
    bpr3Tableau.implicit.matrix 3 0 = 0 := rfl

@[simp, grind =] lemma bpr3Tableau_implicit_matrix_three_one :
    bpr3Tableau.implicit.matrix 3 1 = (-6 * bpr3Gamma ^ 2 + 16 * bpr3Gamma - 1) / 4 := rfl

@[simp, grind =] lemma bpr3Tableau_implicit_matrix_three_two :
    bpr3Tableau.implicit.matrix 3 2 = (6 * bpr3Gamma ^ 2 - 20 * bpr3Gamma + 5) / 4 := rfl

@[simp, grind =] lemma bpr3Tableau_implicit_weights_zero :
    bpr3Tableau.implicit.weights 0 = 0 := rfl

@[simp, grind =] lemma bpr3Tableau_implicit_weights_one :
    bpr3Tableau.implicit.weights 1 = (-6 * bpr3Gamma ^ 2 + 16 * bpr3Gamma - 1) / 4 := rfl

@[simp, grind =] lemma bpr3Tableau_implicit_weights_two :
    bpr3Tableau.implicit.weights 2 = (6 * bpr3Gamma ^ 2 - 20 * bpr3Gamma + 5) / 4 := rfl

@[simp, grind =] lemma bpr3Tableau_implicit_weights_three :
    bpr3Tableau.implicit.weights 3 = bpr3Gamma := rfl

@[simp, grind =] lemma bpr3Tableau_implicit_nodes_zero :
    bpr3Tableau.implicit.nodes 0 = bpr3Gamma := rfl

@[simp, grind =] lemma bpr3Tableau_implicit_nodes_one :
    bpr3Tableau.implicit.nodes 1 = bpr3Gamma := rfl

@[simp, grind =] lemma bpr3Tableau_implicit_nodes_two :
    bpr3Tableau.implicit.nodes 2 = (1 + bpr3Gamma) / 2 := rfl

@[simp, grind =] lemma bpr3Tableau_implicit_nodes_three :
    bpr3Tableau.implicit.nodes 3 = 1 := rfl

@[simp, grind =] lemma bpr3Tableau_explicit_matrix_zero_zero :
    bpr3Tableau.explicit.matrix 0 0 = 0 := rfl

@[simp, grind =] lemma bpr3Tableau_explicit_matrix_zero_one :
    bpr3Tableau.explicit.matrix 0 1 = 0 := rfl

@[simp, grind =] lemma bpr3Tableau_explicit_matrix_zero_two :
    bpr3Tableau.explicit.matrix 0 2 = 0 := rfl

@[simp, grind =] lemma bpr3Tableau_explicit_matrix_zero_three :
    bpr3Tableau.explicit.matrix 0 3 = 0 := rfl

@[simp, grind =] lemma bpr3Tableau_explicit_matrix_one_zero :
    bpr3Tableau.explicit.matrix 1 0 = bpr3Gamma := rfl

@[simp, grind =] lemma bpr3Tableau_explicit_matrix_one_one :
    bpr3Tableau.explicit.matrix 1 1 = 0 := rfl

@[simp, grind =] lemma bpr3Tableau_explicit_matrix_one_two :
    bpr3Tableau.explicit.matrix 1 2 = 0 := rfl

@[simp, grind =] lemma bpr3Tableau_explicit_matrix_one_three :
    bpr3Tableau.explicit.matrix 1 3 = 0 := rfl

@[simp, grind =] lemma bpr3Tableau_explicit_matrix_two_zero :
    bpr3Tableau.explicit.matrix 2 0 = (-8 + 35 * bpr3Gamma - 12 * bpr3Gamma ^ 2) / 4 := rfl

@[simp, grind =] lemma bpr3Tableau_explicit_matrix_two_one :
    bpr3Tableau.explicit.matrix 2 1 = (10 - 33 * bpr3Gamma + 12 * bpr3Gamma ^ 2) / 4 := rfl

@[simp, grind =] lemma bpr3Tableau_explicit_matrix_two_two :
    bpr3Tableau.explicit.matrix 2 2 = 0 := rfl

@[simp, grind =] lemma bpr3Tableau_explicit_matrix_two_three :
    bpr3Tableau.explicit.matrix 2 3 = 0 := rfl

@[simp, grind =] lemma bpr3Tableau_explicit_matrix_three_zero :
    bpr3Tableau.explicit.matrix 3 0 = (41 - 84 * bpr3Gamma + 30 * bpr3Gamma ^ 2) / 16 := rfl

@[simp, grind =] lemma bpr3Tableau_explicit_matrix_three_one :
    bpr3Tableau.explicit.matrix 3 1 = (-65 + 212 * bpr3Gamma - 78 * bpr3Gamma ^ 2) / 16 := rfl

@[simp, grind =] lemma bpr3Tableau_explicit_matrix_three_two :
    bpr3Tableau.explicit.matrix 3 2 = (5 - 16 * bpr3Gamma + 6 * bpr3Gamma ^ 2) / 2 := rfl

@[simp, grind =] lemma bpr3Tableau_explicit_matrix_three_three :
    bpr3Tableau.explicit.matrix 3 3 = 0 := rfl

@[simp, grind =] lemma bpr3Tableau_explicit_weights_zero :
    bpr3Tableau.explicit.weights 0 = 0 := rfl

@[simp, grind =] lemma bpr3Tableau_explicit_weights_one :
    bpr3Tableau.explicit.weights 1 = (-6 * bpr3Gamma ^ 2 + 16 * bpr3Gamma - 1) / 4 := rfl

@[simp, grind =] lemma bpr3Tableau_explicit_weights_two :
    bpr3Tableau.explicit.weights 2 = (6 * bpr3Gamma ^ 2 - 20 * bpr3Gamma + 5) / 4 := rfl

@[simp, grind =] lemma bpr3Tableau_explicit_weights_three :
    bpr3Tableau.explicit.weights 3 = bpr3Gamma := rfl

@[simp, grind =] lemma bpr3Tableau_explicit_nodes_zero :
    bpr3Tableau.explicit.nodes 0 = 0 := rfl

@[simp, grind =] lemma bpr3Tableau_explicit_nodes_one :
    bpr3Tableau.explicit.nodes 1 = bpr3Gamma := rfl

@[simp, grind =] lemma bpr3Tableau_explicit_nodes_two :
    bpr3Tableau.explicit.nodes 2 = (1 + bpr3Gamma) / 2 := rfl

@[simp, grind =] lemma bpr3Tableau_explicit_nodes_three :
    bpr3Tableau.explicit.nodes 3 = 1 := rfl

/-- The implicit Butcher tableau of `bpr3Tableau` is node-consistent. -/
theorem bpr3Tableau_implicit_isNodeConsistent : bpr3Tableau.implicit.IsNodeConsistent := by
  rw [ButcherTableau.isNodeConsistent_iff]
  intro i
  fin_cases i <;> simp [Fin.sum_univ_four] <;> ring

/-- The explicit Butcher tableau of `bpr3Tableau` is node-consistent. -/
theorem bpr3Tableau_explicit_isNodeConsistent : bpr3Tableau.explicit.IsNodeConsistent := by
  rw [ButcherTableau.isNodeConsistent_iff]
  intro i
  fin_cases i <;> simp [Fin.sum_univ_four] <;> ring

/-- `bpr3Tableau` is DIRK–explicit. -/
theorem bpr3Tableau_isDIRKExplicit : bpr3Tableau.IsDIRKExplicit := by
  rw [IMEXButcherTableau.isDIRKExplicit_iff, ButcherTableau.isDiagonallyImplicit_iff,
    ButcherTableau.isExplicit_iff]
  refine ⟨fun i j hij ↦ ?_, fun i j hij ↦ ?_⟩ <;>
    fin_cases i <;> fin_cases j <;> simp_all

/-- The implicit Butcher tableau of `bpr3Tableau` is stiffly accurate (`a_{3, j} = b_j`). -/
theorem bpr3Tableau_isStifflyAccurate : bpr3Tableau.implicit.IsStifflyAccurate := by
  rw [ButcherTableau.isStifflyAccurate_iff]
  intro j
  fin_cases j <;> simp

/-- `bpr3Tableau` does not have shared stage nodes (`c 0 = γ ≠ 0 = ĉ 0`). -/
theorem not_bpr3Tableau_hasSharedNodes : ¬ bpr3Tableau.HasSharedNodes := by
  rw [IMEXButcherTableau.hasSharedNodes_iff]
  intro h
  have h0 := congrFun h 0
  simp only [bpr3Tableau_implicit_nodes_zero, bpr3Tableau_explicit_nodes_zero] at h0
  exact bpr3Gamma_ne_zero h0

/-- The explicit Butcher tableau of `bpr3Tableau` is not stiffly accurate
(`â_{3, 3} = 0 ≠ γ = b̂_3`). -/
theorem not_bpr3Tableau_explicit_isStifflyAccurate :
    ¬ bpr3Tableau.explicit.IsStifflyAccurate := by
  rw [ButcherTableau.isStifflyAccurate_iff]
  intro h
  have h3 := h (Fin.last 3)
  change (0 : ℝ) = bpr3Gamma at h3
  exact bpr3Gamma_ne_zero h3.symm

/-- `bpr3Tableau` satisfies all classical and coupled order-3 IMEX Butcher conditions. -/
theorem bpr3Tableau_isIMEXOrderThree : bpr3Tableau.IsIMEXOrderThree := by
  have hpoly := bpr3Gamma_poly
  -- Step 1: Verify the six independent polynomial order conditions modulo `p(γ) = 0`.
  have hb1 : (∑ i : Fin 4, bpr3Tableau.implicit.weights i) = 1 := by
    simp [Fin.sum_univ_four]; ring
  have hbc : (∑ i : Fin 4, bpr3Tableau.implicit.weights i * bpr3Tableau.implicit.nodes i) =
      1 / 2 := by
    simp [Fin.sum_univ_four]; linear_combination -(1 / 8 : ℝ) * hpoly
  have hbc2 :
      (∑ i : Fin 4, bpr3Tableau.implicit.weights i * bpr3Tableau.implicit.nodes i ^ 2) = 1 / 3 := by
    simp [Fin.sum_univ_four]
    linear_combination (-(3 / 16 : ℝ) * bpr3Gamma + 1 / 48) * hpoly
  have hbAc :
      (∑ i : Fin 4, ∑ j : Fin 4,
        bpr3Tableau.implicit.weights i * bpr3Tableau.implicit.matrix i j *
          bpr3Tableau.implicit.nodes j) = 1 / 6 := by
    simp [Fin.sum_univ_four]
    linear_combination (-(3 / 8 : ℝ) * bpr3Gamma + 1 / 6) * hpoly
  have hbAhatc :
      (∑ i : Fin 4, ∑ j : Fin 4,
        bpr3Tableau.implicit.weights i * bpr3Tableau.explicit.matrix i j *
          bpr3Tableau.implicit.nodes j) = 1 / 6 := by
    simp [Fin.sum_univ_four]
    linear_combination (-(3 / 8 : ℝ) * bpr3Gamma + 1 / 6) * hpoly
  have hbAhatchat :
      (∑ i : Fin 4, ∑ j : Fin 4,
        bpr3Tableau.implicit.weights i * bpr3Tableau.explicit.matrix i j *
          bpr3Tableau.explicit.nodes j) = 1 / 6 := by
    simp [Fin.sum_univ_four]
    linear_combination ((3 / 4 : ℝ) * bpr3Gamma ^ 2 - (23 / 8 : ℝ) * bpr3Gamma + 1 / 6) * hpoly
  -- Step 2: Deduce the remaining mixed sums from `b = b̂`, `b₀ = 0`, `cⱼ = ĉⱼ` (`j ≥ 1`), and
  -- `a_{i,0} = 0`.
  have hbchat :
      (∑ i : Fin 4, bpr3Tableau.implicit.weights i * bpr3Tableau.explicit.nodes i) = 1 / 2 := by
    simpa [Fin.sum_univ_four] using hbc
  have hbchat2 :
      (∑ i : Fin 4, bpr3Tableau.implicit.weights i * bpr3Tableau.explicit.nodes i ^ 2) =
        1 / 3 := by
    simpa [Fin.sum_univ_four] using hbc2
  have hbcchat :
      (∑ i : Fin 4, bpr3Tableau.implicit.weights i * bpr3Tableau.implicit.nodes i *
        bpr3Tableau.explicit.nodes i) = 1 / 3 := by
    simpa [Fin.sum_univ_four, sq, mul_assoc] using hbc2
  have hbAchat :
      (∑ i : Fin 4, ∑ j : Fin 4,
        bpr3Tableau.implicit.weights i * bpr3Tableau.implicit.matrix i j *
          bpr3Tableau.explicit.nodes j) = 1 / 6 := by
    simpa [Fin.sum_univ_four] using hbAc
  have hw : bpr3Tableau.explicit.weights = bpr3Tableau.implicit.weights := by
    ext i; fin_cases i <;> rfl
  -- Step 3: Assemble all classical and coupled order-3 IMEX conditions.
  rw [IMEXButcherTableau.isIMEXOrderThree_iff, IMEXButcherTableau.isIMEXOrderTwo_iff,
    ButcherTableau.isOrderThree_iff, ButcherTableau.isOrderTwo_iff, ButcherTableau.isOrderOne_iff,
    ButcherTableau.isOrderThree_iff, ButcherTableau.isOrderTwo_iff, ButcherTableau.isOrderOne_iff,
    hw]
  exact ⟨⟨⟨hb1, hbc⟩, ⟨hb1, hbchat⟩, hbchat, hbc⟩, ⟨⟨hb1, hbc⟩, hbc2, hbAc⟩,
    ⟨⟨hb1, hbchat⟩, hbchat2, hbAhatchat⟩, hbchat2, hbc2, hbcchat, hbcchat, hbAchat, hbAhatc,
    hbAhatchat, hbAc, hbAchat, hbAhatc⟩

/-- `bpr3Tableau` satisfies all classical and coupled order-2 IMEX Butcher conditions. -/
theorem bpr3Tableau_isIMEXOrderTwo : bpr3Tableau.IsIMEXOrderTwo :=
  bpr3Tableau_isIMEXOrderThree.isIMEXOrderTwo

/-- `bpr3Tableau` satisfies the classical order-1 IMEX Butcher conditions. -/
theorem bpr3Tableau_isIMEXOrderOne : bpr3Tableau.IsIMEXOrderOne :=
  bpr3Tableau_isIMEXOrderThree.isIMEXOrderOne

/-- Every stage `X i` (`i = 0, 1, 2, 3`) of a semi-discrete DAE solution for `bpr3Tableau` with
`daeMassOp V P` satisfies the algebraic constraint `((LinearMap.snd ℝ V P).comp L) (X i) = 0`
unconditionally whenever `dt ≠ 0` and `(N x).2 = 0`. -/
theorem bpr3Tableau_snd_comp_eq_zero {V P : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup P] [Module ℝ P] {L : (V × P) →ₗ[ℝ] (V × P)} {N : (V × P) → (V × P)}
    {dt : ℝ} {u₀ : V × P} {X : Fin 4 → V × P} (hdt : dt ≠ 0)
    (hN : ∀ x : V × P, (N x).2 = 0)
    (hX : bpr3Tableau.IsDAEStageSolution (daeMassOp V P) L N dt u₀ X) (i : Fin 4) :
    ((LinearMap.snd ℝ V P).comp L) (X i) = 0 :=
  IMEXButcherTableau.snd_comp_eq_zero_of_isDiagonallyImplicit
    bpr3Tableau_isDIRKExplicit.1 (fun j ↦ by simp [bpr3Gamma_ne_zero]) hdt hN hX i

end BPR3

/-! ### Twelve-Digit Decimal Approximation of `bpr3Tableau` -/

section BPR3Approx

/-- Twelve-digit decimal approximation `bpr3ApproxTableau` of the 4-stage, 3rd-order BPR Type II
IMEX tableau `bpr3Tableau`. -/
@[expose] def bpr3ApproxTableau : IMEXButcherTableau 4 where
  implicit :=
    { matrix := Matrix.of fun i j ↦
        match i.1, j.1 with
        | 0, 0 => 0.435866521508
        | 1, 1 => 0.435866521508
        | 2, 1 => 0.282066739246
        | 2, 2 => 0.435866521508
        | 3, 1 => 1.208496649176
        | 3, 2 => -0.644363170684
        | 3, 3 => 0.435866521508
        | _, _ => 0
      weights := fun i ↦
        match i.1 with
        | 0 => 0
        | 1 => 1.208496649176
        | 2 => -0.644363170684
        | _ => 0.435866521508
      nodes := fun i ↦
        match i.1 with
        | 0 => 0.435866521508
        | 1 => 0.435866521508
        | 2 => 0.717933260754
        | _ => 1 }
  explicit :=
    { matrix := Matrix.of fun i j ↦
        match i.1, j.1 with
        | 1, 0 => 0.435866521508
        | 2, 0 => 1.243893189483
        | 2, 1 => -0.525959928729
        | 3, 0 => 0.630412558153
        | 3, 1 => 0.786580740199
        | 3, 2 => -0.416993298352
        | _, _ => 0
      weights := fun i ↦
        match i.1 with
        | 0 => 0
        | 1 => 1.208496649176
        | 2 => -0.644363170684
        | _ => 0.435866521508
      nodes := fun i ↦
        match i.1 with
        | 0 => 0
        | 1 => 0.435866521508
        | 2 => 0.717933260754
        | _ => 1 }

/-- Definitional unfolding of `bpr3ApproxTableau`. -/
lemma bpr3ApproxTableau_def :
    bpr3ApproxTableau =
      ⟨⟨Matrix.of fun i j ↦
          match i.1, j.1 with
          | 0, 0 => 0.435866521508
          | 1, 1 => 0.435866521508
          | 2, 1 => 0.282066739246
          | 2, 2 => 0.435866521508
          | 3, 1 => 1.208496649176
          | 3, 2 => -0.644363170684
          | 3, 3 => 0.435866521508
          | _, _ => 0,
        fun i ↦
          match i.1 with
          | 0 => 0
          | 1 => 1.208496649176
          | 2 => -0.644363170684
          | _ => 0.435866521508,
        fun i ↦
          match i.1 with
          | 0 => 0.435866521508
          | 1 => 0.435866521508
          | 2 => 0.717933260754
          | _ => 1⟩,
       ⟨Matrix.of fun i j ↦
          match i.1, j.1 with
          | 1, 0 => 0.435866521508
          | 2, 0 => 1.243893189483
          | 2, 1 => -0.525959928729
          | 3, 0 => 0.630412558153
          | 3, 1 => 0.786580740199
          | 3, 2 => -0.416993298352
          | _, _ => 0,
        fun i ↦
          match i.1 with
          | 0 => 0
          | 1 => 1.208496649176
          | 2 => -0.644363170684
          | _ => 0.435866521508,
        fun i ↦
          match i.1 with
          | 0 => 0
          | 1 => 0.435866521508
          | 2 => 0.717933260754
          | _ => 1⟩⟩ := rfl

@[simp, grind =] lemma bpr3ApproxTableau_implicit_matrix_zero_zero :
    bpr3ApproxTableau.implicit.matrix 0 0 = 0.435866521508 := rfl

@[simp, grind =] lemma bpr3ApproxTableau_implicit_matrix_zero_one :
    bpr3ApproxTableau.implicit.matrix 0 1 = 0 := rfl

@[simp, grind =] lemma bpr3ApproxTableau_implicit_matrix_zero_two :
    bpr3ApproxTableau.implicit.matrix 0 2 = 0 := rfl

@[simp, grind =] lemma bpr3ApproxTableau_implicit_matrix_zero_three :
    bpr3ApproxTableau.implicit.matrix 0 3 = 0 := rfl

@[simp, grind =] lemma bpr3ApproxTableau_implicit_matrix_one_zero :
    bpr3ApproxTableau.implicit.matrix 1 0 = 0 := rfl

@[simp, grind =] lemma bpr3ApproxTableau_implicit_matrix_one_one :
    bpr3ApproxTableau.implicit.matrix 1 1 = 0.435866521508 := rfl

@[simp, grind =] lemma bpr3ApproxTableau_implicit_matrix_one_two :
    bpr3ApproxTableau.implicit.matrix 1 2 = 0 := rfl

@[simp, grind =] lemma bpr3ApproxTableau_implicit_matrix_one_three :
    bpr3ApproxTableau.implicit.matrix 1 3 = 0 := rfl

@[simp, grind =] lemma bpr3ApproxTableau_implicit_matrix_two_zero :
    bpr3ApproxTableau.implicit.matrix 2 0 = 0 := rfl

@[simp, grind =] lemma bpr3ApproxTableau_implicit_matrix_two_one :
    bpr3ApproxTableau.implicit.matrix 2 1 = 0.282066739246 := rfl

@[simp, grind =] lemma bpr3ApproxTableau_implicit_matrix_two_two :
    bpr3ApproxTableau.implicit.matrix 2 2 = 0.435866521508 := rfl

@[simp, grind =] lemma bpr3ApproxTableau_implicit_matrix_two_three :
    bpr3ApproxTableau.implicit.matrix 2 3 = 0 := rfl

@[simp, grind =] lemma bpr3ApproxTableau_implicit_matrix_three_zero :
    bpr3ApproxTableau.implicit.matrix 3 0 = 0 := rfl

@[simp, grind =] lemma bpr3ApproxTableau_implicit_matrix_three_one :
    bpr3ApproxTableau.implicit.matrix 3 1 = 1.208496649176 := rfl

@[simp, grind =] lemma bpr3ApproxTableau_implicit_matrix_three_two :
    bpr3ApproxTableau.implicit.matrix 3 2 = -0.644363170684 := rfl

@[simp, grind =] lemma bpr3ApproxTableau_implicit_matrix_three_three :
    bpr3ApproxTableau.implicit.matrix 3 3 = 0.435866521508 := rfl

@[simp, grind =] lemma bpr3ApproxTableau_implicit_weights_zero :
    bpr3ApproxTableau.implicit.weights 0 = 0 := rfl

@[simp, grind =] lemma bpr3ApproxTableau_implicit_weights_one :
    bpr3ApproxTableau.implicit.weights 1 = 1.208496649176 := rfl

@[simp, grind =] lemma bpr3ApproxTableau_implicit_weights_two :
    bpr3ApproxTableau.implicit.weights 2 = -0.644363170684 := rfl

@[simp, grind =] lemma bpr3ApproxTableau_implicit_weights_three :
    bpr3ApproxTableau.implicit.weights 3 = 0.435866521508 := rfl

@[simp, grind =] lemma bpr3ApproxTableau_implicit_nodes_zero :
    bpr3ApproxTableau.implicit.nodes 0 = 0.435866521508 := rfl

@[simp, grind =] lemma bpr3ApproxTableau_implicit_nodes_one :
    bpr3ApproxTableau.implicit.nodes 1 = 0.435866521508 := rfl

@[simp, grind =] lemma bpr3ApproxTableau_implicit_nodes_two :
    bpr3ApproxTableau.implicit.nodes 2 = 0.717933260754 := rfl

@[simp, grind =] lemma bpr3ApproxTableau_implicit_nodes_three :
    bpr3ApproxTableau.implicit.nodes 3 = 1 := rfl

@[simp, grind =] lemma bpr3ApproxTableau_explicit_matrix_zero_zero :
    bpr3ApproxTableau.explicit.matrix 0 0 = 0 := rfl

@[simp, grind =] lemma bpr3ApproxTableau_explicit_matrix_zero_one :
    bpr3ApproxTableau.explicit.matrix 0 1 = 0 := rfl

@[simp, grind =] lemma bpr3ApproxTableau_explicit_matrix_zero_two :
    bpr3ApproxTableau.explicit.matrix 0 2 = 0 := rfl

@[simp, grind =] lemma bpr3ApproxTableau_explicit_matrix_zero_three :
    bpr3ApproxTableau.explicit.matrix 0 3 = 0 := rfl

@[simp, grind =] lemma bpr3ApproxTableau_explicit_matrix_one_zero :
    bpr3ApproxTableau.explicit.matrix 1 0 = 0.435866521508 := rfl

@[simp, grind =] lemma bpr3ApproxTableau_explicit_matrix_one_one :
    bpr3ApproxTableau.explicit.matrix 1 1 = 0 := rfl

@[simp, grind =] lemma bpr3ApproxTableau_explicit_matrix_one_two :
    bpr3ApproxTableau.explicit.matrix 1 2 = 0 := rfl

@[simp, grind =] lemma bpr3ApproxTableau_explicit_matrix_one_three :
    bpr3ApproxTableau.explicit.matrix 1 3 = 0 := rfl

@[simp, grind =] lemma bpr3ApproxTableau_explicit_matrix_two_zero :
    bpr3ApproxTableau.explicit.matrix 2 0 = 1.243893189483 := rfl

@[simp, grind =] lemma bpr3ApproxTableau_explicit_matrix_two_one :
    bpr3ApproxTableau.explicit.matrix 2 1 = -0.525959928729 := rfl

@[simp, grind =] lemma bpr3ApproxTableau_explicit_matrix_two_two :
    bpr3ApproxTableau.explicit.matrix 2 2 = 0 := rfl

@[simp, grind =] lemma bpr3ApproxTableau_explicit_matrix_two_three :
    bpr3ApproxTableau.explicit.matrix 2 3 = 0 := rfl

@[simp, grind =] lemma bpr3ApproxTableau_explicit_matrix_three_zero :
    bpr3ApproxTableau.explicit.matrix 3 0 = 0.630412558153 := rfl

@[simp, grind =] lemma bpr3ApproxTableau_explicit_matrix_three_one :
    bpr3ApproxTableau.explicit.matrix 3 1 = 0.786580740199 := rfl

@[simp, grind =] lemma bpr3ApproxTableau_explicit_matrix_three_two :
    bpr3ApproxTableau.explicit.matrix 3 2 = -0.416993298352 := rfl

@[simp, grind =] lemma bpr3ApproxTableau_explicit_matrix_three_three :
    bpr3ApproxTableau.explicit.matrix 3 3 = 0 := rfl

@[simp, grind =] lemma bpr3ApproxTableau_explicit_weights_zero :
    bpr3ApproxTableau.explicit.weights 0 = 0 := rfl

@[simp, grind =] lemma bpr3ApproxTableau_explicit_weights_one :
    bpr3ApproxTableau.explicit.weights 1 = 1.208496649176 := rfl

@[simp, grind =] lemma bpr3ApproxTableau_explicit_weights_two :
    bpr3ApproxTableau.explicit.weights 2 = -0.644363170684 := rfl

@[simp, grind =] lemma bpr3ApproxTableau_explicit_weights_three :
    bpr3ApproxTableau.explicit.weights 3 = 0.435866521508 := rfl

@[simp, grind =] lemma bpr3ApproxTableau_explicit_nodes_zero :
    bpr3ApproxTableau.explicit.nodes 0 = 0 := rfl

@[simp, grind =] lemma bpr3ApproxTableau_explicit_nodes_one :
    bpr3ApproxTableau.explicit.nodes 1 = 0.435866521508 := rfl

@[simp, grind =] lemma bpr3ApproxTableau_explicit_nodes_two :
    bpr3ApproxTableau.explicit.nodes 2 = 0.717933260754 := rfl

@[simp, grind =] lemma bpr3ApproxTableau_explicit_nodes_three :
    bpr3ApproxTableau.explicit.nodes 3 = 1 := rfl

private lemma abs_bpr3_entry_dist_lt (approx exact_val bound : ℝ) (approx_q p q r : ℚ)
    (happrox : approx = (approx_q : ℝ))
    (hexact : exact_val = (p : ℝ) * bpr3Gamma ^ 2 + (q : ℝ) * bpr3Gamma + (r : ℝ))
    (hbound : bound = ((1 / 10 ^ 9 : ℚ) : ℝ))
    (h : |approx_q - (p * (435866521508 / 10 ^ 12) ^ 2 +
        q * (435866521508 / 10 ^ 12) + r)| + (|p| + |q|) / 10 ^ 12 < 1 / 10 ^ 9) :
    |approx - exact_val| < bound := by
  subst happrox hexact hbound
  set g₀ : ℝ := (435866521508 : ℝ) / 10 ^ 12
  -- Step 1: Bound `|γ - g₀|` and `|γ ^ 2 - g₀ ^ 2|` by `10 ^ (-12)`.
  have hgt : g₀ < bpr3Gamma := bpr3Gamma_gt
  have hlt : bpr3Gamma < g₀ + 1 / 10 ^ 12 := by
    have h1 := bpr3Gamma_lt
    linarith [h1, show (435866521509 : ℝ) / 10 ^ 12 = g₀ + 1 / 10 ^ 12 by norm_num [g₀]]
  have hg1 : |bpr3Gamma - g₀| ≤ 1 / 10 ^ 12 := by
    rw [abs_of_pos (sub_pos.mpr hgt)]
    linarith
  have hg2 : |bpr3Gamma ^ 2 - g₀ ^ 2| ≤ 1 / 10 ^ 12 := by
    have hpos : 0 ≤ bpr3Gamma + g₀ := by positivity
    have hle : bpr3Gamma + g₀ ≤ 1 := by
      have hm := bpr3Gamma_mem_Icc.2
      linarith [hm, show g₀ ≤ 1 / 2 by norm_num [g₀]]
    have hfac : bpr3Gamma ^ 2 - g₀ ^ 2 = (bpr3Gamma - g₀) * (bpr3Gamma + g₀) := by ring
    rw [hfac, abs_mul, abs_of_nonneg hpos]
    exact (mul_le_of_le_one_right (abs_nonneg _) hle).trans hg1
  -- Step 2: Apply the triangle inequality around the quadratic expansion at `g₀`.
  have hsplit :
      (approx_q : ℝ) - ((p : ℝ) * bpr3Gamma ^ 2 + (q : ℝ) * bpr3Gamma + (r : ℝ)) =
        ((approx_q : ℝ) - ((p : ℝ) * g₀ ^ 2 + (q : ℝ) * g₀ + (r : ℝ))) -
          (p : ℝ) * (bpr3Gamma ^ 2 - g₀ ^ 2) - (q : ℝ) * (bpr3Gamma - g₀) := by ring
  have htri :
      |(approx_q : ℝ) - ((p : ℝ) * bpr3Gamma ^ 2 + (q : ℝ) * bpr3Gamma + (r : ℝ))| ≤
        |(approx_q : ℝ) - ((p : ℝ) * g₀ ^ 2 + (q : ℝ) * g₀ + (r : ℝ))| +
          |(p : ℝ)| * |bpr3Gamma ^ 2 - g₀ ^ 2| + |(q : ℝ)| * |bpr3Gamma - g₀| := by
    rw [hsplit]
    calc
      |((approx_q : ℝ) - ((p : ℝ) * g₀ ^ 2 + (q : ℝ) * g₀ + (r : ℝ))) -
          (p : ℝ) * (bpr3Gamma ^ 2 - g₀ ^ 2) - (q : ℝ) * (bpr3Gamma - g₀)|
          ≤ |((approx_q : ℝ) - ((p : ℝ) * g₀ ^ 2 + (q : ℝ) * g₀ + (r : ℝ))) -
              (p : ℝ) * (bpr3Gamma ^ 2 - g₀ ^ 2)| +
            |(q : ℝ) * (bpr3Gamma - g₀)| := abs_sub _ _
      _ ≤ |(approx_q : ℝ) - ((p : ℝ) * g₀ ^ 2 + (q : ℝ) * g₀ + (r : ℝ))| +
            |(p : ℝ) * (bpr3Gamma ^ 2 - g₀ ^ 2)| + |(q : ℝ) * (bpr3Gamma - g₀)| :=
          add_le_add (abs_sub _ _) le_rfl
      _ = |(approx_q : ℝ) - ((p : ℝ) * g₀ ^ 2 + (q : ℝ) * g₀ + (r : ℝ))| +
            |(p : ℝ)| * |bpr3Gamma ^ 2 - g₀ ^ 2| + |(q : ℝ)| * |bpr3Gamma - g₀| := by
          rw [abs_mul, abs_mul]
  -- Step 3: Combine with the rational bound `h` cast to `ℝ`.
  have hcast :
      |(approx_q : ℝ) - ((p : ℝ) * g₀ ^ 2 + (q : ℝ) * g₀ + (r : ℝ))| +
        (|(p : ℝ)| + |(q : ℝ)|) / 10 ^ 12 < ((1 / 10 ^ 9 : ℚ) : ℝ) := by
    have hhr :
        ((|approx_q - (p * (435866521508 / 10 ^ 12) ^ 2 +
            q * (435866521508 / 10 ^ 12) + r)| + (|p| + |q|) / 10 ^ 12 : ℚ) : ℝ) <
          ((1 / 10 ^ 9 : ℚ) : ℝ) := Rat.cast_lt.mpr h
    push_cast at hhr
    push_cast
    dsimp only [g₀]
    exact hhr
  calc
    |(approx_q : ℝ) - ((p : ℝ) * bpr3Gamma ^ 2 + (q : ℝ) * bpr3Gamma + (r : ℝ))|
        ≤ |(approx_q : ℝ) - ((p : ℝ) * g₀ ^ 2 + (q : ℝ) * g₀ + (r : ℝ))| +
            |(p : ℝ)| * |bpr3Gamma ^ 2 - g₀ ^ 2| + |(q : ℝ)| * |bpr3Gamma - g₀| := htri
    _ ≤ |(approx_q : ℝ) - ((p : ℝ) * g₀ ^ 2 + (q : ℝ) * g₀ + (r : ℝ))| +
          (|(p : ℝ)| + |(q : ℝ)|) / 10 ^ 12 := by
        rw [add_assoc, add_div, ← mul_one_div |(p : ℝ)|, ← mul_one_div |(q : ℝ)|]
        gcongr
    _ < ((1 / 10 ^ 9 : ℚ) : ℝ) := hcast

private lemma abs_bpr3Approx_gamma_sub :
    |(0.435866521508 : ℝ) - bpr3Gamma| < ((10 : ℝ) ^ 9)⁻¹ :=
  abs_bpr3_entry_dist_lt _ _ _ 0.435866521508 0 1 0
    rfl (by ring) (by norm_num) (by norm_num)

private lemma abs_bpr3Approx_c2_sub :
    |(0.717933260754 : ℝ) - (1 + bpr3Gamma) / 2| < ((10 : ℝ) ^ 9)⁻¹ :=
  abs_bpr3_entry_dist_lt _ _ _ 0.717933260754 0 (1 / 2) (1 / 2)
    rfl (by push_cast; ring) (by norm_num) (by norm_num)

private lemma abs_bpr3Approx_a21_sub :
    |(0.282066739246 : ℝ) - (1 - bpr3Gamma) / 2| < ((10 : ℝ) ^ 9)⁻¹ :=
  abs_bpr3_entry_dist_lt _ _ _ 0.282066739246 0 (-1 / 2) (1 / 2)
    rfl (by push_cast; ring) (by norm_num) (by norm_num)

private lemma abs_bpr3Approx_b1_sub :
    |(1.208496649176 : ℝ) - (-(6 * bpr3Gamma ^ 2) + 16 * bpr3Gamma - 1) / 4| <
      ((10 : ℝ) ^ 9)⁻¹ :=
  abs_bpr3_entry_dist_lt _ _ _ 1.208496649176 (-3 / 2) 4 (-1 / 4)
    rfl (by push_cast; ring) (by norm_num) (by norm_num)

private lemma abs_bpr3Approx_b2_sub :
    |(-0.644363170684 : ℝ) - (6 * bpr3Gamma ^ 2 - 20 * bpr3Gamma + 5) / 4| <
      ((10 : ℝ) ^ 9)⁻¹ :=
  abs_bpr3_entry_dist_lt _ _ _ (-0.644363170684) (3 / 2) (-5) (5 / 4)
    (by norm_num) (by push_cast; ring) (by norm_num) (by norm_num)

private lemma abs_bpr3Approx_ahat20_sub :
    |(1.243893189483 : ℝ) - (-8 + 35 * bpr3Gamma - 12 * bpr3Gamma ^ 2) / 4| <
      ((10 : ℝ) ^ 9)⁻¹ :=
  abs_bpr3_entry_dist_lt _ _ _ 1.243893189483 (-3) (35 / 4) (-2)
    rfl (by push_cast; ring) (by norm_num) (by norm_num)

private lemma abs_bpr3Approx_ahat21_sub :
    |(-0.525959928729 : ℝ) - (10 - 33 * bpr3Gamma + 12 * bpr3Gamma ^ 2) / 4| <
      ((10 : ℝ) ^ 9)⁻¹ :=
  abs_bpr3_entry_dist_lt _ _ _ (-0.525959928729) 3 (-33 / 4) (5 / 2)
    (by norm_num) (by push_cast; ring) (by norm_num) (by norm_num)

private lemma abs_bpr3Approx_ahat30_sub :
    |(0.630412558153 : ℝ) - (41 - 84 * bpr3Gamma + 30 * bpr3Gamma ^ 2) / 16| <
      ((10 : ℝ) ^ 9)⁻¹ :=
  abs_bpr3_entry_dist_lt _ _ _ 0.630412558153 (15 / 8) (-21 / 4) (41 / 16)
    rfl (by push_cast; ring) (by norm_num) (by norm_num)

private lemma abs_bpr3Approx_ahat31_sub :
    |(0.786580740199 : ℝ) - (-65 + 212 * bpr3Gamma - 78 * bpr3Gamma ^ 2) / 16| <
      ((10 : ℝ) ^ 9)⁻¹ :=
  abs_bpr3_entry_dist_lt _ _ _ 0.786580740199 (-39 / 8) (53 / 4) (-65 / 16)
    rfl (by push_cast; ring) (by norm_num) (by norm_num)

private lemma abs_bpr3Approx_ahat32_sub :
    |(-0.416993298352 : ℝ) - (5 - 16 * bpr3Gamma + 6 * bpr3Gamma ^ 2) / 2| <
      ((10 : ℝ) ^ 9)⁻¹ :=
  abs_bpr3_entry_dist_lt _ _ _ (-0.416993298352) 3 (-8) (5 / 2)
    (by norm_num) (by push_cast; ring) (by norm_num) (by norm_num)

/-- Entrywise distance `< 10 ^ (-9 : ℤ)` between the implicit matrices of `bpr3ApproxTableau`
and `bpr3Tableau`. -/
theorem bpr3ApproxTableau_implicit_matrix_dist_lt (i j : Fin 4) :
    |bpr3ApproxTableau.implicit.matrix i j - bpr3Tableau.implicit.matrix i j| <
      (10 : ℝ) ^ (-9 : ℤ) := by
  fin_cases i <;> fin_cases j <;>
    simp [abs_bpr3Approx_gamma_sub, abs_bpr3Approx_a21_sub, abs_bpr3Approx_b1_sub,
      abs_bpr3Approx_b2_sub]

/-- Entrywise distance `< 10 ^ (-9 : ℤ)` between the implicit weights of `bpr3ApproxTableau`
and `bpr3Tableau`. -/
theorem bpr3ApproxTableau_implicit_weights_dist_lt (i : Fin 4) :
    |bpr3ApproxTableau.implicit.weights i - bpr3Tableau.implicit.weights i| <
      (10 : ℝ) ^ (-9 : ℤ) := by
  fin_cases i <;>
    simp [abs_bpr3Approx_b1_sub, abs_bpr3Approx_b2_sub, abs_bpr3Approx_gamma_sub]

/-- Entrywise distance `< 10 ^ (-9 : ℤ)` between the implicit nodes of `bpr3ApproxTableau`
and `bpr3Tableau`. -/
theorem bpr3ApproxTableau_implicit_nodes_dist_lt (i : Fin 4) :
    |bpr3ApproxTableau.implicit.nodes i - bpr3Tableau.implicit.nodes i| <
      (10 : ℝ) ^ (-9 : ℤ) := by
  fin_cases i <;>
    simp [abs_bpr3Approx_gamma_sub, abs_bpr3Approx_c2_sub]

/-- Entrywise distance `< 10 ^ (-9 : ℤ)` between the explicit matrices of `bpr3ApproxTableau`
and `bpr3Tableau`. -/
theorem bpr3ApproxTableau_explicit_matrix_dist_lt (i j : Fin 4) :
    |bpr3ApproxTableau.explicit.matrix i j - bpr3Tableau.explicit.matrix i j| <
      (10 : ℝ) ^ (-9 : ℤ) := by
  fin_cases i <;> fin_cases j <;>
    simp [abs_bpr3Approx_gamma_sub, abs_bpr3Approx_ahat20_sub, abs_bpr3Approx_ahat21_sub,
      abs_bpr3Approx_ahat30_sub, abs_bpr3Approx_ahat31_sub, abs_bpr3Approx_ahat32_sub]

/-- Entrywise distance `< 10 ^ (-9 : ℤ)` between the explicit weights of `bpr3ApproxTableau`
and `bpr3Tableau`. -/
theorem bpr3ApproxTableau_explicit_weights_dist_lt (i : Fin 4) :
    |bpr3ApproxTableau.explicit.weights i - bpr3Tableau.explicit.weights i| <
      (10 : ℝ) ^ (-9 : ℤ) := by
  fin_cases i <;>
    simp [abs_bpr3Approx_b1_sub, abs_bpr3Approx_b2_sub, abs_bpr3Approx_gamma_sub]

/-- Entrywise distance `< 10 ^ (-9 : ℤ)` between the explicit nodes of `bpr3ApproxTableau`
and `bpr3Tableau`. -/
theorem bpr3ApproxTableau_explicit_nodes_dist_lt (i : Fin 4) :
    |bpr3ApproxTableau.explicit.nodes i - bpr3Tableau.explicit.nodes i| <
      (10 : ℝ) ^ (-9 : ℤ) := by
  fin_cases i <;>
    simp [abs_bpr3Approx_gamma_sub, abs_bpr3Approx_c2_sub]

/-- The implicit Butcher tableau of `bpr3ApproxTableau` is node-consistent. -/
theorem bpr3ApproxTableau_implicit_isNodeConsistent :
    bpr3ApproxTableau.implicit.IsNodeConsistent := by
  rw [ButcherTableau.isNodeConsistent_iff]
  intro i
  fin_cases i <;> simp [Fin.sum_univ_four] <;> norm_num

/-- The explicit Butcher tableau of `bpr3ApproxTableau` is node-consistent. -/
theorem bpr3ApproxTableau_explicit_isNodeConsistent :
    bpr3ApproxTableau.explicit.IsNodeConsistent := by
  rw [ButcherTableau.isNodeConsistent_iff]
  intro i
  fin_cases i <;> simp [Fin.sum_univ_four] <;> norm_num

/-- `bpr3ApproxTableau` is DIRK–explicit. -/
theorem bpr3ApproxTableau_isDIRKExplicit : bpr3ApproxTableau.IsDIRKExplicit := by
  rw [IMEXButcherTableau.isDIRKExplicit_iff, ButcherTableau.isDiagonallyImplicit_iff,
    ButcherTableau.isExplicit_iff]
  refine ⟨fun i j hij ↦ ?_, fun i j hij ↦ ?_⟩ <;>
    fin_cases i <;> fin_cases j <;> simp_all

/-- The implicit Butcher tableau of `bpr3ApproxTableau` is stiffly accurate. -/
theorem bpr3ApproxTableau_isStifflyAccurate : bpr3ApproxTableau.implicit.IsStifflyAccurate := by
  rw [ButcherTableau.isStifflyAccurate_iff]
  intro j
  fin_cases j <;> simp

/-- `bpr3ApproxTableau` does not have shared stage nodes. -/
theorem not_bpr3ApproxTableau_hasSharedNodes : ¬ bpr3ApproxTableau.HasSharedNodes := by
  rw [IMEXButcherTableau.hasSharedNodes_iff]
  intro h
  have h0 := congrFun h 0
  simp only [bpr3ApproxTableau_implicit_nodes_zero, bpr3ApproxTableau_explicit_nodes_zero] at h0
  norm_num at h0

end BPR3Approx
