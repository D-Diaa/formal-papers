module

public import PaperLib.NumericalAnalysis.FiniteElement.LumpedMassGershgorin.Basic
public import PaperLib.NumericalAnalysis.FiniteElement.StiffnessMatrix.Poisson

/-!
# Concrete Finite Element Stencil CFL Bounds (`P_1` 1D and Anisotropic `Q_1` 2D)

Concrete Myers–Gershgorin safe time-step formulas, explicit forward-Euler CFL contractivity
corollaries, and exact `O(h²)` mesh-spacing scaling laws for standard Lagrange finite element
diffusion discretizations:

1. **1D `P_1` Dirichlet Poisson stencil**: exact interior and endpoint off-diagonal row sums for
   `Matrix.poissonP1Stiffness`, the uniform lumped mass `h = 1 / (m + 1)`, the exact safe step
   `c / (4 (m + 1)²)` for `m ≥ 3` (with sharp small-grid formulas `c / 8` and `c / 27` at `m = 1`
   and `m = 2`), and explicit forward-Euler contractivity for `0 ≤ τ ≤ 1 / (2 (m + 1)²)`.
2. **2D bilinear `Q_1` rectangular element matrices**: consistent element mass `q1ElemMass2D`,
   row-sum lumped mass `q1ElemLumpedMass2D`, and anisotropic stiffness `q1ElemStiffness2D` on
   `Fin 2 × Fin 2`, with symmetry, row-sum conservation, explicit sum-of-squares positive
   semidefiniteness, exact quadratic mesh-scaling (`h ↦ α h` scales safe steps by `α²`), and closed
   Myers–Gershgorin safe steps and CFL contractivity in both the strongly anisotropic square regime
   (`2 d_y ≤ d_x`, safe step `c h² / (4 d_x)`) and the isotropic square regime (`d_x = d_y = d`,
   safe step `3 c h² / (16 d)`).
3. **Assembled 9-point interior `Q_1` patch stencil**: the 4-element assembled interior nodal row
   `q1InteriorRow2D` on `Fin 3 × Fin 3` and its `ℓ₁` norm `q1InteriorRowL1Sum2D`, proving zero row
   sum, exact `ℓ₁` norms `4 d_x` (for `2 d_y ≤ d_x`) and `16 d / 3` (isotropic), and exact equality
   with the element-level Myers–Gershgorin safe steps.

## Main declarations

* `Matrix.poissonP1LumpedMass`, `Matrix.offDiagRowSum_poissonTridiag`,
  `Matrix.offDiagRowSum_poissonP1Stiffness`, `Matrix.offDiagRowSum_poissonP1Stiffness_le`,
  `Matrix.gershgorinSafeStep_poissonP1Stiffness`,
  `Matrix.isLumpedEulerContractive_poissonP1Stiffness`.
* `Matrix.q1ElemMass2D`, `Matrix.q1ElemLumpedMass2D`, `Matrix.q1ElemStiffness2D`,
  `Matrix.sum_q1ElemMass2D_eq_lumpedMass`, `Matrix.isSymm_q1ElemMass2D`,
  `Matrix.isSymm_q1ElemStiffness2D`, `Matrix.sum_q1ElemStiffness2D_eq_zero`,
  `Matrix.dotProduct_mulVec_q1ElemStiffness2D`, `Matrix.posSemidef_q1ElemStiffness2D`,
  `Matrix.gershgorinSafeStep_q1Elem_quadratic_scaling`.
* `Matrix.diag_add_offDiagRowSum_q1ElemStiffness2D_of_two_mul_le`,
  `Matrix.gershgorinSafeStep_q1ElemStiffness2D_of_two_mul_le`,
  `Matrix.isLumpedEulerContractive_q1ElemStiffness2D_of_two_mul_le`,
  `Matrix.gershgorinSafeStep_q1ElemStiffness2D_iso`,
  `Matrix.isLumpedEulerContractive_q1ElemStiffness2D_iso`.
* `Matrix.q1InteriorRow2D`, `Matrix.q1InteriorRowL1Sum2D`, `Matrix.sum_q1InteriorRow2D_eq_zero`,
  `Matrix.q1InteriorRowL1Sum2D_of_two_mul_le`, `Matrix.q1InteriorGershgorinStep_of_two_mul_le`,
  `Matrix.q1InteriorRowL1Sum2D_iso`, `Matrix.q1InteriorGershgorinStep_iso`.
-/

@[expose] public section

namespace Matrix

/-! ### 1D `P_1` Dirichlet Lumped-Mass CFL Bounds -/

section PoissonP1CFL

/-- Uniform 1D `P_1` interior lumped mass `m_i = h = 1 / (m + 1)` on `[0, 1]` with `m` interior
nodes (each interior node receives half-interval mass `h / 2` from both adjacent elements). -/
noncomputable def poissonP1LumpedMass (m : ℕ) : Fin m → ℝ :=
  fun _ ↦ 1 / ((m : ℝ) + 1)

/-- Definitional unfolding of `Matrix.poissonP1LumpedMass`. -/
theorem poissonP1LumpedMass_def (m : ℕ) :
    poissonP1LumpedMass m = fun _ ↦ 1 / ((m : ℝ) + 1) := rfl

@[simp, grind =] theorem poissonP1LumpedMass_apply (m : ℕ) (i : Fin m) :
    poissonP1LumpedMass m i = 1 / ((m : ℝ) + 1) := rfl

/-- Strict positivity of every 1D `P_1` lumped mass entry `1 / (m + 1)`. -/
theorem poissonP1LumpedMass_pos (m : ℕ) (i : Fin m) : 0 < poissonP1LumpedMass m i := by
  rw [poissonP1LumpedMass_apply]; positivity

/-- Exact off-diagonal row `ℓ₁` sum of `Matrix.poissonTridiag m`: it equals `2` at interior nodes,
`1` at endpoints when `m ≥ 2`, and `0` when `m = 1`. -/
theorem offDiagRowSum_poissonTridiag (m : ℕ) (i : Fin m) :
    (poissonTridiag m).offDiagRowSum i =
      (if 0 < i.1 then (1 : ℝ) else 0) + (if i.1 + 1 < m then 1 else 0) := by
  have hsplit := Finset.add_sum_erase Finset.univ
    (fun j : Fin m ↦ ‖poissonTridiag m i j‖) (Finset.mem_univ i)
  rw [← (poissonTridiag m).offDiagRowSum_def] at hsplit
  have hdiag : ‖poissonTridiag m i i‖ = 2 := by simp
  have hpt : ∀ j : Fin m, ‖poissonTridiag m i j‖ =
      (if i.1 = j.1 then (2 : ℝ) else 0) +
        (if i.1 + 1 = j.1 then 1 else 0) +
        (if j.1 + 1 = i.1 then 1 else 0) := fun j ↦ by
    rw [poissonTridiag_apply]
    by_cases h1 : i.1 = j.1
    · simp [h1]
    · by_cases h2 : i.1 + 1 = j.1
      · have h3 : j.1 + 1 ≠ i.1 := by omega
        simp [h1, h2, h3]
      · by_cases h3 : j.1 + 1 = i.1
        · simp [h1, h2, h3]
        · simp [h1, h2, h3]
  have hsum0 : (∑ j : Fin m, if i.1 = j.1 then (2 : ℝ) else 0) = 2 := by
    have hEq : ∀ j : Fin m, (if i.1 = j.1 then (2 : ℝ) else 0) = if j = i then 2 else 0 :=
      fun j ↦ by
        by_cases h : j = i
        · subst h; simp
        · have hne : i.1 ≠ j.1 := fun heq ↦ h (Fin.ext heq.symm)
          simp [h, hne]
    simp_rw [hEq]; simp
  have hsum1 : (∑ j : Fin m, if i.1 + 1 = j.1 then (1 : ℝ) else 0) =
      if i.1 + 1 < m then 1 else 0 := by
    by_cases hi : i.1 + 1 < m
    · let j1 : Fin m := ⟨i.1 + 1, hi⟩
      have hEq : ∀ j : Fin m, (if i.1 + 1 = j.1 then (1 : ℝ) else 0) =
          if j = j1 then 1 else 0 := fun j ↦ by
        by_cases h : j = j1
        · subst h; simp [j1]
        · have hne : i.1 + 1 ≠ j.1 := fun heq ↦ h (Fin.ext heq.symm)
          simp [h, hne]
      simp_rw [hEq]; simp [hi]
    · have h0 : ∀ j : Fin m, (if i.1 + 1 = j.1 then (1 : ℝ) else 0) = 0 := fun j ↦ by
        simp [show i.1 + 1 ≠ j.1 by omega]
      simp_rw [h0]; simp [hi]
  have hsum2 : (∑ j : Fin m, if j.1 + 1 = i.1 then (1 : ℝ) else 0) =
      if 0 < i.1 then 1 else 0 := by
    by_cases hi : 0 < i.1
    · let j0 : Fin m := ⟨i.1 - 1, by omega⟩
      have hEq : ∀ j : Fin m, (if j.1 + 1 = i.1 then (1 : ℝ) else 0) =
          if j = j0 then 1 else 0 := fun j ↦ by
        by_cases h : j = j0
        · subst h; simp [show j0.1 + 1 = i.1 by dsimp [j0]; omega]
        · simp [h, show j.1 + 1 ≠ i.1 by intro heq; apply h; ext; dsimp [j0]; omega]
      simp_rw [hEq]; simp [hi]
    · have h0 : ∀ j : Fin m, (if j.1 + 1 = i.1 then (1 : ℝ) else 0) = 0 := fun j ↦ by
        have hne : j.1 + 1 ≠ i.1 := by omega
        simp [hne]
      simp_rw [h0]; simp [hi]
  rw [hdiag] at hsplit
  simp_rw [hpt, Finset.sum_add_distrib, hsum0, hsum1, hsum2] at hsplit
  linarith

/-- Exact off-diagonal row `ℓ₁` sum of `Matrix.poissonP1Stiffness m`. -/
theorem offDiagRowSum_poissonP1Stiffness (m : ℕ) (i : Fin m) :
    (poissonP1Stiffness m).offDiagRowSum i =
      ((m : ℝ) + 1) * ((if 0 < i.1 then (1 : ℝ) else 0) + (if i.1 + 1 < m then 1 else 0)) := by
  rw [(poissonP1Stiffness m).offDiagRowSum_def, ← offDiagRowSum_poissonTridiag m i,
    (poissonTridiag m).offDiagRowSum_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [poissonP1Stiffness_apply, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul,
    abs_of_pos (by positivity : (0 : ℝ) < (m : ℝ) + 1)]

/-- At any interior node (`0 < i.1` and `i.1 + 1 < m`), the off-diagonal row sum of
`Matrix.poissonP1Stiffness m` equals `2 * (m + 1)`. -/
theorem offDiagRowSum_poissonP1Stiffness_interior {m : ℕ} {i : Fin m}
    (h0 : 0 < i.1) (hm : i.1 + 1 < m) :
    (poissonP1Stiffness m).offDiagRowSum i = 2 * ((m : ℝ) + 1) := by
  rw [offDiagRowSum_poissonP1Stiffness]
  simp only [h0, hm, ↓reduceIte]; ring

/-- At the left endpoint (`i.1 = 0`) for `m ≥ 2`, the off-diagonal row sum of
`Matrix.poissonP1Stiffness m` equals `m + 1`. -/
theorem offDiagRowSum_poissonP1Stiffness_zero {m : ℕ} (hm : 2 ≤ m) {i : Fin m} (hi : i.1 = 0) :
    (poissonP1Stiffness m).offDiagRowSum i = (m : ℝ) + 1 := by
  rw [offDiagRowSum_poissonP1Stiffness, hi]
  have hlt : 0 + 1 < m := by omega
  simp only [lt_irrefl, hlt, ↓reduceIte]; ring

/-- At the right endpoint (`i.1 + 1 = m`) for `m ≥ 2`, the off-diagonal row sum of
`Matrix.poissonP1Stiffness m` equals `m + 1`. -/
theorem offDiagRowSum_poissonP1Stiffness_last {m : ℕ} (hm : 2 ≤ m) {i : Fin m}
    (hi : i.1 + 1 = m) :
    (poissonP1Stiffness m).offDiagRowSum i = (m : ℝ) + 1 := by
  rw [offDiagRowSum_poissonP1Stiffness]
  have h0 : 0 < i.1 := by omega
  have hnot : ¬ (i.1 + 1 < m) := by omega
  simp only [h0, hnot, ↓reduceIte]; ring

/-- Uniform upper bound `(poissonP1Stiffness m).offDiagRowSum i ≤ 2 * (m + 1)` for every `m`
and every node `i : Fin m`. -/
theorem offDiagRowSum_poissonP1Stiffness_le (m : ℕ) (i : Fin m) :
    (poissonP1Stiffness m).offDiagRowSum i ≤ 2 * ((m : ℝ) + 1) := by
  rw [offDiagRowSum_poissonP1Stiffness]
  have h1 : (if 0 < i.1 then (1 : ℝ) else 0) ≤ 1 := by split_ifs <;> norm_num
  have h2 : (if i.1 + 1 < m then (1 : ℝ) else 0) ≤ 1 := by split_ifs <;> norm_num
  nlinarith [show (0 : ℝ) < (m : ℝ) + 1 by positivity]

private lemma abs_diag_poissonP1Stiffness (m : ℕ) (i : Fin m) :
    |poissonP1Stiffness m i i| = 2 * ((m : ℝ) + 1) := by
  rw [poissonP1Stiffness_apply, poissonTridiag_apply]
  simp only [↓reduceIte, abs_of_pos (by positivity : (0 : ℝ) < ((m : ℝ) + 1) * 2)]
  ring

/-- Uniform row `ℓ₁` upper bound `|K_{ii}| + ∑_{j ≠ i} |K_{ij}| ≤ 4 * (m + 1)` for
`Matrix.poissonP1Stiffness m`. -/
theorem diag_add_offDiagRowSum_poissonP1Stiffness_le (m : ℕ) (i : Fin m) :
    |poissonP1Stiffness m i i| + (poissonP1Stiffness m).offDiagRowSum i ≤ 4 * ((m : ℝ) + 1) := by
  linarith [abs_diag_poissonP1Stiffness m i, offDiagRowSum_poissonP1Stiffness_le m i]

private lemma inv_four_mul_sq_le_rowRatio_poissonP1 (m : ℕ) (i : Fin m) :
    1 / (4 * ((m : ℝ) + 1) ^ 2) ≤
      poissonP1LumpedMass m i /
        (|poissonP1Stiffness m i i| + (poissonP1Stiffness m).offDiagRowSum i) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hdiag_pos : 0 < |poissonP1Stiffness m i i| + (poissonP1Stiffness m).offDiagRowSum i := by
    linarith [abs_diag_poissonP1Stiffness m i, (poissonP1Stiffness m).offDiagRowSum_nonneg i]
  rw [poissonP1LumpedMass_apply]
  calc 1 / (4 * ((m : ℝ) + 1) ^ 2)
      = (1 / ((m : ℝ) + 1)) / (4 * ((m : ℝ) + 1)) := by field_simp
    _ ≤ (1 / ((m : ℝ) + 1)) /
          (|poissonP1Stiffness m i i| + (poissonP1Stiffness m).offDiagRowSum i) :=
        div_le_div_of_nonneg_left (by positivity) hdiag_pos
          (diag_add_offDiagRowSum_poissonP1Stiffness_le m i)

/-- Universal Myers–Gershgorin lower bound `c / (4 * (m + 1)²) ≤ gershgorinSafeStep` for every
`m ≥ 1` (`[NeZero m]`) and `0 ≤ c`. -/
theorem div_four_mul_sq_le_gershgorinSafeStep_poissonP1Stiffness {c : ℝ} (hc : 0 ≤ c)
    (m : ℕ) [NeZero m] :
    c / (4 * ((m : ℝ) + 1) ^ 2) ≤
      gershgorinSafeStep c (poissonP1LumpedMass m) (poissonP1Stiffness m) := by
  rw [gershgorinSafeStep_def]
  have hinf : 1 / (4 * ((m : ℝ) + 1) ^ 2) ≤
      Finset.univ.inf' Finset.univ_nonempty (fun i : Fin m ↦
        poissonP1LumpedMass m i /
          (|poissonP1Stiffness m i i| + (poissonP1Stiffness m).offDiagRowSum i)) :=
    (Finset.le_inf'_iff _ _).mpr fun i _ ↦ inv_four_mul_sq_le_rowRatio_poissonP1 m i
  calc c / (4 * ((m : ℝ) + 1) ^ 2)
      = c * (1 / (4 * ((m : ℝ) + 1) ^ 2)) := by ring
    _ ≤ c * Finset.univ.inf' Finset.univ_nonempty (fun i : Fin m ↦
          poissonP1LumpedMass m i /
            (|poissonP1Stiffness m i i| + (poissonP1Stiffness m).offDiagRowSum i)) :=
        mul_le_mul_of_nonneg_left hinf hc

/-- **Exact 1D `P_1` Dirichlet Myers–Gershgorin safe step**: for every `m ≥ 3` (`[NeZero m]`, so
at least one interior node has two interior neighbors), the safe time step with mesh spacing
`h = 1 / (m + 1)` equals `c / (4 * (m + 1)²) = c h² / 4`. -/
theorem gershgorinSafeStep_poissonP1Stiffness (c : ℝ) {m : ℕ} (hm : 3 ≤ m) [NeZero m] :
    gershgorinSafeStep c (poissonP1LumpedMass m) (poissonP1Stiffness m) =
      c / (4 * ((m : ℝ) + 1) ^ 2) := by
  rw [gershgorinSafeStep_def]
  have hinf : Finset.univ.inf' Finset.univ_nonempty (fun i : Fin m ↦
        poissonP1LumpedMass m i /
          (|poissonP1Stiffness m i i| + (poissonP1Stiffness m).offDiagRowSum i)) =
      1 / (4 * ((m : ℝ) + 1) ^ 2) := by
    refine le_antisymm ?_
      ((Finset.le_inf'_iff _ _).mpr fun i _ ↦ inv_four_mul_sq_le_rowRatio_poissonP1 m i)
    let i1 : Fin m := ⟨1, by omega⟩
    have hoff : (poissonP1Stiffness m).offDiagRowSum i1 = 2 * ((m : ℝ) + 1) :=
      offDiagRowSum_poissonP1Stiffness_interior (by dsimp [i1]; omega) (by dsimp [i1]; omega)
    have hle := Finset.inf'_le (f := fun i : Fin m ↦
        poissonP1LumpedMass m i /
          (|poissonP1Stiffness m i i| + (poissonP1Stiffness m).offDiagRowSum i))
      (Finset.mem_univ i1)
    rw [poissonP1LumpedMass_apply, abs_diag_poissonP1Stiffness, hoff] at hle
    have hm_ne : (m : ℝ) + 1 ≠ 0 := by positivity
    exact hle.trans_eq (by field_simp; ring)
  rw [hinf]; ring

/-- Small-grid exact safe step at `m = 1`: the single interior node has zero off-diagonal entries,
yielding `gershgorinSafeStep c = c / 8 = c / (2 * (1 + 1)²)`. -/
theorem gershgorinSafeStep_poissonP1Stiffness_one (c : ℝ) :
    gershgorinSafeStep c (poissonP1LumpedMass 1) (poissonP1Stiffness 1) = c / 8 := by
  rw [gershgorinSafeStep_def]
  have hval : ∀ i : Fin 1, poissonP1LumpedMass 1 i /
      (|poissonP1Stiffness 1 i i| + (poissonP1Stiffness 1).offDiagRowSum i) = 1 / 8 := fun i ↦ by
    fin_cases i
    rw [poissonP1LumpedMass_apply, abs_diag_poissonP1Stiffness, offDiagRowSum_poissonP1Stiffness]
    norm_num
  rw [Finset.inf'_congr Finset.univ_nonempty rfl fun i _ ↦ hval i, Finset.inf'_const]; ring

/-- Small-grid exact safe step at `m = 2`: both interior nodes are boundary-adjacent with a single
off-diagonal neighbor, yielding `gershgorinSafeStep c = c / 27 = c / (3 * (2 + 1)²)`. -/
theorem gershgorinSafeStep_poissonP1Stiffness_two (c : ℝ) :
    gershgorinSafeStep c (poissonP1LumpedMass 2) (poissonP1Stiffness 2) = c / 27 := by
  rw [gershgorinSafeStep_def]
  have hval : ∀ i : Fin 2, poissonP1LumpedMass 2 i /
      (|poissonP1Stiffness 2 i i| + (poissonP1Stiffness 2).offDiagRowSum i) = 1 / 27 := fun i ↦ by
    fin_cases i <;>
      rw [poissonP1LumpedMass_apply, abs_diag_poissonP1Stiffness,
        offDiagRowSum_poissonP1Stiffness] <;> norm_num
  rw [Finset.inf'_congr Finset.univ_nonempty rfl fun i _ ↦ hval i, Finset.inf'_const]; ring

/-- **Explicit forward-Euler CFL contractivity for 1D `P_1` Dirichlet diffusion**: for every
`m : ℕ` and every time step `0 ≤ τ ≤ 1 / (2 * (m + 1)²) = h² / 2`, the lumped-mass explicit Euler
step is contractive in the lumped-mass norm `‖·‖_m`. -/
theorem isLumpedEulerContractive_poissonP1Stiffness (m : ℕ) {τ : ℝ} (hτ : 0 ≤ τ)
    (hCFL : τ ≤ 1 / (2 * ((m : ℝ) + 1) ^ 2)) :
    IsLumpedEulerContractive (poissonP1LumpedMass m) (poissonP1Stiffness m) τ := by
  cases m with
  | zero =>
    intro u
    rw [Subsingleton.elim (lumpedDiffusionEulerStep (poissonP1LumpedMass 0)
      (poissonP1Stiffness 0) τ u) u]
  | succ k =>
    refine isLumpedEulerContractive_of_le_two_mul_gershgorinSafeStep
      (poissonP1LumpedMass_pos (k + 1)) (posDef_poissonP1Stiffness (k + 1)).posSemidef hτ ?_
    have hstep := div_four_mul_sq_le_gershgorinSafeStep_poissonP1Stiffness zero_le_one (k + 1)
    have hne : ((k + 1 : ℕ) : ℝ) + 1 ≠ 0 := by positivity
    have htwo : 1 / (2 * (((k + 1 : ℕ) : ℝ) + 1) ^ 2) =
        2 * (1 / (4 * (((k + 1 : ℕ) : ℝ) + 1) ^ 2)) := by
      field_simp; ring
    linarith

end PoissonP1CFL

/-! ### 2D Bilinear `Q_1` Rectangular Element Mass and Anisotropic Stiffness Matrices -/

section Q1Element2D

/-- Consistent `4 × 4` element mass matrix for bilinear `Q_1` finite elements on a rectangle of
side lengths `hx` and `hy`, indexed by local vertices `Fin 2 × Fin 2`. -/
noncomputable def q1ElemMass2D (hx hy : ℝ) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ :=
  Matrix.of fun i j ↦
    (hx * hy / 36) * (if i.1 = j.1 then 2 else 1) * (if i.2 = j.2 then 2 else 1)

/-- Definitional unfolding of `Matrix.q1ElemMass2D`. -/
theorem q1ElemMass2D_def (hx hy : ℝ) :
    q1ElemMass2D hx hy = Matrix.of fun i j ↦
      (hx * hy / 36) * (if i.1 = j.1 then 2 else 1) * (if i.2 = j.2 then 2 else 1) := rfl

@[simp, grind =] theorem q1ElemMass2D_apply (hx hy : ℝ) (i j : Fin 2 × Fin 2) :
    q1ElemMass2D hx hy i j =
      (hx * hy / 36) * (if i.1 = j.1 then 2 else 1) * (if i.2 = j.2 then 2 else 1) := rfl

/-- Row-sum lumped mass vector `(hx * hy / 4)` for a 2D bilinear `Q_1` rectangular element on
`Fin 2 × Fin 2`. -/
noncomputable def q1ElemLumpedMass2D (hx hy : ℝ) : (Fin 2 × Fin 2) → ℝ :=
  fun _ ↦ hx * hy / 4

/-- Definitional unfolding of `Matrix.q1ElemLumpedMass2D`. -/
theorem q1ElemLumpedMass2D_def (hx hy : ℝ) :
    q1ElemLumpedMass2D hx hy = fun _ ↦ hx * hy / 4 := rfl

@[simp, grind =] theorem q1ElemLumpedMass2D_apply (hx hy : ℝ) (i : Fin 2 × Fin 2) :
    q1ElemLumpedMass2D hx hy i = hx * hy / 4 := rfl

/-- Strict positivity of every `Q_1` element lumped mass when `0 < hx` and `0 < hy`. -/
theorem q1ElemLumpedMass2D_pos {hx hy : ℝ} (hhx : 0 < hx) (hhy : 0 < hy) (i : Fin 2 × Fin 2) :
    0 < q1ElemLumpedMass2D hx hy i := by
  rw [q1ElemLumpedMass2D_apply]; positivity

/-- Anisotropic `4 × 4` element stiffness matrix for bilinear `Q_1` finite elements on a rectangle
of side lengths `hx, hy` with principal diffusivities `dx, dy`. -/
noncomputable def q1ElemStiffness2D (dx dy hx hy : ℝ) :
    Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ :=
  Matrix.of fun i j ↦
    dx * ((if i.1 = j.1 then 1 else -1) / hx) * ((if i.2 = j.2 then 2 else 1) * hy / 6) +
    dy * ((if i.1 = j.1 then 2 else 1) * hx / 6) * ((if i.2 = j.2 then 1 else -1) / hy)

/-- Definitional unfolding of `Matrix.q1ElemStiffness2D`. -/
theorem q1ElemStiffness2D_def (dx dy hx hy : ℝ) :
    q1ElemStiffness2D dx dy hx hy = Matrix.of fun i j ↦
      dx * ((if i.1 = j.1 then 1 else -1) / hx) * ((if i.2 = j.2 then 2 else 1) * hy / 6) +
      dy * ((if i.1 = j.1 then 2 else 1) * hx / 6) * ((if i.2 = j.2 then 1 else -1) / hy) := rfl

@[simp, grind =] theorem q1ElemStiffness2D_apply (dx dy hx hy : ℝ) (i j : Fin 2 × Fin 2) :
    q1ElemStiffness2D dx dy hx hy i j =
      dx * ((if i.1 = j.1 then 1 else -1) / hx) * ((if i.2 = j.2 then 2 else 1) * hy / 6) +
      dy * ((if i.1 = j.1 then 2 else 1) * hx / 6) * ((if i.2 = j.2 then 1 else -1) / hy) := rfl

/-- Exact row-sum lumping identity: each row of `Matrix.q1ElemMass2D hx hy` sums to
`hx * hy / 4`. -/
theorem sum_q1ElemMass2D_eq_lumpedMass (hx hy : ℝ) (i : Fin 2 × Fin 2) :
    ∑ j : Fin 2 × Fin 2, q1ElemMass2D hx hy i j = q1ElemLumpedMass2D hx hy i := by
  rcases i with ⟨i1, i2⟩
  fin_cases i1 <;> fin_cases i2 <;>
    simp only [Fintype.sum_prod_type, Fin.sum_univ_two, q1ElemMass2D_apply,
      q1ElemLumpedMass2D_apply] <;> norm_num <;> ring

/-- Symmetry of `Matrix.q1ElemMass2D hx hy`. -/
theorem isSymm_q1ElemMass2D (hx hy : ℝ) : (q1ElemMass2D hx hy).IsSymm :=
  IsSymm.ext fun _ _ ↦ by simp only [q1ElemMass2D_apply, eq_comm]

/-- Symmetry of `Matrix.q1ElemStiffness2D dx dy hx hy`. -/
theorem isSymm_q1ElemStiffness2D (dx dy hx hy : ℝ) : (q1ElemStiffness2D dx dy hx hy).IsSymm :=
  IsSymm.ext fun _ _ ↦ by simp only [q1ElemStiffness2D_apply, eq_comm]

/-- Zero row-sum (constant-mode kernel) property of `Matrix.q1ElemStiffness2D`. -/
theorem sum_q1ElemStiffness2D_eq_zero (dx dy hx hy : ℝ) (i : Fin 2 × Fin 2) :
    ∑ j : Fin 2 × Fin 2, q1ElemStiffness2D dx dy hx hy i j = 0 := by
  rcases i with ⟨i1, i2⟩
  fin_cases i1 <;> fin_cases i2 <;>
    simp only [Fintype.sum_prod_type, Fin.sum_univ_two, q1ElemStiffness2D_apply] <;>
    norm_num <;> ring

/-- **Explicit sum-of-squares energy identity for `Matrix.q1ElemStiffness2D`**:
`u ⬝ᵥ K u = (dx hy / (6 hx)) * (a² + b² + (a + b)²) + (dy hx / (6 hy)) * (c² + e² + (c + e)²)`,
where `a, b` are the horizontal edge differences and `c, e` are the vertical edge differences. -/
theorem dotProduct_mulVec_q1ElemStiffness2D (dx dy hx hy : ℝ) (u : Fin 2 × Fin 2 → ℝ) :
    let a : ℝ := u (1, 0) - u (0, 0)
    let b : ℝ := u (1, 1) - u (0, 1)
    let c : ℝ := u (0, 1) - u (0, 0)
    let e : ℝ := u (1, 1) - u (1, 0)
    dotProduct u (q1ElemStiffness2D dx dy hx hy *ᵥ u) =
      (dx * hy / (6 * hx)) * (a ^ 2 + b ^ 2 + (a + b) ^ 2) +
      (dy * hx / (6 * hy)) * (c ^ 2 + e ^ 2 + (c + e) ^ 2) := by
  intro a b c e
  dsimp only [a, b, c, e]
  simp only [dotProduct, mulVec, Fintype.sum_prod_type, Fin.sum_univ_two, q1ElemStiffness2D_apply]
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  simp only [↓reduceIte, h01, h10]
  ring

/-- **Positive semidefiniteness of `Matrix.q1ElemStiffness2D`**: for `0 ≤ dx`, `0 ≤ dy`, `0 < hx`,
and `0 < hy`, the anisotropic 2D `Q_1` element stiffness matrix is symmetric positive
semidefinite. -/
theorem posSemidef_q1ElemStiffness2D {dx dy hx hy : ℝ} (hdx : 0 ≤ dx) (hdy : 0 ≤ dy)
    (hhx : 0 < hx) (hhy : 0 < hy) : (q1ElemStiffness2D dx dy hx hy).PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg
    (isHermitian_iff_isSymm.mpr (isSymm_q1ElemStiffness2D dx dy hx hy)) fun u ↦ ?_
  rw [star_trivial, dotProduct_mulVec_q1ElemStiffness2D]
  exact add_nonneg (mul_nonneg (by positivity) (by positivity))
    (mul_nonneg (by positivity) (by positivity))

/-- Scale invariance of 2D `Q_1` element stiffness matrices under uniform geometric dilation
`(hx, hy) ↦ (α * hx, α * hy)` for any `α ≠ 0`. -/
theorem q1ElemStiffness2D_scale (dx dy hx hy : ℝ) {α : ℝ} (hα : α ≠ 0) :
    q1ElemStiffness2D dx dy (α * hx) (α * hy) = q1ElemStiffness2D dx dy hx hy := by
  ext i j
  simp only [q1ElemStiffness2D_apply]
  congr 1
  · by_cases hhx : hx = 0
    · simp [hhx]
    · field_simp
  · by_cases hhy : hy = 0
    · simp [hhy]
    · field_simp

/-- **Exact quadratic mesh-spacing scaling of 2D `Q_1` Myers–Gershgorin safe steps**: scaling
element dimensions `(hx, hy) ↦ (α * hx, α * hy)` by `α > 0` scales `gershgorinSafeStep` by `α²`. -/
theorem gershgorinSafeStep_q1Elem_quadratic_scaling (c dx dy hx hy : ℝ) {α : ℝ} (hα : 0 < α) :
    gershgorinSafeStep c (q1ElemLumpedMass2D (α * hx) (α * hy))
        (q1ElemStiffness2D dx dy (α * hx) (α * hy)) =
      α ^ 2 * gershgorinSafeStep c (q1ElemLumpedMass2D hx hy)
        (q1ElemStiffness2D dx dy hx hy) := by
  rw [q1ElemStiffness2D_scale dx dy hx hy hα.ne', gershgorinSafeStep_def, gershgorinSafeStep_def]
  let f : Fin 2 × Fin 2 → ℝ := fun i ↦
    q1ElemLumpedMass2D hx hy i /
      (|q1ElemStiffness2D dx dy hx hy i i| + (q1ElemStiffness2D dx dy hx hy).offDiagRowSum i)
  have hpt : ∀ i : Fin 2 × Fin 2,
      q1ElemLumpedMass2D (α * hx) (α * hy) i /
          (|q1ElemStiffness2D dx dy hx hy i i| +
            (q1ElemStiffness2D dx dy hx hy).offDiagRowSum i) = α ^ 2 * f i := fun i ↦ by
    simp only [f, q1ElemLumpedMass2D_apply]; ring
  have hinf : Finset.univ.inf' Finset.univ_nonempty (fun i : Fin 2 × Fin 2 ↦
        q1ElemLumpedMass2D (α * hx) (α * hy) i /
          (|q1ElemStiffness2D dx dy hx hy i i| +
            (q1ElemStiffness2D dx dy hx hy).offDiagRowSum i)) =
      α ^ 2 * Finset.univ.inf' Finset.univ_nonempty f := by
    rw [Finset.inf'_congr Finset.univ_nonempty rfl fun i _ ↦ hpt i]
    obtain ⟨i₀, -, hi₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty f
    refine le_antisymm ?_ ((Finset.le_inf'_iff _ _).mpr fun i _ ↦
      mul_le_mul_of_nonneg_left (Finset.inf'_le f (Finset.mem_univ i)) (sq_nonneg α))
    rw [hi₀]
    exact Finset.inf'_le (fun i ↦ α ^ 2 * f i) (Finset.mem_univ i₀)
  rw [hinf]; ring

private lemma q1ElemStiffness2D_sq_apply (dx dy : ℝ) {h : ℝ} (hh : h ≠ 0) (i j : Fin 2 × Fin 2) :
    q1ElemStiffness2D dx dy h h i j =
      dx * (if i.1 = j.1 then 1 else -1) * (if i.2 = j.2 then 2 else 1) / 6 +
      dy * (if i.1 = j.1 then 2 else 1) * (if i.2 = j.2 then 1 else -1) / 6 := by
  simp only [q1ElemStiffness2D_apply]
  field_simp

private lemma diag_add_offDiagRowSum_q1ElemStiffness2D_sq (dx dy : ℝ) {h : ℝ} (hh : 0 < h)
    (i : Fin 2 × Fin 2) :
    |q1ElemStiffness2D dx dy h h i i| + (q1ElemStiffness2D dx dy h h).offDiagRowSum i =
      |(dx + dy) / 3| + |(-2 * dx + dy) / 6| + |(dx - 2 * dy) / 6| + |-(dx + dy) / 6| := by
  have hsum := Finset.add_sum_erase Finset.univ
    (fun j : Fin 2 × Fin 2 ↦ ‖q1ElemStiffness2D dx dy h h i j‖) (Finset.mem_univ i)
  rw [← (q1ElemStiffness2D dx dy h h).offDiagRowSum_def, Real.norm_eq_abs] at hsum
  have hfull : ∑ j : Fin 2 × Fin 2, ‖q1ElemStiffness2D dx dy h h i j‖ =
      |(dx + dy) / 3| + |(-2 * dx + dy) / 6| + |(dx - 2 * dy) / 6| + |-(dx + dy) / 6| := by
    rcases i with ⟨i1, i2⟩
    fin_cases i1 <;> fin_cases i2 <;>
      simp only [Fintype.sum_prod_type, Fin.sum_univ_two, q1ElemStiffness2D_sq_apply dx dy hh.ne',
        Real.norm_eq_abs] <;>
      norm_num <;> ring_nf
  linarith

/-- **Anisotropic square `Q_1` element row `ℓ₁` norm**: whenever `0 < h`, `0 < dy`, and
`2 * dy ≤ dx`, every row of `Matrix.q1ElemStiffness2D dx dy h h` has exact `ℓ₁` norm `dx`. -/
theorem diag_add_offDiagRowSum_q1ElemStiffness2D_of_two_mul_le {dx dy h : ℝ} (hh : 0 < h)
    (hdy : 0 < dy) (haniso : 2 * dy ≤ dx) (i : Fin 2 × Fin 2) :
    |q1ElemStiffness2D dx dy h h i i| + (q1ElemStiffness2D dx dy h h).offDiagRowSum i = dx := by
  rw [diag_add_offDiagRowSum_q1ElemStiffness2D_sq dx dy hh i,
    abs_of_pos (by linarith : 0 < (dx + dy) / 3),
    abs_of_neg (by linarith : (-2 * dx + dy) / 6 < 0),
    abs_of_nonneg (by linarith : 0 ≤ (dx - 2 * dy) / 6),
    abs_of_neg (by linarith : -(dx + dy) / 6 < 0)]
  ring

/-- **Anisotropic square `Q_1` element Myers–Gershgorin safe step**: for `0 < h`, `0 < dy`, and
`2 * dy ≤ dx`, `gershgorinSafeStep c (q1ElemLumpedMass2D h h) (q1ElemStiffness2D dx dy h h) =
c * h² / (4 * dx)`. -/
theorem gershgorinSafeStep_q1ElemStiffness2D_of_two_mul_le (c : ℝ) {dx dy h : ℝ} (hh : 0 < h)
    (hdy : 0 < dy) (haniso : 2 * dy ≤ dx) :
    gershgorinSafeStep c (q1ElemLumpedMass2D h h) (q1ElemStiffness2D dx dy h h) =
      c * h ^ 2 / (4 * dx) := by
  rw [gershgorinSafeStep_def]
  have hval : ∀ i : Fin 2 × Fin 2,
      q1ElemLumpedMass2D h h i /
          (|q1ElemStiffness2D dx dy h h i i| + (q1ElemStiffness2D dx dy h h).offDiagRowSum i) =
        h ^ 2 / (4 * dx) := fun i ↦ by
    rw [q1ElemLumpedMass2D_apply,
      diag_add_offDiagRowSum_q1ElemStiffness2D_of_two_mul_le hh hdy haniso i]
    ring
  rw [Finset.inf'_congr Finset.univ_nonempty rfl fun i _ ↦ hval i, Finset.inf'_const]; ring

/-- **Explicit forward-Euler CFL contractivity for anisotropic square `Q_1` elements**: when
`0 < h`, `0 < dy`, `2 * dy ≤ dx`, and `0 ≤ τ ≤ h² / (2 * dx)`, the lumped-mass explicit Euler step
is contractive in the lumped-mass norm. -/
theorem isLumpedEulerContractive_q1ElemStiffness2D_of_two_mul_le {dx dy h τ : ℝ} (hh : 0 < h)
    (hdy : 0 < dy) (haniso : 2 * dy ≤ dx) (hτ : 0 ≤ τ) (hCFL : τ ≤ h ^ 2 / (2 * dx)) :
    IsLumpedEulerContractive (q1ElemLumpedMass2D h h) (q1ElemStiffness2D dx dy h h) τ := by
  refine isLumpedEulerContractive_of_le_two_mul_gershgorinSafeStep (q1ElemLumpedMass2D_pos hh hh)
    (posSemidef_q1ElemStiffness2D (by linarith) hdy.le hh hh) hτ ?_
  rw [gershgorinSafeStep_q1ElemStiffness2D_of_two_mul_le 1 hh hdy haniso]
  linarith [show 2 * (1 * h ^ 2 / (4 * dx)) = h ^ 2 / (2 * dx) by ring]

/-- **Isotropic square `Q_1` element row `ℓ₁` norm**: for `0 < h` and `0 < d`, every row of
`Matrix.q1ElemStiffness2D d d h h` has exact `ℓ₁` norm `4 * d / 3`. -/
theorem diag_add_offDiagRowSum_q1ElemStiffness2D_iso {d h : ℝ} (hh : 0 < h) (hd : 0 < d)
    (i : Fin 2 × Fin 2) :
    |q1ElemStiffness2D d d h h i i| + (q1ElemStiffness2D d d h h).offDiagRowSum i = 4 * d / 3 := by
  rw [diag_add_offDiagRowSum_q1ElemStiffness2D_sq d d hh i,
    abs_of_pos (by linarith : 0 < (d + d) / 3),
    abs_of_neg (by linarith : (-2 * d + d) / 6 < 0),
    abs_of_neg (by linarith : (d - 2 * d) / 6 < 0),
    abs_of_neg (by linarith : -(d + d) / 6 < 0)]
  ring

/-- **Isotropic square `Q_1` element Myers–Gershgorin safe step**: for `0 < h` and `0 < d`,
`gershgorinSafeStep c (q1ElemLumpedMass2D h h) (q1ElemStiffness2D d d h h) =
3 * c * h² / (16 * d)`. -/
theorem gershgorinSafeStep_q1ElemStiffness2D_iso (c : ℝ) {d h : ℝ} (hh : 0 < h) (hd : 0 < d) :
    gershgorinSafeStep c (q1ElemLumpedMass2D h h) (q1ElemStiffness2D d d h h) =
      3 * c * h ^ 2 / (16 * d) := by
  rw [gershgorinSafeStep_def]
  have hval : ∀ i : Fin 2 × Fin 2,
      q1ElemLumpedMass2D h h i /
          (|q1ElemStiffness2D d d h h i i| + (q1ElemStiffness2D d d h h).offDiagRowSum i) =
        3 * h ^ 2 / (16 * d) := fun i ↦ by
    rw [q1ElemLumpedMass2D_apply, diag_add_offDiagRowSum_q1ElemStiffness2D_iso hh hd i]
    have hd_ne : d ≠ 0 := hd.ne'
    field_simp; ring
  rw [Finset.inf'_congr Finset.univ_nonempty rfl fun i _ ↦ hval i, Finset.inf'_const]; ring

/-- **Explicit forward-Euler CFL contractivity for isotropic square `Q_1` elements**: when
`0 < h`, `0 < d`, and `0 ≤ τ ≤ 3 * h² / (8 * d)`, the lumped-mass explicit Euler step is
contractive in the lumped-mass norm. -/
theorem isLumpedEulerContractive_q1ElemStiffness2D_iso {d h τ : ℝ} (hh : 0 < h) (hd : 0 < d)
    (hτ : 0 ≤ τ) (hCFL : τ ≤ 3 * h ^ 2 / (8 * d)) :
    IsLumpedEulerContractive (q1ElemLumpedMass2D h h) (q1ElemStiffness2D d d h h) τ := by
  refine isLumpedEulerContractive_of_le_two_mul_gershgorinSafeStep (q1ElemLumpedMass2D_pos hh hh)
    (posSemidef_q1ElemStiffness2D hd.le hd.le hh hh) hτ ?_
  rw [gershgorinSafeStep_q1ElemStiffness2D_iso 1 hh hd]
  linarith [show 2 * (3 * 1 * h ^ 2 / (16 * d)) = 3 * h ^ 2 / (8 * d) by ring]

end Q1Element2D

/-! ### Assembled 9-Point Interior `Q_1` Patch Stencil -/

section Q1InteriorPatch2D

/-- Assembled 9-point interior stiffness row on a `3 × 3` nodal patch (`Fin 3 × Fin 3`) formed by
four square `Q_1` elements meeting at the center node `(1, 1)` with principal diffusivities
`dx, dy`. -/
noncomputable def q1InteriorRow2D (dx dy : ℝ) : (Fin 3 × Fin 3) → ℝ :=
  fun p ↦
    if p.1 = 1 then
      if p.2 = 1 then 4 * (dx + dy) / 3 else (dx - 2 * dy) / 3
    else
      if p.2 = 1 then (-2 * dx + dy) / 3 else -(dx + dy) / 6

/-- Definitional unfolding of `Matrix.q1InteriorRow2D`. -/
theorem q1InteriorRow2D_def (dx dy : ℝ) :
    q1InteriorRow2D dx dy = fun p ↦
      if p.1 = 1 then
        if p.2 = 1 then 4 * (dx + dy) / 3 else (dx - 2 * dy) / 3
      else
        if p.2 = 1 then (-2 * dx + dy) / 3 else -(dx + dy) / 6 := rfl

@[simp, grind =] theorem q1InteriorRow2D_apply (dx dy : ℝ) (p : Fin 3 × Fin 3) :
    q1InteriorRow2D dx dy p =
      if p.1 = 1 then
        if p.2 = 1 then 4 * (dx + dy) / 3 else (dx - 2 * dy) / 3
      else
        if p.2 = 1 then (-2 * dx + dy) / 3 else -(dx + dy) / 6 := rfl

/-- Four-element assembly verification: the center, horizontal, vertical, and corner entries of
`Matrix.q1InteriorRow2D` equal `4×`, `2×`, `2×`, and `1×` the corresponding entries of
`Matrix.q1ElemStiffness2D dx dy h h` for any `h ≠ 0`. -/
theorem q1InteriorRow2D_eq_assembled (dx dy : ℝ) {h : ℝ} (hh : h ≠ 0) :
    q1InteriorRow2D dx dy (1, 1) = 4 * q1ElemStiffness2D dx dy h h (0, 0) (0, 0) ∧
    q1InteriorRow2D dx dy (0, 1) = 2 * q1ElemStiffness2D dx dy h h (0, 0) (1, 0) ∧
    q1InteriorRow2D dx dy (1, 0) = 2 * q1ElemStiffness2D dx dy h h (0, 0) (0, 1) ∧
    q1InteriorRow2D dx dy (0, 0) = q1ElemStiffness2D dx dy h h (0, 0) (1, 1) := by
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have h01_3 : (0 : Fin 3) ≠ 1 := by decide
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp only [q1InteriorRow2D_apply, q1ElemStiffness2D_apply, ↓reduceIte, h01, h01_3] <;>
    field_simp <;> ring

/-- The `ℓ₁` norm `∑ p, |q1InteriorRow2D dx dy p|` of the assembled 9-point interior `Q_1`
stiffness row. -/
noncomputable def q1InteriorRowL1Sum2D (dx dy : ℝ) : ℝ :=
  ∑ p : Fin 3 × Fin 3, |q1InteriorRow2D dx dy p|

/-- Definitional unfolding of `Matrix.q1InteriorRowL1Sum2D`. -/
theorem q1InteriorRowL1Sum2D_def (dx dy : ℝ) :
    q1InteriorRowL1Sum2D dx dy = ∑ p : Fin 3 × Fin 3, |q1InteriorRow2D dx dy p| := rfl

/-- Nonnegativity of `Matrix.q1InteriorRowL1Sum2D`. -/
theorem q1InteriorRowL1Sum2D_nonneg (dx dy : ℝ) : 0 ≤ q1InteriorRowL1Sum2D dx dy :=
  Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

/-- Zero row-sum (constant-mode kernel) property of the assembled 9-point interior `Q_1` row. -/
theorem sum_q1InteriorRow2D_eq_zero (dx dy : ℝ) :
    ∑ p : Fin 3 × Fin 3, q1InteriorRow2D dx dy p = 0 := by
  simp only [Fintype.sum_prod_type, Fin.sum_univ_three, q1InteriorRow2D_apply]
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  have h21 : (2 : Fin 3) ≠ 1 := by decide
  simp only [↓reduceIte, h01, h21]
  ring

private lemma q1InteriorRowL1Sum2D_eq (dx dy : ℝ) :
    q1InteriorRowL1Sum2D dx dy =
      |4 * (dx + dy) / 3| + 2 * |(-2 * dx + dy) / 3| + 2 * |(dx - 2 * dy) / 3| +
        4 * |-(dx + dy) / 6| := by
  rw [q1InteriorRowL1Sum2D_def]
  simp only [Fintype.sum_prod_type, Fin.sum_univ_three, q1InteriorRow2D_apply]
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  have h21 : (2 : Fin 3) ≠ 1 := by decide
  simp only [↓reduceIte, h01, h21]
  ring

/-- **Anisotropic assembled interior `Q_1` row `ℓ₁` norm**: whenever `0 < dy` and `2 * dy ≤ dx`,
`q1InteriorRowL1Sum2D dx dy = 4 * dx`. -/
theorem q1InteriorRowL1Sum2D_of_two_mul_le {dx dy : ℝ} (hdy : 0 < dy) (haniso : 2 * dy ≤ dx) :
    q1InteriorRowL1Sum2D dx dy = 4 * dx := by
  rw [q1InteriorRowL1Sum2D_eq,
    abs_of_pos (by linarith : 0 < 4 * (dx + dy) / 3),
    abs_of_neg (by linarith : (-2 * dx + dy) / 3 < 0),
    abs_of_nonneg (by linarith : 0 ≤ (dx - 2 * dy) / 3),
    abs_of_neg (by linarith : -(dx + dy) / 6 < 0)]
  ring

/-- **Anisotropic assembled interior `Q_1` Myers–Gershgorin safe step**: for an interior node of
lumped mass `h²`, `c * (h² / q1InteriorRowL1Sum2D dx dy) = c * h² / (4 * dx)` whenever `0 < dy`
and `2 * dy ≤ dx`, matching the single-element safe step identically. -/
theorem q1InteriorGershgorinStep_of_two_mul_le (c h : ℝ) {dx dy : ℝ} (hdy : 0 < dy)
    (haniso : 2 * dy ≤ dx) :
    c * (h ^ 2 / q1InteriorRowL1Sum2D dx dy) = c * h ^ 2 / (4 * dx) := by
  rw [q1InteriorRowL1Sum2D_of_two_mul_le hdy haniso]; ring

/-- **Isotropic assembled interior `Q_1` row `ℓ₁` norm**: for `0 < d`,
`q1InteriorRowL1Sum2D d d = 16 * d / 3`. -/
theorem q1InteriorRowL1Sum2D_iso {d : ℝ} (hd : 0 < d) :
    q1InteriorRowL1Sum2D d d = 16 * d / 3 := by
  rw [q1InteriorRowL1Sum2D_eq,
    abs_of_pos (by linarith : 0 < 4 * (d + d) / 3),
    abs_of_neg (by linarith : (-2 * d + d) / 3 < 0),
    abs_of_neg (by linarith : (d - 2 * d) / 3 < 0),
    abs_of_neg (by linarith : -(d + d) / 6 < 0)]
  ring

/-- **Isotropic assembled interior `Q_1` Myers–Gershgorin safe step**: for an interior node of
lumped mass `h²` and `0 < d`, `c * (h² / q1InteriorRowL1Sum2D d d) = 3 * c * h² / (16 * d)`,
matching the single-element isotropic safe step identically. -/
theorem q1InteriorGershgorinStep_iso (c h : ℝ) {d : ℝ} (hd : 0 < d) :
    c * (h ^ 2 / q1InteriorRowL1Sum2D d d) = 3 * c * h ^ 2 / (16 * d) := by
  rw [q1InteriorRowL1Sum2D_iso hd]
  have hd_ne : d ≠ 0 := hd.ne'
  field_simp

/-- Equivalence of assembled interior 9-point stencil and element-level Myers–Gershgorin safe steps
in the strongly anisotropic regime `2 * dy ≤ dx`. -/
theorem q1InteriorGershgorinStep_eq_elem_of_two_mul_le (c : ℝ) {dx dy h : ℝ} (hh : 0 < h)
    (hdy : 0 < dy) (haniso : 2 * dy ≤ dx) :
    c * (h ^ 2 / q1InteriorRowL1Sum2D dx dy) =
      gershgorinSafeStep c (q1ElemLumpedMass2D h h) (q1ElemStiffness2D dx dy h h) := by
  rw [q1InteriorGershgorinStep_of_two_mul_le c h hdy haniso,
    gershgorinSafeStep_q1ElemStiffness2D_of_two_mul_le c hh hdy haniso]

/-- Equivalence of assembled interior 9-point stencil and element-level Myers–Gershgorin safe steps
in the isotropic regime `dx = dy = d > 0`. -/
theorem q1InteriorGershgorinStep_eq_elem_iso (c : ℝ) {d h : ℝ} (hh : 0 < h) (hd : 0 < d) :
    c * (h ^ 2 / q1InteriorRowL1Sum2D d d) =
      gershgorinSafeStep c (q1ElemLumpedMass2D h h) (q1ElemStiffness2D d d h h) := by
  rw [q1InteriorGershgorinStep_iso c h hd, gershgorinSafeStep_q1ElemStiffness2D_iso c hh hd]

end Q1InteriorPatch2D

end Matrix
