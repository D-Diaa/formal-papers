module

public import PaperLib.Optimization.Combinatorial.Submodular
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Real.Sqrt

import Mathlib.Tactic.Positivity

/-!
# Scalar Partial Minimization and Pooled Square-Root Submodularity

This module develops Topkis-type submodularity for parametric scalar partial minimization, the
exact square-root variational conjugate identity, and submodularity/polymatroidity of pooled
square-root separable box minimization:

* **Topkis scalar partial minimization**: for a linearly ordered parameter space `α`, nonempty
  feasible domain `D : Set α`, element-wise monotone functions `χ : E → α → ℝ`, and an arbitrary
  coupling term `ψ : α → ℝ` (or extended-real `ψ : α → WithTop ℝ`), the partial minimum
  `scalarPartialMin D χ ψ S = sInf ((fun τ ↦ ∑ e ∈ S, χ e τ + ψ τ) '' D)` is submodular on
  `Finset E` (`scalarPartialMin_union_add_inter_le`, `isSubmodular_scalarPartialMin`,
  `isSubmodular_scalarPartialMinWithTop`), monotone when `χ ≥ 0` (`monotone_scalarPartialMin`), and
  a polymatroid rank function when in addition `sInf (ψ '' D) = 0`
  (`isPolymatroidFn_scalarPartialMin`).
* **Square-root variational conjugate**: for `0 ≤ b` and `0 ≤ V`, the AM–GM upper envelope
  `b * √V ≤ τ * V + b ^ 2 / (4 * τ)` for all `τ > 0` (`mul_sqrt_le_add_div`), exact attainment at
  `τ = b / (2 * √V)` for `0 < b` and `0 < V` (`mul_sqrt_eq_add_div_of_pos`), boundedness below
  (`bddBelow_sqrt_conjugate`), and the exact infimum representation
  `b * √V = sInf ((fun τ ↦ τ * V + b ^ 2 / (4 * τ)) '' Set.Ioi 0)` (`mul_sqrt_eq_sInf`), covering
  the degenerate boundary cases `b = 0` and `V = 0`.
* **Pooled square-root separable partial minimization**: over Mathlib's canonical product box
  `Set.pi (S : Set E) (fun e ↦ Set.Icc (l e) (u e))`, minimizing
  `∑ e ∈ S, c e (Q e) + B * √(∑ e ∈ S, s e (Q e))` defines `pooledSqrtMin l u c s B S`. Its
  per-coordinate Lagrangian fiber minimum `scalarFiberMin l u c s e τ` is monotone and concave on
  `Set.Ici 0` (`scalarFiberMin_monotoneOn`, `scalarFiberMin_concaveOn`), the pooled problem attains
  its minimum by compactness (`exists_isMinOn_pooledSqrtMin`) and coincides with
  `scalarPartialMin (Set.Ioi 0) (scalarFiberMin l u c s) (fun τ ↦ B ^ 2 / (4 * τ)) S`
  (`pooledSqrtMin_eq_scalarPartialMin`), yielding `isSubmodular_pooledSqrtMin`,
  `monotone_pooledSqrtMin`, and `isPolymatroidFn_pooledSqrtMin`.
* **Non-vacuity and sharpness witnesses**: an explicit `Fin 2` instance on `[1, 2]` with `B > 0`
  demonstrating strict submodularity of `pooledSqrtMin` (`exists_strict_submodular_pooledSqrtMin`),
  and a `Fin 2` sharpness counterexample proving that dropping monotonicity of `χ` destroys
  submodularity of `scalarPartialMin` (`exists_not_isSubmodular_scalarPartialMin_of_nonmonotone`).

## Main declarations

* `scalarPartialMin`, `scalarPartialMin_def`, `le_scalarPartialMin`, `scalarPartialMin_le`,
  `scalarPartialMin_empty`, `scalarPartialMin_add_modular`, `scalarPartialMin_union_add_inter_le`,
  `isSubmodular_scalarPartialMin`, `monotone_scalarPartialMin`,
  `isPolymatroidFn_scalarPartialMin`.
* `scalarPartialMinWithTop`, `scalarPartialMinWithTop_def`, `scalarPartialMinWithTop_empty`,
  `isSubmodular_scalarPartialMinWithTop`.
* `mul_sqrt_le_add_div`, `mul_sqrt_eq_add_div_of_pos`, `bddBelow_sqrt_conjugate`,
  `mul_sqrt_eq_sInf`.
* `pooledSqrtMin`, `pooledSqrtMin_def`, `scalarFiberMin`, `scalarFiberMin_def`,
  `scalarFiberMin_monotoneOn`, `scalarFiberMin_monotoneOn_Ioi`, `scalarFiberMin_concaveOn`,
  `scalarFiberMin_concaveOn_Ioi`, `exists_isMinOn_pooledSqrtMin`,
  `pooledSqrtMin_eq_scalarPartialMin`, `pooledSqrtMin_empty`, `isSubmodular_pooledSqrtMin`,
  `monotone_pooledSqrtMin`, `isPolymatroidFn_pooledSqrtMin`.
* `pooledSqrtWitnessFinTwo`, `isPolymatroidFn_pooledSqrtWitnessFinTwo`,
  `strict_submodular_pooledSqrtWitnessFinTwo`, `exists_strict_submodular_pooledSqrtMin`,
  `nonmonotoneFiberFinTwo`, `not_isSubmodular_scalarPartialMin_nonmonotoneFiberFinTwo`,
  `exists_not_isSubmodular_scalarPartialMin_of_nonmonotone`.
-/

@[expose] public section

/-! ### Topkis scalar partial minimization -/

section ScalarPartialMin

variable {E α : Type*}

/-- The scalar partial minimum `S ↦ inf_{τ ∈ D} (∑ e ∈ S, χ e τ + ψ τ)` of a family of
element-wise functions `χ : E → α → ℝ` plus a coupling term `ψ : α → ℝ` over a parameter set
`D : Set α`. -/
noncomputable def scalarPartialMin (D : Set α) (χ : E → α → ℝ) (ψ : α → ℝ) (S : Finset E) : ℝ :=
  sInf ((fun τ ↦ ∑ e ∈ S, χ e τ + ψ τ) '' D)

/-- Definitional formula for `scalarPartialMin`. -/
theorem scalarPartialMin_def (D : Set α) (χ : E → α → ℝ) (ψ : α → ℝ) (S : Finset E) :
    scalarPartialMin D χ ψ S = sInf ((fun τ ↦ ∑ e ∈ S, χ e τ + ψ τ) '' D) := rfl

/-- Any uniform lower bound on `τ ↦ ∑ e ∈ S, χ e τ + ψ τ` over nonempty `D` bounds
`scalarPartialMin D χ ψ S` from below. -/
theorem le_scalarPartialMin {D : Set α} {χ : E → α → ℝ} {ψ : α → ℝ} {S : Finset E} {c : ℝ}
    (hD : D.Nonempty) (hc : ∀ τ ∈ D, c ≤ ∑ e ∈ S, χ e τ + ψ τ) :
    c ≤ scalarPartialMin D χ ψ S :=
  le_csInf (hD.image _) fun _ ⟨τ, hτ, hEq⟩ ↦ hEq ▸ hc τ hτ

/-- When the objective is bounded below on `D`, `scalarPartialMin D χ ψ S` is at most every value
`∑ e ∈ S, χ e τ + ψ τ` for `τ ∈ D`. -/
theorem scalarPartialMin_le {D : Set α} {χ : E → α → ℝ} {ψ : α → ℝ} {S : Finset E}
    (hbdd : BddBelow ((fun τ ↦ ∑ e ∈ S, χ e τ + ψ τ) '' D)) {τ : α} (hτ : τ ∈ D) :
    scalarPartialMin D χ ψ S ≤ ∑ e ∈ S, χ e τ + ψ τ :=
  csInf_le hbdd ⟨τ, hτ, rfl⟩

/-- On the empty set, `scalarPartialMin D χ ψ ∅` simplifies to `sInf (ψ '' D)`. -/
@[simp, grind =] theorem scalarPartialMin_empty (D : Set α) (χ : E → α → ℝ) (ψ : α → ℝ) :
    scalarPartialMin D χ ψ ∅ = sInf (ψ '' D) := by
  simp [scalarPartialMin_def]

/-- Adding a parameter-independent modular term `a : E → ℝ` to `χ` shifts `scalarPartialMin` by
`∑ e ∈ S, a e`. -/
theorem scalarPartialMin_add_modular {D : Set α} (hD : D.Nonempty) (χ : E → α → ℝ) (a : E → ℝ)
    (ψ : α → ℝ) (S : Finset E) (hbdd : BddBelow ((fun τ ↦ ∑ e ∈ S, χ e τ + ψ τ) '' D)) :
    scalarPartialMin D (fun e τ ↦ χ e τ + a e) ψ S =
      scalarPartialMin D χ ψ S + ∑ e ∈ S, a e := by
  have hbdd' : BddBelow ((fun τ ↦ ∑ e ∈ S, (χ e τ + a e) + ψ τ) '' D) := by
    obtain ⟨m, hm⟩ := hbdd
    refine ⟨m + ∑ e ∈ S, a e, fun y ⟨τ, hτ, hEq⟩ ↦ ?_⟩
    dsimp only at hEq
    rw [← hEq, Finset.sum_add_distrib]
    have hmτ : m ≤ ∑ e ∈ S, χ e τ + ψ τ := hm ⟨τ, hτ, rfl⟩
    linarith
  refine le_antisymm ?_ ?_
  · rw [← sub_le_iff_le_add]
    refine le_csInf (hD.image _) fun y ⟨τ, hτ, hEq⟩ ↦ ?_
    dsimp only at hEq
    rw [← hEq, sub_le_iff_le_add]
    have hle := scalarPartialMin_le hbdd' hτ
    rw [Finset.sum_add_distrib] at hle
    linarith
  · refine le_scalarPartialMin hD fun τ hτ ↦ ?_
    rw [Finset.sum_add_distrib]
    have hle := scalarPartialMin_le hbdd hτ
    linarith

/-- **Pairwise Topkis Scalar Partial Minimization**: if `D` is nonempty in a linear order `α`,
each `χ e` is monotone on `D`, and the objectives for `S ∪ T` and `S ∩ T` are bounded below on `D`,
then `scalarPartialMin D χ ψ` satisfies the submodular inequality at `(S, T)`. -/
theorem scalarPartialMin_union_add_inter_le [DecidableEq E] [LinearOrder α] {D : Set α}
    {χ : E → α → ℝ} {ψ : α → ℝ} {S T : Finset E} (hD : D.Nonempty)
    (hmono : ∀ e, MonotoneOn (χ e) D)
    (hbddU : BddBelow ((fun τ ↦ ∑ e ∈ S ∪ T, χ e τ + ψ τ) '' D))
    (hbddI : BddBelow ((fun τ ↦ ∑ e ∈ S ∩ T, χ e τ + ψ τ) '' D)) :
    scalarPartialMin D χ ψ (S ∪ T) + scalarPartialMin D χ ψ (S ∩ T) ≤
      scalarPartialMin D χ ψ S + scalarPartialMin D χ ψ T := by
  have hpair : ∀ τ₁ ∈ D, ∀ τ₂ ∈ D,
      scalarPartialMin D χ ψ (S ∪ T) + scalarPartialMin D χ ψ (S ∩ T) ≤
        (∑ e ∈ S, χ e τ₁ + ψ τ₁) + (∑ e ∈ T, χ e τ₂ + ψ τ₂) := by
    intro τ₁ hτ₁ τ₂ hτ₂
    have hle_min : scalarPartialMin D χ ψ (S ∪ T) ≤
        ∑ e ∈ S ∪ T, χ e (min τ₁ τ₂) + ψ (min τ₁ τ₂) :=
      scalarPartialMin_le hbddU (min_rec' (· ∈ D) hτ₁ hτ₂)
    have hle_max : scalarPartialMin D χ ψ (S ∩ T) ≤
        ∑ e ∈ S ∩ T, χ e (max τ₁ τ₂) + ψ (max τ₁ τ₂) :=
      scalarPartialMin_le hbddI (max_rec' (· ∈ D) hτ₁ hτ₂)
    have hkey :
        (∑ e ∈ S ∪ T, χ e (min τ₁ τ₂) + ψ (min τ₁ τ₂)) +
          (∑ e ∈ S ∩ T, χ e (max τ₁ τ₂) + ψ (max τ₁ τ₂)) ≤
        (∑ e ∈ S, χ e τ₁ + ψ τ₁) + (∑ e ∈ T, χ e τ₂ + ψ τ₂) := by
      rcases le_total τ₁ τ₂ with hle | hle
      · rw [min_eq_left hle, max_eq_right hle]
        have hST : ∑ e ∈ S ∪ T, χ e τ₁ + ∑ e ∈ S ∩ T, χ e τ₂ ≤
            ∑ e ∈ S, χ e τ₁ + ∑ e ∈ T, χ e τ₂ := by
          have hU : ∑ e ∈ S ∪ T, χ e τ₁ = ∑ e ∈ S, χ e τ₁ + ∑ e ∈ T \ S, χ e τ₁ := by
            rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_self_eq_union]
          have hT : ∑ e ∈ T, χ e τ₂ = ∑ e ∈ S ∩ T, χ e τ₂ + ∑ e ∈ T \ S, χ e τ₂ := by
            rw [add_comm, Finset.inter_comm, ← Finset.sum_union (Finset.disjoint_sdiff_inter T S),
              Finset.sdiff_union_inter]
          have hdiff : ∑ e ∈ T \ S, χ e τ₁ ≤ ∑ e ∈ T \ S, χ e τ₂ :=
            Finset.sum_le_sum fun e _ ↦ hmono e hτ₁ hτ₂ hle
          linarith
        linarith
      · rw [min_eq_right hle, max_eq_left hle]
        have hST : ∑ e ∈ S ∪ T, χ e τ₂ + ∑ e ∈ S ∩ T, χ e τ₁ ≤
            ∑ e ∈ S, χ e τ₁ + ∑ e ∈ T, χ e τ₂ := by
          have hU : ∑ e ∈ S ∪ T, χ e τ₂ = ∑ e ∈ T, χ e τ₂ + ∑ e ∈ S \ T, χ e τ₂ := by
            rw [Finset.union_comm, ← Finset.sum_union Finset.disjoint_sdiff,
              Finset.union_sdiff_self_eq_union]
          have hS : ∑ e ∈ S, χ e τ₁ = ∑ e ∈ S ∩ T, χ e τ₁ + ∑ e ∈ S \ T, χ e τ₁ := by
            rw [add_comm, ← Finset.sum_union (Finset.disjoint_sdiff_inter S T),
              Finset.sdiff_union_inter]
          have hdiff : ∑ e ∈ S \ T, χ e τ₂ ≤ ∑ e ∈ S \ T, χ e τ₁ :=
            Finset.sum_le_sum fun e _ ↦ hmono e hτ₂ hτ₁ hle
          linarith
        linarith
    exact (add_le_add hle_min hle_max).trans hkey
  have h1 : ∀ τ₁ ∈ D,
      scalarPartialMin D χ ψ (S ∪ T) + scalarPartialMin D χ ψ (S ∩ T) -
          (∑ e ∈ S, χ e τ₁ + ψ τ₁) ≤ scalarPartialMin D χ ψ T := fun τ₁ hτ₁ ↦
    le_scalarPartialMin hD fun τ₂ hτ₂ ↦ sub_le_iff_le_add'.mpr (hpair τ₁ hτ₁ τ₂ hτ₂)
  have h2 :
      scalarPartialMin D χ ψ (S ∪ T) + scalarPartialMin D χ ψ (S ∩ T) -
          scalarPartialMin D χ ψ T ≤ scalarPartialMin D χ ψ S :=
    le_scalarPartialMin hD fun τ₁ hτ₁ ↦ by linarith [h1 τ₁ hτ₁]
  linarith

/-- **Topkis Scalar Partial Minimization Submodularity**: if `D` is nonempty in a linear order `α`,
each `χ e` is monotone on `D`, and every finite-subset objective is bounded below on `D`, then
`scalarPartialMin D χ ψ` is submodular on `Finset E`. -/
theorem isSubmodular_scalarPartialMin [DecidableEq E] [LinearOrder α] {D : Set α}
    {χ : E → α → ℝ} {ψ : α → ℝ} (hD : D.Nonempty) (hmono : ∀ e, MonotoneOn (χ e) D)
    (hbdd : ∀ S : Finset E, BddBelow ((fun τ ↦ ∑ e ∈ S, χ e τ + ψ τ) '' D)) :
    TauCeti.IsSubmodular (scalarPartialMin D χ ψ) :=
  (TauCeti.isSubmodular_def _).mpr fun S T ↦
    scalarPartialMin_union_add_inter_le hD hmono (hbdd (S ∪ T)) (hbdd (S ∩ T))

/-- Extended-real (`WithTop ℝ`) coupling variant of scalar partial minimization, restricting to the
effective domain `{τ ∈ D | ψ τ ≠ ⊤}`. -/
noncomputable def scalarPartialMinWithTop (D : Set α) (χ : E → α → ℝ) (ψ : α → WithTop ℝ)
    (S : Finset E) : ℝ :=
  scalarPartialMin {τ ∈ D | ψ τ ≠ ⊤} χ (fun τ ↦ (ψ τ).untopD 0) S

/-- Definitional formula for `scalarPartialMinWithTop`. -/
theorem scalarPartialMinWithTop_def (D : Set α) (χ : E → α → ℝ) (ψ : α → WithTop ℝ)
    (S : Finset E) :
    scalarPartialMinWithTop D χ ψ S =
      scalarPartialMin {τ ∈ D | ψ τ ≠ ⊤} χ (fun τ ↦ (ψ τ).untopD 0) S := rfl

/-- On the empty set, `scalarPartialMinWithTop D χ ψ ∅` simplifies to the infimum of
`(ψ τ).untopD 0` over the effective domain `{τ ∈ D | ψ τ ≠ ⊤}`. -/
@[simp, grind =] theorem scalarPartialMinWithTop_empty (D : Set α) (χ : E → α → ℝ)
    (ψ : α → WithTop ℝ) :
    scalarPartialMinWithTop D χ ψ ∅ =
      sInf ((fun τ ↦ (ψ τ).untopD 0) '' {τ ∈ D | ψ τ ≠ ⊤}) := by
  simp [scalarPartialMinWithTop_def]

/-- **Extended-Real Scalar Partial Minimization Submodularity**: for `ψ : α → WithTop ℝ` with
nonempty effective domain `{τ ∈ D | ψ τ ≠ ⊤}`, monotone `χ e` on `D`, and finite infima (bounded
below on the effective domain for every `S`), `scalarPartialMinWithTop D χ ψ` is submodular. -/
theorem isSubmodular_scalarPartialMinWithTop [DecidableEq E] [LinearOrder α] {D : Set α}
    {χ : E → α → ℝ} {ψ : α → WithTop ℝ} (hdom : {τ ∈ D | ψ τ ≠ ⊤}.Nonempty)
    (hmono : ∀ e, MonotoneOn (χ e) D)
    (hbdd : ∀ S : Finset E,
      BddBelow ((fun τ ↦ ∑ e ∈ S, χ e τ + (ψ τ).untopD 0) '' {τ ∈ D | ψ τ ≠ ⊤})) :
    TauCeti.IsSubmodular (scalarPartialMinWithTop D χ ψ) :=
  isSubmodular_scalarPartialMin hdom
    (fun e ↦ (hmono e).mono fun _ hτ ↦ hτ.1) hbdd

/-- When every `χ e` is nonnegative on nonempty `D` and every finite-subset objective is bounded
below on `D`, `scalarPartialMin D χ ψ` is monotone with respect to subset inclusion. -/
theorem monotone_scalarPartialMin {D : Set α} {χ : E → α → ℝ} {ψ : α → ℝ}
    (hD : D.Nonempty) (hnonneg : ∀ e, ∀ τ ∈ D, 0 ≤ χ e τ)
    (hbdd : ∀ S : Finset E, BddBelow ((fun τ ↦ ∑ e ∈ S, χ e τ + ψ τ) '' D)) :
    Monotone (scalarPartialMin D χ ψ) := fun S _ hST ↦
  le_scalarPartialMin hD fun τ hτ ↦
    (scalarPartialMin_le (hbdd S) hτ).trans
      (add_le_add (Finset.sum_le_sum_of_subset_of_nonneg hST fun e _ _ ↦ hnonneg e τ hτ) le_rfl)

/-- If `D` is nonempty in a linear order `α`, each `χ e` is monotone and nonnegative on `D`, every
finite-subset objective is bounded below on `D`, and `sInf (ψ '' D) = 0`, then
`scalarPartialMin D χ ψ` is a polymatroid rank function. -/
theorem isPolymatroidFn_scalarPartialMin [DecidableEq E] [LinearOrder α] {D : Set α}
    {χ : E → α → ℝ} {ψ : α → ℝ} (hD : D.Nonempty) (hmono : ∀ e, MonotoneOn (χ e) D)
    (hnonneg : ∀ e, ∀ τ ∈ D, 0 ≤ χ e τ)
    (hbdd : ∀ S : Finset E, BddBelow ((fun τ ↦ ∑ e ∈ S, χ e τ + ψ τ) '' D))
    (h0 : sInf (ψ '' D) = 0) :
    IsPolymatroidFn (scalarPartialMin D χ ψ) :=
  ⟨by rw [scalarPartialMin_empty, h0], monotone_scalarPartialMin hD hnonneg hbdd,
    isSubmodular_scalarPartialMin hD hmono hbdd⟩

end ScalarPartialMin

/-! ### Square-root variational conjugate -/

section SqrtConjugate

/-- **Square-Root AM–GM Upper Envelope**: for `0 ≤ V` and every `τ > 0`,
`b * √V ≤ τ * V + b ^ 2 / (4 * τ)` (holds for arbitrary signed `b : ℝ`, including `0 ≤ b`). -/
theorem mul_sqrt_le_add_div {b V τ : ℝ} (hV : 0 ≤ V) (hτ : 0 < τ) :
    b * Real.sqrt V ≤ τ * V + b ^ 2 / (4 * τ) := by
  have hsq : 0 ≤ (2 * τ * Real.sqrt V - b) ^ 2 := sq_nonneg _
  have h4τ : 0 < 4 * τ := by positivity
  rw [← sub_nonneg]
  have hid : τ * V + b ^ 2 / (4 * τ) - b * Real.sqrt V =
      (2 * τ * Real.sqrt V - b) ^ 2 / (4 * τ) := by
    field_simp [hτ.ne']
    nlinarith [Real.sq_sqrt hV]
  rw [hid]
  exact div_nonneg hsq h4τ.le

/-- **Attainment of the Square-Root Variational Bound**: for `0 < b` and `0 < V`, equality holds
in `mul_sqrt_le_add_div` at `τ = b / (2 * √V)`. -/
theorem mul_sqrt_eq_add_div_of_pos {b V : ℝ} (hb : 0 < b) (hV : 0 < V) :
    b * Real.sqrt V =
      (b / (2 * Real.sqrt V)) * V + b ^ 2 / (4 * (b / (2 * Real.sqrt V))) := by
  have hs : 0 < Real.sqrt V := Real.sqrt_pos.mpr hV
  have hsq : Real.sqrt V ^ 2 = V := Real.sq_sqrt hV.le
  field_simp [hb.ne', hs.ne']
  nlinarith [hsq]

/-- For `0 ≤ V`, the image of `τ ↦ τ * V + b ^ 2 / (4 * τ)` on `Set.Ioi 0` is bounded below
(by `b * √V`). -/
theorem bddBelow_sqrt_conjugate {b V : ℝ} (hV : 0 ≤ V) :
    BddBelow ((fun τ : ℝ ↦ τ * V + b ^ 2 / (4 * τ)) '' Set.Ioi 0) :=
  ⟨b * Real.sqrt V, fun _ ⟨_, hτ, hEq⟩ ↦ hEq ▸ mul_sqrt_le_add_div hV hτ⟩

/-- **Exact Square-Root Variational Conjugate**: for `0 ≤ b` and `0 ≤ V`,
`b * √V = sInf ((fun τ ↦ τ * V + b ^ 2 / (4 * τ)) '' Set.Ioi 0)`, including the boundary cases
`b = 0` and `V = 0`. -/
theorem mul_sqrt_eq_sInf {b V : ℝ} (hb : 0 ≤ b) (hV : 0 ≤ V) :
    b * Real.sqrt V = sInf ((fun τ : ℝ ↦ τ * V + b ^ 2 / (4 * τ)) '' Set.Ioi 0) := by
  have hne : ((fun τ : ℝ ↦ τ * V + b ^ 2 / (4 * τ)) '' Set.Ioi 0).Nonempty :=
    ⟨1 * V + b ^ 2 / (4 * 1), 1, by simp, rfl⟩
  have hbdd : BddBelow ((fun τ : ℝ ↦ τ * V + b ^ 2 / (4 * τ)) '' Set.Ioi 0) :=
    bddBelow_sqrt_conjugate hV
  refine le_antisymm (le_csInf hne fun _ ⟨τ, hτ, hEq⟩ ↦ hEq ▸ mul_sqrt_le_add_div hV hτ) ?_
  rcases hb.eq_or_lt with rfl | hb_pos
  · rw [zero_mul]
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    rw [zero_add]
    rcases hV.eq_or_lt with rfl | hV_pos
    · exact (csInf_le hbdd ⟨1, by simp, rfl⟩).trans (by norm_num; linarith)
    · have hτ : 0 < ε / V := div_pos hε hV_pos
      have hval : (ε / V) * V + (0 : ℝ) ^ 2 / (4 * (ε / V)) = ε := by
        field_simp [hV_pos.ne']; ring
      exact (csInf_le hbdd ⟨ε / V, hτ, rfl⟩).trans_eq hval
  · rcases hV.eq_or_lt with rfl | hV_pos
    · rw [Real.sqrt_zero, mul_zero]
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      rw [zero_add]
      have hτ : 0 < b ^ 2 / (4 * ε) := by positivity
      have hval : (b ^ 2 / (4 * ε)) * 0 + b ^ 2 / (4 * (b ^ 2 / (4 * ε))) = ε := by
        field_simp [hb_pos.ne', hε.ne']; ring
      exact (csInf_le hbdd ⟨b ^ 2 / (4 * ε), hτ, rfl⟩).trans_eq hval
    · have hτ : 0 < b / (2 * Real.sqrt V) := by positivity
      exact (csInf_le hbdd ⟨b / (2 * Real.sqrt V), hτ, rfl⟩).trans_eq
        (mul_sqrt_eq_add_div_of_pos hb_pos hV_pos).symm

end SqrtConjugate

/-! ### Pooled square-root separable partial minimization -/

section PooledSqrtMin

variable {E : Type*}

/-- The pooled square-root separable box-minimization set function:
`S ↦ inf_{Q ∈ ∏_{e ∈ S} [l e, u e]} (∑ e ∈ S, c e (Q e) + B * √(∑ e ∈ S, s e (Q e)))`. -/
noncomputable def pooledSqrtMin (l u : E → ℝ) (c s : E → ℝ → ℝ) (B : ℝ) (S : Finset E) : ℝ :=
  sInf ((fun Q : E → ℝ ↦ ∑ e ∈ S, c e (Q e) + B * Real.sqrt (∑ e ∈ S, s e (Q e))) ''
    Set.pi (S : Set E) (fun e ↦ Set.Icc (l e) (u e)))

/-- Definitional formula for `pooledSqrtMin`. -/
theorem pooledSqrtMin_def (l u : E → ℝ) (c s : E → ℝ → ℝ) (B : ℝ) (S : Finset E) :
    pooledSqrtMin l u c s B S =
      sInf ((fun Q : E → ℝ ↦ ∑ e ∈ S, c e (Q e) + B * Real.sqrt (∑ e ∈ S, s e (Q e))) ''
        Set.pi (S : Set E) (fun e ↦ Set.Icc (l e) (u e))) := rfl

/-- The per-coordinate Lagrangian fiber minimum
`τ ↦ inf_{q ∈ [l e, u e]} (c e q + τ * s e q)` associated with `pooledSqrtMin`. -/
noncomputable def scalarFiberMin (l u : E → ℝ) (c s : E → ℝ → ℝ) (e : E) (τ : ℝ) : ℝ :=
  sInf ((fun q ↦ c e q + τ * s e q) '' Set.Icc (l e) (u e))

/-- Definitional formula for `scalarFiberMin`. -/
theorem scalarFiberMin_def (l u : E → ℝ) (c s : E → ℝ → ℝ) (e : E) (τ : ℝ) :
    scalarFiberMin l u c s e τ =
      sInf ((fun q ↦ c e q + τ * s e q) '' Set.Icc (l e) (u e)) := rfl

/-- On the empty set, `pooledSqrtMin l u c s B ∅ = 0`. -/
@[simp, grind =] theorem pooledSqrtMin_empty (l u : E → ℝ) (c s : E → ℝ → ℝ) (B : ℝ) :
    pooledSqrtMin l u c s B ∅ = 0 := by
  rw [pooledSqrtMin_def]
  have himg : ((fun Q : E → ℝ ↦ ∑ e ∈ (∅ : Finset E), c e (Q e) +
      B * Real.sqrt (∑ e ∈ (∅ : Finset E), s e (Q e))) ''
      Set.pi ((∅ : Finset E) : Set E) (fun e ↦ Set.Icc (l e) (u e))) = {0} := by
    ext y; simp
  rw [himg, csInf_singleton]

private lemma exists_isMinOn_scalarFiber {l u : E → ℝ} {c s : E → ℝ → ℝ} {e : E}
    (hlu : l e ≤ u e) (hc : ContinuousOn (c e) (Set.Icc (l e) (u e)))
    (hs : ContinuousOn (s e) (Set.Icc (l e) (u e))) (τ : ℝ) :
    ∃ qStar ∈ Set.Icc (l e) (u e),
      IsMinOn (fun q ↦ c e q + τ * s e q) (Set.Icc (l e) (u e)) qStar ∧
        scalarFiberMin l u c s e τ = c e qStar + τ * s e qStar := by
  have hne : (Set.Icc (l e) (u e)).Nonempty := Set.nonempty_Icc.mpr hlu
  have hcont : ContinuousOn (fun q ↦ c e q + τ * s e q) (Set.Icc (l e) (u e)) :=
    hc.add (continuousOn_const.mul hs)
  obtain ⟨qStar, hqStar, hmin⟩ := isCompact_Icc.exists_isMinOn hne hcont
  refine ⟨qStar, hqStar, hmin, ?_⟩
  rw [scalarFiberMin_def]
  exact le_antisymm (csInf_le ⟨c e qStar + τ * s e qStar, fun _ ⟨q, hq, hEq⟩ ↦ hEq ▸ hmin hq⟩
      ⟨qStar, hqStar, rfl⟩)
    (le_csInf (hne.image _) fun _ ⟨q, hq, hEq⟩ ↦ hEq ▸ hmin hq)

private lemma scalarFiberMin_le {l u : E → ℝ} {c s : E → ℝ → ℝ} {e : E}
    (hlu : l e ≤ u e) (hc : ContinuousOn (c e) (Set.Icc (l e) (u e)))
    (hs : ContinuousOn (s e) (Set.Icc (l e) (u e))) (τ : ℝ) {q : ℝ}
    (hq : q ∈ Set.Icc (l e) (u e)) :
    scalarFiberMin l u c s e τ ≤ c e q + τ * s e q := by
  obtain ⟨qStar, _, hmin, hEq⟩ := exists_isMinOn_scalarFiber hlu hc hs τ
  rw [hEq]; exact hmin hq

/-- **Monotonicity of `scalarFiberMin` on `[0, ∞)`**: when `l e ≤ u e`, `c e` and `s e` are
continuous on `[l e, u e]`, and `s e ≥ 0` on `[l e, u e]`, `scalarFiberMin l u c s e` is monotone
on `Set.Ici 0`. -/
theorem scalarFiberMin_monotoneOn {l u : E → ℝ} {c s : E → ℝ → ℝ} {e : E}
    (hlu : l e ≤ u e) (hc : ContinuousOn (c e) (Set.Icc (l e) (u e)))
    (hs : ContinuousOn (s e) (Set.Icc (l e) (u e)))
    (hs_nonneg : ∀ q ∈ Set.Icc (l e) (u e), 0 ≤ s e q) :
    MonotoneOn (scalarFiberMin l u c s e) (Set.Ici 0) := by
  intro τ₁ _ τ₂ _ hle
  obtain ⟨q₂, hq₂, _, hEq₂⟩ := exists_isMinOn_scalarFiber hlu hc hs τ₂
  rw [hEq₂]
  exact (scalarFiberMin_le hlu hc hs τ₁ hq₂).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right hle (hs_nonneg q₂ hq₂)))

/-- **Monotonicity of `scalarFiberMin` on `(0, ∞)`**: under the hypotheses of
`scalarFiberMin_monotoneOn`, `scalarFiberMin l u c s e` is monotone on `Set.Ioi 0`. -/
theorem scalarFiberMin_monotoneOn_Ioi {l u : E → ℝ} {c s : E → ℝ → ℝ} {e : E}
    (hlu : l e ≤ u e) (hc : ContinuousOn (c e) (Set.Icc (l e) (u e)))
    (hs : ContinuousOn (s e) (Set.Icc (l e) (u e)))
    (hs_nonneg : ∀ q ∈ Set.Icc (l e) (u e), 0 ≤ s e q) :
    MonotoneOn (scalarFiberMin l u c s e) (Set.Ioi 0) :=
  (scalarFiberMin_monotoneOn hlu hc hs hs_nonneg).mono Set.Ioi_subset_Ici_self

/-- **Concavity of `scalarFiberMin` on `[0, ∞)`**: as a pointwise infimum of affine functions in
`τ`, `scalarFiberMin l u c s e` is concave on `Set.Ici 0`. -/
theorem scalarFiberMin_concaveOn {l u : E → ℝ} {c s : E → ℝ → ℝ} {e : E}
    (hlu : l e ≤ u e) (hc : ContinuousOn (c e) (Set.Icc (l e) (u e)))
    (hs : ContinuousOn (s e) (Set.Icc (l e) (u e))) :
    ConcaveOn ℝ (Set.Ici 0) (scalarFiberMin l u c s e) := by
  refine ⟨convex_Ici 0, fun τ₁ _ τ₂ _ a b ha hb hab ↦ ?_⟩
  obtain ⟨qStar, hqStar, _, hEq⟩ := exists_isMinOn_scalarFiber hlu hc hs (a • τ₁ + b • τ₂)
  rw [hEq]
  have h1 := scalarFiberMin_le hlu hc hs τ₁ hqStar
  have h2 := scalarFiberMin_le hlu hc hs τ₂ hqStar
  simp only [smul_eq_mul] at hEq ⊢
  calc
    a * scalarFiberMin l u c s e τ₁ + b * scalarFiberMin l u c s e τ₂
        ≤ a * (c e qStar + τ₁ * s e qStar) + b * (c e qStar + τ₂ * s e qStar) :=
      add_le_add (mul_le_mul_of_nonneg_left h1 ha) (mul_le_mul_of_nonneg_left h2 hb)
    _ = (a + b) * c e qStar + (a * τ₁ + b * τ₂) * s e qStar := by ring
    _ = c e qStar + (a * τ₁ + b * τ₂) * s e qStar := by rw [hab, one_mul]

/-- **Concavity of `scalarFiberMin` on `(0, ∞)`**: `scalarFiberMin l u c s e` is concave on
`Set.Ioi 0`. -/
theorem scalarFiberMin_concaveOn_Ioi {l u : E → ℝ} {c s : E → ℝ → ℝ} {e : E}
    (hlu : l e ≤ u e) (hc : ContinuousOn (c e) (Set.Icc (l e) (u e)))
    (hs : ContinuousOn (s e) (Set.Icc (l e) (u e))) :
    ConcaveOn ℝ (Set.Ioi 0) (scalarFiberMin l u c s e) :=
  (scalarFiberMin_concaveOn hlu hc hs).subset Set.Ioi_subset_Ici_self (convex_Ioi 0)

/-- **Compactness Attainment for `pooledSqrtMin`**: when `l e ≤ u e` and `c e`, `s e` are
continuous on `[l e, u e]` for every `e ∈ S`, the pooled square-root objective attains its minimum
over `Set.pi (S : Set E) (fun e ↦ Set.Icc (l e) (u e))` at some `QStar`. -/
theorem exists_isMinOn_pooledSqrtMin {l u : E → ℝ} {c s : E → ℝ → ℝ} (B : ℝ) (S : Finset E)
    (hlu : ∀ e ∈ S, l e ≤ u e)
    (hc : ∀ e ∈ S, ContinuousOn (c e) (Set.Icc (l e) (u e)))
    (hs : ∀ e ∈ S, ContinuousOn (s e) (Set.Icc (l e) (u e))) :
    ∃ QStar ∈ Set.pi (S : Set E) (fun e ↦ Set.Icc (l e) (u e)),
      IsMinOn (fun Q : E → ℝ ↦ ∑ e ∈ S, c e (Q e) + B * Real.sqrt (∑ e ∈ S, s e (Q e)))
        (Set.pi (S : Set E) (fun e ↦ Set.Icc (l e) (u e))) QStar ∧
      pooledSqrtMin l u c s B S =
        ∑ e ∈ S, c e (QStar e) + B * Real.sqrt (∑ e ∈ S, s e (QStar e)) := by
  classical
  let K : Set (E → ℝ) := Set.pi Set.univ fun e ↦ if e ∈ S then Set.Icc (l e) (u e) else {0}
  have hK_compact : IsCompact K := isCompact_univ_pi fun e ↦ by
    by_cases he : e ∈ S
    · simp [he, isCompact_Icc]
    · simp [he]
  have hK_nonempty : K.Nonempty := ⟨fun e ↦ if e ∈ S then l e else 0, fun e _ ↦ by
    by_cases he : e ∈ S
    · simp [he, hlu e he]
    · simp [he]⟩
  have hK_sub : K ⊆ Set.pi (S : Set E) (fun e ↦ Set.Icc (l e) (u e)) := fun Q hQ e he ↦ by
    have hQe := hQ e (Set.mem_univ e)
    rw [Finset.mem_coe] at he
    simpa [he] using hQe
  let obj : (E → ℝ) → ℝ := fun Q ↦ ∑ e ∈ S, c e (Q e) + B * Real.sqrt (∑ e ∈ S, s e (Q e))
  have hcont : ContinuousOn obj K := by
    have hc_sum : ContinuousOn (fun Q : E → ℝ ↦ ∑ e ∈ S, c e (Q e)) K :=
      continuousOn_finsetSum S fun e he ↦
        (hc e he).comp (continuous_apply e).continuousOn fun Q hQ ↦ hK_sub hQ e he
    have hs_sum : ContinuousOn (fun Q : E → ℝ ↦ ∑ e ∈ S, s e (Q e)) K :=
      continuousOn_finsetSum S fun e he ↦
        (hs e he).comp (continuous_apply e).continuousOn fun Q hQ ↦ hK_sub hQ e he
    exact hc_sum.add (continuousOn_const.mul (Real.continuous_sqrt.comp_continuousOn hs_sum))
  obtain ⟨QStar, hQStarK, hminK⟩ := hK_compact.exists_isMinOn hK_nonempty hcont
  have hQStar : QStar ∈ Set.pi (S : Set E) (fun e ↦ Set.Icc (l e) (u e)) := hK_sub hQStarK
  have hmin : IsMinOn obj (Set.pi (S : Set E) (fun e ↦ Set.Icc (l e) (u e))) QStar := by
    intro Q hQ
    let Q' : E → ℝ := fun e ↦ if e ∈ S then Q e else 0
    have hQ'K : Q' ∈ K := fun e _ ↦ by
      by_cases he : e ∈ S
      · simpa [Q', he] using hQ e he
      · simp [Q', he]
    have hEq : obj Q' = obj Q := by
      dsimp only [obj]
      congr 1
      · exact Finset.sum_congr rfl fun e he ↦ by simp [Q', he]
      · congr 2
        exact Finset.sum_congr rfl fun e he ↦ by simp [Q', he]
    exact (hminK hQ'K).trans_eq hEq
  refine ⟨QStar, hQStar, hmin, ?_⟩
  rw [pooledSqrtMin_def]
  exact le_antisymm
    (csInf_le ⟨obj QStar, fun _ ⟨Q, hQ, hEq⟩ ↦ hEq ▸ hmin hQ⟩ ⟨QStar, hQStar, rfl⟩)
    (le_csInf ((Set.Nonempty.image obj ⟨QStar, hQStar⟩)) fun _ ⟨Q, hQ, hEq⟩ ↦ hEq ▸ hmin hQ)

private lemma bddBelow_scalarFiber_sum {l u : E → ℝ} {c s : E → ℝ → ℝ} {B : ℝ}
    (hlu : ∀ e, l e ≤ u e)
    (hc : ∀ e, ContinuousOn (c e) (Set.Icc (l e) (u e)))
    (hs : ∀ e, ContinuousOn (s e) (Set.Icc (l e) (u e)))
    (hs_nonneg : ∀ e, ∀ q ∈ Set.Icc (l e) (u e), 0 ≤ s e q) (S : Finset E) :
    ∀ τ ∈ Set.Ioi (0 : ℝ),
      pooledSqrtMin l u c s B S ≤
        ∑ e ∈ S, scalarFiberMin l u c s e τ + B ^ 2 / (4 * τ) := by
  classical
  obtain ⟨QStar, _, hminQ, hEqQ⟩ := exists_isMinOn_pooledSqrtMin B S
    (fun e _ ↦ hlu e) (fun e _ ↦ hc e) (fun e _ ↦ hs e)
  intro τ hτ
  choose qf hqf_mem _ hqf_eq using fun e ↦ exists_isMinOn_scalarFiber (hlu e) (hc e) (hs e) τ
  have hqf_pi : qf ∈ Set.pi (S : Set E) (fun e ↦ Set.Icc (l e) (u e)) := fun e _ ↦ hqf_mem e
  have hV : 0 ≤ ∑ e ∈ S, s e (qf e) := Finset.sum_nonneg fun e _ ↦ hs_nonneg e _ (hqf_mem e)
  have h1 : pooledSqrtMin l u c s B S ≤
      ∑ e ∈ S, c e (qf e) + B * Real.sqrt (∑ e ∈ S, s e (qf e)) := by
    rw [hEqQ]; exact hminQ hqf_pi
  have h2 : B * Real.sqrt (∑ e ∈ S, s e (qf e)) ≤
      τ * ∑ e ∈ S, s e (qf e) + B ^ 2 / (4 * τ) := mul_sqrt_le_add_div hV hτ
  have h3 : ∑ e ∈ S, scalarFiberMin l u c s e τ =
      ∑ e ∈ S, c e (qf e) + τ * ∑ e ∈ S, s e (qf e) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun e _ ↦ hqf_eq e
  linarith

/-- **Variational Representation of `pooledSqrtMin`**: under `0 ≤ B`, `l e ≤ u e`, continuity of
`c e` and `s e` on `[l e, u e]`, and `0 ≤ s e` on `[l e, u e]`, `pooledSqrtMin l u c s B S` equals
the Topkis scalar partial minimum of `scalarFiberMin l u c s` with coupling `τ ↦ B ^ 2 / (4 * τ)`
over `Set.Ioi 0`. -/
theorem pooledSqrtMin_eq_scalarPartialMin {l u : E → ℝ} {c s : E → ℝ → ℝ} {B : ℝ}
    (hB : 0 ≤ B) (hlu : ∀ e, l e ≤ u e)
    (hc : ∀ e, ContinuousOn (c e) (Set.Icc (l e) (u e)))
    (hs : ∀ e, ContinuousOn (s e) (Set.Icc (l e) (u e)))
    (hs_nonneg : ∀ e, ∀ q ∈ Set.Icc (l e) (u e), 0 ≤ s e q) (S : Finset E) :
    pooledSqrtMin l u c s B S =
      scalarPartialMin (Set.Ioi 0) (scalarFiberMin l u c s) (fun τ ↦ B ^ 2 / (4 * τ)) S := by
  classical
  obtain ⟨QStar, hQStar, _, hEqQ⟩ := exists_isMinOn_pooledSqrtMin B S
    (fun e _ ↦ hlu e) (fun e _ ↦ hc e) (fun e _ ↦ hs e)
  have hne : (Set.Ioi (0 : ℝ)).Nonempty := ⟨1, by simp⟩
  have hlb := bddBelow_scalarFiber_sum (B := B) hlu hc hs hs_nonneg S
  have hbdd_scalar :
      BddBelow ((fun τ : ℝ ↦ ∑ e ∈ S, scalarFiberMin l u c s e τ + B ^ 2 / (4 * τ)) ''
        Set.Ioi 0) := ⟨pooledSqrtMin l u c s B S, fun _ ⟨τ, hτ, hEq⟩ ↦ hEq ▸ hlb τ hτ⟩
  refine le_antisymm (le_scalarPartialMin hne hlb) ?_
  have hVStar : 0 ≤ ∑ e ∈ S, s e (QStar e) :=
    Finset.sum_nonneg fun e he ↦ hs_nonneg e _ (hQStar e he)
  rw [hEqQ, mul_sqrt_eq_sInf hB hVStar]
  rw [← sub_le_iff_le_add']
  refine le_csInf (hne.image _) fun _ ⟨τ, hτ, hEq⟩ ↦ ?_
  dsimp only at hEq
  rw [← hEq, sub_le_iff_le_add']
  have h1 : scalarPartialMin (Set.Ioi 0) (scalarFiberMin l u c s)
      (fun τ ↦ B ^ 2 / (4 * τ)) S ≤
      ∑ e ∈ S, scalarFiberMin l u c s e τ + B ^ 2 / (4 * τ) :=
    scalarPartialMin_le hbdd_scalar hτ
  have h2 : ∑ e ∈ S, scalarFiberMin l u c s e τ ≤
      ∑ e ∈ S, (c e (QStar e) + τ * s e (QStar e)) :=
    Finset.sum_le_sum fun e he ↦ scalarFiberMin_le (hlu e) (hc e) (hs e) τ (hQStar e he)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at h2
  linarith

/-- **Submodularity of Pooled Square-Root Separable Box Minimization**: when `0 ≤ B`, `l e ≤ u e`,
`c e` and `s e` are continuous on `[l e, u e]`, and `0 ≤ s e` on `[l e, u e]`, `pooledSqrtMin` is
submodular on `Finset E`. -/
theorem isSubmodular_pooledSqrtMin [DecidableEq E] {l u : E → ℝ} {c s : E → ℝ → ℝ} {B : ℝ}
    (hB : 0 ≤ B) (hlu : ∀ e, l e ≤ u e)
    (hc : ∀ e, ContinuousOn (c e) (Set.Icc (l e) (u e)))
    (hs : ∀ e, ContinuousOn (s e) (Set.Icc (l e) (u e)))
    (hs_nonneg : ∀ e, ∀ q ∈ Set.Icc (l e) (u e), 0 ≤ s e q) :
    TauCeti.IsSubmodular (pooledSqrtMin l u c s B) := by
  have hEq : pooledSqrtMin l u c s B =
      scalarPartialMin (Set.Ioi 0) (scalarFiberMin l u c s) (fun τ ↦ B ^ 2 / (4 * τ)) :=
    funext fun S ↦ pooledSqrtMin_eq_scalarPartialMin hB hlu hc hs hs_nonneg S
  rw [hEq]
  have hne : (Set.Ioi (0 : ℝ)).Nonempty := ⟨1, by simp⟩
  have hmono : ∀ e, MonotoneOn (scalarFiberMin l u c s e) (Set.Ioi 0) := fun e ↦
    scalarFiberMin_monotoneOn_Ioi (hlu e) (hc e) (hs e) (hs_nonneg e)
  have hbdd : ∀ S : Finset E,
      BddBelow ((fun τ : ℝ ↦ ∑ e ∈ S, scalarFiberMin l u c s e τ + B ^ 2 / (4 * τ)) ''
        Set.Ioi 0) := fun S ↦
    ⟨pooledSqrtMin l u c s B S,
      fun _ ⟨τ, hτ, hEqτ⟩ ↦ hEqτ ▸ bddBelow_scalarFiber_sum (B := B) hlu hc hs hs_nonneg S τ hτ⟩
  exact isSubmodular_scalarPartialMin hne hmono hbdd

/-- **Monotonicity of `pooledSqrtMin`**: when `0 ≤ B`, `l e ≤ u e`, `c e` and `s e` are continuous
and nonnegative on `[l e, u e]`, `pooledSqrtMin l u c s B` is monotone with respect to subset
inclusion. -/
theorem monotone_pooledSqrtMin {l u : E → ℝ} {c s : E → ℝ → ℝ} {B : ℝ}
    (hB : 0 ≤ B) (hlu : ∀ e, l e ≤ u e)
    (hc : ∀ e, ContinuousOn (c e) (Set.Icc (l e) (u e)))
    (hs : ∀ e, ContinuousOn (s e) (Set.Icc (l e) (u e)))
    (hc_nonneg : ∀ e, ∀ q ∈ Set.Icc (l e) (u e), 0 ≤ c e q)
    (hs_nonneg : ∀ e, ∀ q ∈ Set.Icc (l e) (u e), 0 ≤ s e q) :
    Monotone (pooledSqrtMin l u c s B) := by
  intro S T hST
  obtain ⟨QT, hQT, _, hEqT⟩ := exists_isMinOn_pooledSqrtMin B T
    (fun e _ ↦ hlu e) (fun e _ ↦ hc e) (fun e _ ↦ hs e)
  obtain ⟨QS, _, hminS, hEqS⟩ := exists_isMinOn_pooledSqrtMin B S
    (fun e _ ↦ hlu e) (fun e _ ↦ hc e) (fun e _ ↦ hs e)
  have hQT_S : QT ∈ Set.pi (S : Set E) (fun e ↦ Set.Icc (l e) (u e)) := fun e he ↦ hQT e (hST he)
  have h1 : pooledSqrtMin l u c s B S ≤
      ∑ e ∈ S, c e (QT e) + B * Real.sqrt (∑ e ∈ S, s e (QT e)) := by
    rw [hEqS]; exact hminS hQT_S
  have hc_le : ∑ e ∈ S, c e (QT e) ≤ ∑ e ∈ T, c e (QT e) :=
    Finset.sum_le_sum_of_subset_of_nonneg hST fun e he _ ↦ hc_nonneg e _ (hQT e he)
  have hs_le : ∑ e ∈ S, s e (QT e) ≤ ∑ e ∈ T, s e (QT e) :=
    Finset.sum_le_sum_of_subset_of_nonneg hST fun e he _ ↦ hs_nonneg e _ (hQT e he)
  have h2 : ∑ e ∈ S, c e (QT e) + B * Real.sqrt (∑ e ∈ S, s e (QT e)) ≤
      ∑ e ∈ T, c e (QT e) + B * Real.sqrt (∑ e ∈ T, s e (QT e)) :=
    add_le_add hc_le (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hs_le) hB)
  rw [hEqT]
  exact h1.trans h2

/-- **Polymatroidity of `pooledSqrtMin`**: under `0 ≤ B`, `l e ≤ u e`, and continuous nonnegative
`c e` and `s e` on `[l e, u e]`, `pooledSqrtMin l u c s B` is a polymatroid rank function. -/
theorem isPolymatroidFn_pooledSqrtMin [DecidableEq E] {l u : E → ℝ} {c s : E → ℝ → ℝ} {B : ℝ}
    (hB : 0 ≤ B) (hlu : ∀ e, l e ≤ u e)
    (hc : ∀ e, ContinuousOn (c e) (Set.Icc (l e) (u e)))
    (hs : ∀ e, ContinuousOn (s e) (Set.Icc (l e) (u e)))
    (hc_nonneg : ∀ e, ∀ q ∈ Set.Icc (l e) (u e), 0 ≤ c e q)
    (hs_nonneg : ∀ e, ∀ q ∈ Set.Icc (l e) (u e), 0 ≤ s e q) :
    IsPolymatroidFn (pooledSqrtMin l u c s B) :=
  ⟨pooledSqrtMin_empty l u c s B,
    monotone_pooledSqrtMin hB hlu hc hs hc_nonneg hs_nonneg,
    isSubmodular_pooledSqrtMin hB hlu hc hs hs_nonneg⟩

end PooledSqrtMin

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

/-- Explicit strictly submodular pooled square-root set function on `Fin 2` over the nontrivial box
`[1, 2]` with `c e q = q`, `s e q = q`, and `B = 1`. -/
noncomputable def pooledSqrtWitnessFinTwo : Finset (Fin 2) → ℝ :=
  pooledSqrtMin (fun _ ↦ 1) (fun _ ↦ 2) (fun _ q ↦ q) (fun _ q ↦ q) 1

/-- Definitional formula for `pooledSqrtWitnessFinTwo`. -/
theorem pooledSqrtWitnessFinTwo_def :
    pooledSqrtWitnessFinTwo =
      pooledSqrtMin (fun _ : Fin 2 ↦ 1) (fun _ ↦ 2) (fun _ q ↦ q) (fun _ q ↦ q) 1 := rfl

/-- `pooledSqrtWitnessFinTwo` is a polymatroid rank function on `Finset (Fin 2)`. -/
theorem isPolymatroidFn_pooledSqrtWitnessFinTwo : IsPolymatroidFn pooledSqrtWitnessFinTwo :=
  isPolymatroidFn_pooledSqrtMin (by norm_num) (fun _ ↦ by norm_num)
    (fun _ ↦ continuousOn_id) (fun _ ↦ continuousOn_id)
    (fun _ q hq ↦ by linarith [hq.1]) (fun _ q hq ↦ by linarith [hq.1])

/-- `pooledSqrtWitnessFinTwo` is strictly submodular at `{0}` and `{1}`:
`F {0, 1} < F {0} + F {1}`. -/
theorem strict_submodular_pooledSqrtWitnessFinTwo :
    pooledSqrtWitnessFinTwo ({0, 1} : Finset (Fin 2)) <
      pooledSqrtWitnessFinTwo {0} + pooledSqrtWitnessFinTwo {1} := by
  let l : Fin 2 → ℝ := fun _ ↦ 1
  let u : Fin 2 → ℝ := fun _ ↦ 2
  let c : Fin 2 → ℝ → ℝ := fun _ q ↦ q
  let s : Fin 2 → ℝ → ℝ := fun _ q ↦ q
  let B : ℝ := 1
  have h0_ge : 2 ≤ pooledSqrtMin l u c s B {0} := by
    rw [pooledSqrtMin_def]
    have hne : ((fun Q : Fin 2 → ℝ ↦ ∑ e ∈ ({0} : Finset (Fin 2)), c e (Q e) +
        B * Real.sqrt (∑ e ∈ ({0} : Finset (Fin 2)), s e (Q e))) ''
        Set.pi (({0} : Finset (Fin 2)) : Set (Fin 2)) (fun e ↦ Set.Icc (l e) (u e))).Nonempty :=
      Set.Nonempty.image _ ⟨fun _ ↦ 1, fun _ _ ↦ by simp [l, u]⟩
    refine le_csInf hne ?_
    rintro _ ⟨Q, hQ, rfl⟩
    have hQ0 : 1 ≤ Q 0 := (hQ 0 (by simp)).1
    have hsq : 1 ≤ Real.sqrt (Q 0) := by
      simpa [Real.sqrt_one] using Real.sqrt_le_sqrt hQ0
    simp only [Finset.sum_singleton, c, s, B, one_mul]
    linarith
  have h1_ge : 2 ≤ pooledSqrtMin l u c s B {1} := by
    rw [pooledSqrtMin_def]
    have hne : ((fun Q : Fin 2 → ℝ ↦ ∑ e ∈ ({1} : Finset (Fin 2)), c e (Q e) +
        B * Real.sqrt (∑ e ∈ ({1} : Finset (Fin 2)), s e (Q e))) ''
        Set.pi (({1} : Finset (Fin 2)) : Set (Fin 2)) (fun e ↦ Set.Icc (l e) (u e))).Nonempty :=
      Set.Nonempty.image _ ⟨fun _ ↦ 1, fun _ _ ↦ by simp [l, u]⟩
    refine le_csInf hne ?_
    rintro _ ⟨Q, hQ, rfl⟩
    have hQ1 : 1 ≤ Q 1 := (hQ 1 (by simp)).1
    have hsq : 1 ≤ Real.sqrt (Q 1) := by
      simpa [Real.sqrt_one] using Real.sqrt_le_sqrt hQ1
    simp only [Finset.sum_singleton, c, s, B, one_mul]
    linarith
  have h01_le : pooledSqrtMin l u c s B ({0, 1} : Finset (Fin 2)) ≤ 2 + Real.sqrt 2 := by
    obtain ⟨QStar, _, hmin, hEq⟩ :=
      exists_isMinOn_pooledSqrtMin (l := l) (u := u) (c := c) (s := s) B
        ({0, 1} : Finset (Fin 2)) (fun _ _ ↦ by norm_num)
        (fun _ _ ↦ continuousOn_id) (fun _ _ ↦ continuousOn_id)
    rw [hEq]
    have hmem : (fun _ : Fin 2 ↦ (1 : ℝ)) ∈
        Set.pi (({0, 1} : Finset (Fin 2)) : Set (Fin 2)) (fun e ↦ Set.Icc (l e) (u e)) :=
      fun _ _ ↦ by simp [l, u]
    have hle := hmin hmem
    dsimp only [c, s, B] at hle
    have hval : ∑ e ∈ ({0, 1} : Finset (Fin 2)), (1 : ℝ) +
        1 * Real.sqrt (∑ e ∈ ({0, 1} : Finset (Fin 2)), (1 : ℝ)) = 2 + Real.sqrt 2 := by
      norm_num
    exact hle.trans_eq hval
  have hsqrt2 : Real.sqrt 2 < 2 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  rw [pooledSqrtWitnessFinTwo_def]
  linarith

/-- **Positive Non-Vacuity Witness (Strict Submodularity)**: on `Fin 2` with nontrivial box
`[1, 2]`, `c e q = q`, `s e q = q`, and `B = 1 > 0`, `pooledSqrtMin` is a polymatroid rank
function satisfying strict submodularity `F {0, 1} < F {0} + F {1}`. -/
theorem exists_strict_submodular_pooledSqrtMin :
    ∃ (l u : Fin 2 → ℝ) (c s : Fin 2 → ℝ → ℝ) (B : ℝ),
      0 < B ∧ (∀ e, l e < u e) ∧
      IsPolymatroidFn (pooledSqrtMin l u c s B) ∧
      pooledSqrtMin l u c s B ({0, 1} : Finset (Fin 2)) <
        pooledSqrtMin l u c s B {0} + pooledSqrtMin l u c s B {1} :=
  ⟨fun _ ↦ 1, fun _ ↦ 2, fun _ q ↦ q, fun _ q ↦ q, 1, by norm_num, fun _ ↦ by norm_num,
    isPolymatroidFn_pooledSqrtWitnessFinTwo, strict_submodular_pooledSqrtWitnessFinTwo⟩

/-- Opposite-monotonicity fiber family `χ 0 τ = τ`, `χ 1 τ = -τ` on `Fin 2`. -/
def nonmonotoneFiberFinTwo (e : Fin 2) (τ : ℝ) : ℝ := if e = 0 then τ else -τ

/-- Definitional formula for `nonmonotoneFiberFinTwo`. -/
theorem nonmonotoneFiberFinTwo_def (e : Fin 2) (τ : ℝ) :
    nonmonotoneFiberFinTwo e τ = if e = 0 then τ else -τ := rfl

/-- Pointwise evaluation of `nonmonotoneFiberFinTwo`. -/
@[simp, grind =] theorem nonmonotoneFiberFinTwo_apply (e : Fin 2) (τ : ℝ) :
    nonmonotoneFiberFinTwo e τ = if e = 0 then τ else -τ := rfl

/-- **Sharpness Counterexample (Monotonicity Necessity)**: on `Fin 2` with `D = {0, 1} ⊆ ℝ`,
`χ 0 τ = τ`, `χ 1 τ = -τ`, and `ψ τ = 0`, all finite-subset objectives are bounded below on
nonempty `D`, yet `scalarPartialMin {0, 1} nonmonotoneFiberFinTwo (fun _ ↦ 0)` is not submodular
(`F {0, 1} + F ∅ = 0 > -1 = F {0} + F {1}`). -/
theorem not_isSubmodular_scalarPartialMin_nonmonotoneFiberFinTwo :
    ¬ TauCeti.IsSubmodular
      (scalarPartialMin ({0, 1} : Set ℝ) nonmonotoneFiberFinTwo (fun _ ↦ 0)) := by
  let D : Set ℝ := {0, 1}
  let ψ : ℝ → ℝ := fun _ ↦ 0
  have hD : D.Nonempty := ⟨0, Or.inl rfl⟩
  have hbdd : ∀ S : Finset (Fin 2),
      BddBelow ((fun τ ↦ ∑ e ∈ S, nonmonotoneFiberFinTwo e τ + ψ τ) '' D) := fun S ↦
    ((Set.finite_singleton (1 : ℝ)).insert 0).image _ |>.bddBelow
  intro hsub
  have hineq := hsub.apply ({0} : Finset (Fin 2)) {1}
  have hU : ({0} : Finset (Fin 2)) ⊔ {1} = {0, 1} := rfl
  have hI : ({0} : Finset (Fin 2)) ⊓ {1} = ∅ := by decide
  rw [hU, hI] at hineq
  have hF01 : 0 ≤ scalarPartialMin D nonmonotoneFiberFinTwo ψ {0, 1} := by
    refine le_scalarPartialMin hD fun τ _ ↦ ?_
    have h01 : ∑ e ∈ ({0, 1} : Finset (Fin 2)), nonmonotoneFiberFinTwo e τ + ψ τ = 0 := by
      simp [ψ]
    linarith
  have hFemp : 0 ≤ scalarPartialMin D nonmonotoneFiberFinTwo ψ ∅ := by
    refine le_scalarPartialMin hD fun τ _ ↦ ?_
    simp [ψ]
  have hF0 : scalarPartialMin D nonmonotoneFiberFinTwo ψ {0} ≤ 0 := by
    have h := scalarPartialMin_le (hbdd {0}) (Or.inl rfl : (0 : ℝ) ∈ D)
    simpa [ψ] using h
  have hF1 : scalarPartialMin D nonmonotoneFiberFinTwo ψ {1} ≤ -1 := by
    have h := scalarPartialMin_le (hbdd {1}) (Or.inr rfl : (1 : ℝ) ∈ D)
    simpa [ψ] using h
  linarith

/-- **Sharpness Witness (Monotonicity Necessity)**: dropping monotonicity of `χ` breaks
submodularity of `scalarPartialMin`. -/
theorem exists_not_isSubmodular_scalarPartialMin_of_nonmonotone :
    ∃ (D : Set ℝ) (χ : Fin 2 → ℝ → ℝ) (ψ : ℝ → ℝ),
      D.Nonempty ∧
      (∀ S : Finset (Fin 2), BddBelow ((fun τ ↦ ∑ e ∈ S, χ e τ + ψ τ) '' D)) ∧
      ¬ TauCeti.IsSubmodular (scalarPartialMin D χ ψ) :=
  ⟨{0, 1}, nonmonotoneFiberFinTwo, fun _ ↦ 0, ⟨0, Or.inl rfl⟩,
    fun _ ↦ ((Set.finite_singleton (1 : ℝ)).insert 0).image _ |>.bddBelow,
    not_isSubmodular_scalarPartialMin_nonmonotoneFiberFinTwo⟩

end Witnesses

end
