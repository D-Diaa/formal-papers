/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Viscosity.Semijet
public import PaperLib.Optimization.Control.HybridControl.Cost

import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.Gradient

/-!
# Hybrid Optimal Control Value Function, Dynamic Programming, and Bellman QVI

Value function, nonlocal intervention operator, Bellman Hamiltonian, dynamic programming
principle (DPP), uniform continuity on empty targets, and quasi-variational inequality (QVI)
viscosity solution theorems for deterministic continuous-time hybrid optimal control.

## Main declarations

* **Value function & operators** (`namespace PaperLib.Dynamics`): `interventionOp`, `bellmanHam`,
  `hybridPayoffSet`, `hybridValue`, `hybridValue_nonneg`, `hybridValue_le_div`,
  `hybridValue_eq_zero_of_mem`, `hybridValue_le_add_of_mem`, `hybridValue_le_intervention`.
* **Trajectory bounds & DPP** (`namespace PaperLib.Dynamics`): `norm_flowSegment_sub_init_le`,
  `norm_hybridTrajFrom_sub_init_le`, `hybridValue_dpp_le`, `hybridValue_dpp_ge`,
  `hybridValue_dpp`, `uniformContinuous_hybridValue`.
* **QVI viscosity solutions** (`namespace PaperLib.Dynamics`): `IsQVISubsol`, `IsQVISupersol`,
  `IsQVISol`, `isQVISubsol_hybridValue`, `isQVISupersol_hybridValue`, `isQVISol_hybridValue`.
-/

public section

open Filter InnerProductSpace MeasureTheory Metric Set TauCeti.PDE
open scoped Gradient Topology

namespace PaperLib.Dynamics

/-! ### Intervention operator, Bellman Hamiltonian, and hybrid value function -/

section InterventionDefs

variable {E Q : Type*}

/-- Nonlocal intervention (impulse/switching) operator
`M v(q, x) = inf_{q' ∈ P q} (C x q q' + v q' x)`, guarded to `v q x + 1` when `P q = ∅`. -/
noncomputable def interventionOp (P : Q → Set Q) (C : E → Q → Q → ℝ) (v : Q → E → ℝ)
    (q : Q) (x : E) : ℝ :=
  let _ := Classical.propDecidable
  if (P q).Nonempty then sInf ((fun q' ↦ C x q q' + v q' x) '' P q) else v q x + 1

/-- Definitional unfolding of `PaperLib.Dynamics.interventionOp`. -/
theorem interventionOp_def (P : Q → Set Q) (C : E → Q → Q → ℝ) (v : Q → E → ℝ) (q : Q) (x : E) :
    interventionOp P C v q x =
      let _ := Classical.propDecidable
      if (P q).Nonempty then sInf ((fun q' ↦ C x q q' + v q' x) '' P q) else v q x + 1 := by
  rw [interventionOp]

@[simp, grind =]
theorem interventionOp_eq_add_one_of_empty {P : Q → Set Q} {C : E → Q → Q → ℝ} {v : Q → E → ℝ}
    {q : Q} (hq : P q = ∅) (x : E) : interventionOp P C v q x = v q x + 1 := by
  classical
  rw [interventionOp_def]; simp [hq]

/-- Upper bound `interventionOp P C v q x ≤ C x q q' + v q' x` for any `q' ∈ P q` when the
switching targets are bounded below. -/
theorem interventionOp_le_add {P : Q → Set Q} {C : E → Q → Q → ℝ} {v : Q → E → ℝ} {q q' : Q}
    {x : E} (hq' : q' ∈ P q) (hbdd : BddBelow ((fun r ↦ C x q r + v r x) '' P q)) :
    interventionOp P C v q x ≤ C x q q' + v q' x := by
  classical
  rw [interventionOp_def]
  have hne : (P q).Nonempty := ⟨q', hq'⟩
  simp only [hne, ↓reduceIte]; exact csInf_le hbdd ⟨q', hq', rfl⟩

/-- Lower-bound characterization of `interventionOp` when `P q` is nonempty and bounded below. -/
theorem le_interventionOp_iff {P : Q → Set Q} {C : E → Q → Q → ℝ} {v : Q → E → ℝ} {q : Q}
    {x : E} {r : ℝ} (hne : (P q).Nonempty)
    (hbdd : BddBelow ((fun q' ↦ C x q q' + v q' x) '' P q)) :
    r ≤ interventionOp P C v q x ↔ ∀ q' ∈ P q, r ≤ C x q q' + v q' x := by
  classical
  rw [interventionOp_def]; rcases hne with ⟨q₀, hq₀⟩
  have hne' : (P q).Nonempty := ⟨q₀, hq₀⟩
  simp only [hne', ↓reduceIte, le_csInf_iff hbdd ⟨_, q₀, hq₀, rfl⟩]
  exact ⟨fun h q' hq' ↦ h _ ⟨q', hq', rfl⟩, fun h _ ⟨q', hq', heq⟩ ↦ heq ▸ h q' hq'⟩

/-- For finite `Q`, if `interventionOp P C v q x ≤ v q x`, then `P q` is nonempty and attains
some `q' ∈ P q` with `C x q q' + v q' x ≤ v q x`. -/
theorem exists_mem_le_of_interventionOp_le [Finite Q] {P : Q → Set Q} {C : E → Q → Q → ℝ}
    {v : Q → E → ℝ} {q : Q} {x : E} (hle : interventionOp P C v q x ≤ v q x) :
    ∃ q' ∈ P q, C x q q' + v q' x ≤ v q x := by
  classical
  rw [interventionOp_def] at hle
  by_cases hne : (P q).Nonempty
  · simp only [hne, ↓reduceIte] at hle
    have hfin : (P q).Finite := Set.toFinite (P q)
    obtain ⟨q', hq'_mem, hq'_min⟩ := hfin.toFinset.exists_min_image (fun r ↦ C x q r + v r x)
      (by simpa [Set.Finite.coe_toFinset] using hne)
    have hq'_P : q' ∈ P q := (Set.Finite.mem_toFinset hfin).mp hq'_mem
    have hle' : C x q q' + v q' x ≤ sInf ((fun r ↦ C x q r + v r x) '' P q) := by
      refine le_csInf ⟨_, q', hq'_P, rfl⟩ ?_
      rintro _ ⟨r, hr, rfl⟩; exact hq'_min r ((Set.Finite.mem_toFinset hfin).mpr hr)
    exact ⟨q', hq'_P, hle'.trans hle⟩
  · simp only [hne, ↓reduceIte] at hle; linarith

end InterventionDefs

section HamiltonianDefs

variable {E A Q : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Bellman Hamiltonian `H(q, x, p) = sup_{a ∈ U} (-⟪p, f x a q⟫_ℝ - ℓ x)` for minimization. -/
noncomputable def bellmanHam (f : E → A → Q → E) (U : Set A) (ℓ : E → ℝ) (q : Q)
    (x p : E) : ℝ :=
  sSup ((fun a ↦ -⟪p, f x a q⟫_ℝ - ℓ x) '' U)

/-- Definitional unfolding of `PaperLib.Dynamics.bellmanHam`. -/
theorem bellmanHam_def (f : E → A → Q → E) (U : Set A) (ℓ : E → ℝ) (q : Q) (x p : E) :
    bellmanHam f U ℓ q x p = sSup ((fun a ↦ -⟪p, f x a q⟫_ℝ - ℓ x) '' U) := by rw [bellmanHam]

/-- Upper bound `-⟪p, f x a q⟫_ℝ - ℓ x ≤ bellmanHam f U ℓ q x p` for `a ∈ U` when bounded. -/
theorem le_bellmanHam_of_mem {f : E → A → Q → E} {U : Set A} {ℓ : E → ℝ} {M_f : ℝ}
    (hf_bound : ∀ x a q, ‖f x a q‖ ≤ M_f) {q : Q} {x p : E} {a : A} (ha : a ∈ U) :
    -⟪p, f x a q⟫_ℝ - ℓ x ≤ bellmanHam f U ℓ q x p := by
  rw [bellmanHam_def]; refine le_csSup ⟨‖p‖ * M_f - ℓ x, ?_⟩ ⟨a, ha, rfl⟩
  rintro _ ⟨a', _, rfl⟩
  have h1 : -⟪p, f x a' q⟫_ℝ ≤ ‖p‖ * ‖f x a' q‖ := (neg_le_abs _).trans (abs_real_inner_le_norm p _)
  have h2 : ‖p‖ * ‖f x a' q‖ ≤ ‖p‖ * M_f :=
    mul_le_mul_of_nonneg_left (hf_bound x a' q) (norm_nonneg p)
  linarith

/-- Characterization `bellmanHam f U ℓ q x p ≤ r` when `U.Nonempty` and `f` is bounded. -/
theorem bellmanHam_le_iff {f : E → A → Q → E} {U : Set A} {ℓ : E → ℝ} {M_f : ℝ}
    (hU : U.Nonempty) (hf_bound : ∀ x a q, ‖f x a q‖ ≤ M_f) {q : Q} {x p : E} {r : ℝ} :
    bellmanHam f U ℓ q x p ≤ r ↔ ∀ a ∈ U, -⟪p, f x a q⟫_ℝ - ℓ x ≤ r := by
  rw [bellmanHam_def]; rcases hU with ⟨a₀, ha₀⟩
  have hbdd : BddAbove ((fun a ↦ -⟪p, f x a q⟫_ℝ - ℓ x) '' U) := by
    refine ⟨‖p‖ * M_f - ℓ x, ?_⟩; rintro _ ⟨a', _, rfl⟩
    have h1 : -⟪p, f x a' q⟫_ℝ ≤ ‖p‖ * ‖f x a' q‖ :=
      (neg_le_abs _).trans (abs_real_inner_le_norm p _)
    have h2 : ‖p‖ * ‖f x a' q‖ ≤ ‖p‖ * M_f :=
      mul_le_mul_of_nonneg_left (hf_bound x a' q) (norm_nonneg p)
    linarith
  exact (csSup_le_iff hbdd ⟨_, a₀, ha₀, rfl⟩).trans (by simp)

/-- Scaling inequality `θ * H(q, x, θ⁻¹ • p) ≤ H(q, x, p) + (1 - θ) * M_ℓ` for `0 < θ ≤ 1`. -/
theorem mul_bellmanHam_inv_smul_le {f : E → A → Q → E} {U : Set A} (hU : U.Nonempty)
    {ℓ : E → ℝ} {M_f M_ℓ : ℝ} (hf_bound : ∀ x a q, ‖f x a q‖ ≤ M_f) (hℓ_bound : ∀ x, ℓ x ≤ M_ℓ)
    {q : Q} {x p : E} {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) :
    θ * bellmanHam f U ℓ q x (θ⁻¹ • p) ≤ bellmanHam f U ℓ q x p + (1 - θ) * M_ℓ := by
  have h1 : bellmanHam f U ℓ q x (θ⁻¹ • p) ≤ (bellmanHam f U ℓ q x p + (1 - θ) * M_ℓ) / θ := by
    rw [bellmanHam_le_iff hU hf_bound]; intro a ha
    have hmem := le_bellmanHam_of_mem (ℓ := ℓ) hf_bound (q := q) (x := x) (p := p) ha
    rw [real_inner_smul_left, le_div_iff₀ hθ0]
    have hℓ1 : (1 - θ) * ℓ x ≤ (1 - θ) * M_ℓ :=
      mul_le_mul_of_nonneg_left (hℓ_bound x) (sub_nonneg.mpr hθ1)
    calc (-(θ⁻¹ * ⟪p, f x a q⟫_ℝ) - ℓ x) * θ
        = -⟪p, f x a q⟫_ℝ - ℓ x + (1 - θ) * ℓ x := by field_simp [hθ0.ne']; ring
      _ ≤ bellmanHam f U ℓ q x p + (1 - θ) * M_ℓ := by linarith
  have h2 := (le_div_iff₀ hθ0).mp h1; linarith

end HamiltonianDefs

section HybridValue

variable {E A Q : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [SecondCountableTopology E]
  [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace A] [MeasurableSpace A] [BorelSpace A]

/-- Set of discounted hybrid costs attainable from `(q₀, x₀)` over measurable `U`-valued
controls `α` and permitted switching schedules `σ`. -/
def hybridPayoffSet (P : Q → Set Q) (target : Set E) (qTerm : Q) (f : E → A → Q → E)
    (U : Set A) (q₀ : Q) (x₀ : E) (ℓ : E → ℝ) (C : E → Q → Q → ℝ) (lam : ℝ) : Set ℝ :=
  {r : ℝ | ∃ (α : ℝ → A) (σ : List (ℝ × Q)), Measurable α ∧ (∀ t, α t ∈ U) ∧
    IsPermittedSchedule P 0 q₀ σ ∧ r = hybridCost target qTerm f α q₀ x₀ σ ℓ C lam}

/-- Definitional unfolding of `PaperLib.Dynamics.hybridPayoffSet`. -/
theorem hybridPayoffSet_def (P : Q → Set Q) (target : Set E) (qTerm : Q) (f : E → A → Q → E)
    (U : Set A) (q₀ : Q) (x₀ : E) (ℓ : E → ℝ) (C : E → Q → Q → ℝ) (lam : ℝ) :
    hybridPayoffSet P target qTerm f U q₀ x₀ ℓ C lam =
      {r : ℝ | ∃ (α : ℝ → A) (σ : List (ℝ × Q)), Measurable α ∧ (∀ t, α t ∈ U) ∧
        IsPermittedSchedule P 0 q₀ σ ∧ r = hybridCost target qTerm f α q₀ x₀ σ ℓ C lam} := by
  rw [hybridPayoffSet]

@[grind =]
theorem mem_hybridPayoffSet_iff {P : Q → Set Q} {target : Set E} {qTerm : Q}
    {f : E → A → Q → E} {U : Set A} {q₀ : Q} {x₀ : E} {ℓ : E → ℝ} {C : E → Q → Q → ℝ}
    {lam r : ℝ} :
    r ∈ hybridPayoffSet P target qTerm f U q₀ x₀ ℓ C lam ↔
      ∃ (α : ℝ → A) (σ : List (ℝ × Q)), Measurable α ∧ (∀ t, α t ∈ U) ∧
        IsPermittedSchedule P 0 q₀ σ ∧ r = hybridCost target qTerm f α q₀ x₀ σ ℓ C lam := by
  rw [hybridPayoffSet_def, Set.mem_ofPred_eq]

/-- Optimal hybrid value function `V(q₀, x₀) = inf_{(α, σ)} J(q₀, x₀; α, σ)`. -/
noncomputable def hybridValue (P : Q → Set Q) (target : Set E) (qTerm : Q)
    (f : E → A → Q → E) (U : Set A) (q₀ : Q) (x₀ : E) (ℓ : E → ℝ) (C : E → Q → Q → ℝ)
    (lam : ℝ) : ℝ :=
  sInf (hybridPayoffSet P target qTerm f U q₀ x₀ ℓ C lam)

/-- Definitional unfolding of `PaperLib.Dynamics.hybridValue`. -/
theorem hybridValue_def (P : Q → Set Q) (target : Set E) (qTerm : Q) (f : E → A → Q → E)
    (U : Set A) (q₀ : Q) (x₀ : E) (ℓ : E → ℝ) (C : E → Q → Q → ℝ) (lam : ℝ) :
    hybridValue P target qTerm f U q₀ x₀ ℓ C lam =
      sInf (hybridPayoffSet P target qTerm f U q₀ x₀ ℓ C lam) := by rw [hybridValue]

/-- Nonemptiness of the admissible payoff set when `U` is nonempty. -/
theorem hybridPayoffSet_nonempty (P : Q → Set Q) (target : Set E) (qTerm : Q)
    (f : E → A → Q → E) {U : Set A} (hU : U.Nonempty) (q₀ : Q) (x₀ : E)
    (ℓ : E → ℝ) (C : E → Q → Q → ℝ) (lam : ℝ) :
    (hybridPayoffSet P target qTerm f U q₀ x₀ ℓ C lam).Nonempty := by
  rcases hU with ⟨a₀, ha₀⟩; exact ⟨_, fun _ ↦ a₀, [], measurable_const, fun _ ↦ ha₀, by simp, rfl⟩

/-- Lower bound `0` for `hybridPayoffSet` when `0 ≤ ℓ` and `0 ≤ C`. -/
theorem hybridPayoffSet_bddBelow (P : Q → Set Q) (target : Set E) (qTerm : Q)
    (f : E → A → Q → E) (U : Set A) (q₀ : Q) (x₀ : E) {ℓ : E → ℝ} {C : E → Q → Q → ℝ}
    (hℓ_nonneg : ∀ x, 0 ≤ ℓ x) (hC_nonneg : ∀ x q₁ q₂, 0 ≤ C x q₁ q₂) (lam : ℝ) :
    BddBelow (hybridPayoffSet P target qTerm f U q₀ x₀ ℓ C lam) :=
  ⟨0, fun _ ⟨α, σ, _, _, _, hr⟩ ↦
    hr ▸ hybridCost_nonneg target qTerm f α q₀ x₀ σ hℓ_nonneg hC_nonneg lam⟩

/-- Upper bound `hybridValue ≤ hybridCost` for every admissible `(α, σ)`. -/
theorem hybridValue_le_hybridCost {P : Q → Set Q} (target : Set E) (qTerm : Q)
    (f : E → A → Q → E) {U : Set A} (q₀ : Q) (x₀ : E) {ℓ : E → ℝ} {C : E → Q → Q → ℝ}
    (hℓ_nonneg : ∀ x, 0 ≤ ℓ x) (hC_nonneg : ∀ x q₁ q₂, 0 ≤ C x q₁ q₂) (lam : ℝ)
    {α : ℝ → A} (hα : Measurable α) (hαU : ∀ t, α t ∈ U) {σ : List (ℝ × Q)}
    (hσ : IsPermittedSchedule P 0 q₀ σ) :
    hybridValue P target qTerm f U q₀ x₀ ℓ C lam ≤ hybridCost target qTerm f α q₀ x₀ σ ℓ C lam :=
  csInf_le (hybridPayoffSet_bddBelow P target qTerm f U q₀ x₀ hℓ_nonneg hC_nonneg lam)
    (mem_hybridPayoffSet_iff.mpr ⟨α, σ, hα, hαU, hσ, rfl⟩)

/-- Lower-bound characterization of `hybridValue`. -/
theorem le_hybridValue_iff {P : Q → Set Q} {target : Set E} {qTerm : Q}
    {f : E → A → Q → E} {U : Set A} (hU : U.Nonempty) {q₀ : Q} {x₀ : E} {ℓ : E → ℝ}
    {C : E → Q → Q → ℝ} (hℓ_nonneg : ∀ x, 0 ≤ ℓ x) (hC_nonneg : ∀ x q₁ q₂, 0 ≤ C x q₁ q₂)
    {lam r : ℝ} :
    r ≤ hybridValue P target qTerm f U q₀ x₀ ℓ C lam ↔
      ∀ (α : ℝ → A) (σ : List (ℝ × Q)), Measurable α → (∀ t, α t ∈ U) →
        IsPermittedSchedule P 0 q₀ σ → r ≤ hybridCost target qTerm f α q₀ x₀ σ ℓ C lam := by
  rw [hybridValue_def, le_csInf_iff
    (hybridPayoffSet_bddBelow P target qTerm f U q₀ x₀ hℓ_nonneg hC_nonneg lam)
    (hybridPayoffSet_nonempty P target qTerm f hU q₀ x₀ ℓ C lam)]
  exact ⟨fun h α σ hα hαU hσ ↦ h _ (mem_hybridPayoffSet_iff.mpr ⟨α, σ, hα, hαU, hσ, rfl⟩),
    fun h _ hr ↦ by
      obtain ⟨α, σ, hα, hαU, hσ, rfl⟩ := mem_hybridPayoffSet_iff.mp hr
      exact h α σ hα hαU hσ⟩

/-- Existence of an `ε`-suboptimal admissible control and switching schedule. -/
theorem exists_admissible_hybridCost_lt {P : Q → Set Q} {target : Set E} {qTerm : Q}
    {f : E → A → Q → E} {U : Set A} (hU : U.Nonempty) {q₀ : Q} {x₀ : E} {ℓ : E → ℝ}
    {C : E → Q → Q → ℝ} (hℓ_nonneg : ∀ x, 0 ≤ ℓ x) (hC_nonneg : ∀ x q₁ q₂, 0 ≤ C x q₁ q₂)
    (lam : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (α : ℝ → A) (σ : List (ℝ × Q)), Measurable α ∧ (∀ t, α t ∈ U) ∧
      IsPermittedSchedule P 0 q₀ σ ∧
      hybridCost target qTerm f α q₀ x₀ σ ℓ C lam <
        hybridValue P target qTerm f U q₀ x₀ ℓ C lam + ε := by
  obtain ⟨r, hr_mem, hr⟩ := (csInf_lt_iff
    (hybridPayoffSet_bddBelow P target qTerm f U q₀ x₀ hℓ_nonneg hC_nonneg lam)
    (hybridPayoffSet_nonempty P target qTerm f hU q₀ x₀ ℓ C lam)).mp (lt_add_of_pos_right _ hε)
  rcases mem_hybridPayoffSet_iff.mp hr_mem with ⟨α, σ, hα, hαU, hσ, rfl⟩
  exact ⟨α, σ, hα, hαU, hσ, hr⟩

/-- Nonnegativity of `PaperLib.Dynamics.hybridValue` when `0 ≤ ℓ` and `0 ≤ C`. -/
theorem hybridValue_nonneg (P : Q → Set Q) (target : Set E) (qTerm : Q) (f : E → A → Q → E)
    {U : Set A} (hU : U.Nonempty) (q₀ : Q) (x₀ : E) {ℓ : E → ℝ} {C : E → Q → Q → ℝ}
    (hℓ_nonneg : ∀ x, 0 ≤ ℓ x) (hC_nonneg : ∀ x q₁ q₂, 0 ≤ C x q₁ q₂) (lam : ℝ) :
    0 ≤ hybridValue P target qTerm f U q₀ x₀ ℓ C lam :=
  (le_hybridValue_iff hU hℓ_nonneg hC_nonneg).mpr fun α σ _ _ _ ↦
    hybridCost_nonneg target qTerm f α q₀ x₀ σ hℓ_nonneg hC_nonneg lam

/-- Global upper bound `hybridValue ≤ M_ℓ / lam` for `0 < lam`. -/
theorem hybridValue_le_div (P : Q → Set Q) (target : Set E) (qTerm : Q)
    {f : E → A → Q → E} {M_f L_f : ℝ} (hL₀ : 0 ≤ L_f)
    (hf_cont : ∀ q, Continuous (fun p : E × A ↦ f p.1 p.2 q))
    (hf_bound : ∀ x a q, ‖f x a q‖ ≤ M_f)
    (hf_lip : ∀ x y a q, ‖f x a q - f y a q‖ ≤ L_f * ‖x - y‖)
    {U : Set A} (hU : U.Nonempty) (q₀ : Q) (x₀ : E) {ℓ : E → ℝ} (C : E → Q → Q → ℝ)
    {lam M_ℓ : ℝ} (hlam : 0 < lam) (hℓ_meas : Measurable ℓ) (hℓ_nonneg : ∀ x, 0 ≤ ℓ x)
    (hℓ_bound : ∀ x, ℓ x ≤ M_ℓ) (hC_nonneg : ∀ x q₁ q₂, 0 ≤ C x q₁ q₂) :
    hybridValue P target qTerm f U q₀ x₀ ℓ C lam ≤ M_ℓ / lam := by
  rcases hU with ⟨a₀, ha₀⟩
  exact (hybridValue_le_hybridCost target qTerm f q₀ x₀ hℓ_nonneg hC_nonneg lam
    (α := fun _ ↦ a₀) measurable_const (fun _ ↦ ha₀) (σ := []) (by simp)).trans
    (hybridCost_nil_le target qTerm hL₀ hf_cont hf_bound hf_lip measurable_const q₀ x₀ C
      hlam hℓ_meas hℓ_nonneg hℓ_bound)

/-- At `x₀ ∈ target` in terminal mode `qTerm`, `hybridValue` equals `0`. -/
theorem hybridValue_eq_zero_of_mem (P : Q → Set Q) (target : Set E) (qTerm : Q)
    (f : E → A → Q → E) {U : Set A} (hU : U.Nonempty) {x₀ : E} (hx : x₀ ∈ target)
    {ℓ : E → ℝ} {C : E → Q → Q → ℝ} (hℓ_nonneg : ∀ x, 0 ≤ ℓ x)
    (hC_nonneg : ∀ x q₁ q₂, 0 ≤ C x q₁ q₂) (lam : ℝ) :
    hybridValue P target qTerm f U qTerm x₀ ℓ C lam = 0 := by
  refine le_antisymm ?_ (hybridValue_nonneg P target qTerm f hU qTerm x₀ hℓ_nonneg hC_nonneg lam)
  rcases hU with ⟨a₀, ha₀⟩
  have hle := hybridValue_le_hybridCost (P := P) target qTerm f qTerm x₀ hℓ_nonneg hC_nonneg lam
    (α := fun _ ↦ a₀) measurable_const (fun _ ↦ ha₀) (σ := []) (by simp)
  have hτ : exitTime target qTerm qTerm (hybridTrajFrom f (fun _ ↦ a₀) qTerm x₀ 0 []) [] = 0 :=
    exitTime_eq_zero_of_mem (by simpa [hybridTrajFrom_nil] using hx) (by simp)
  rw [hybridCost_eq, hτ, ← WithTop.coe_zero, runningCostIntegral_coe,
    intervalIntegral.integral_same, switchingCostSum_nil, add_zero] at hle
  exact hle

/-- **Jump / intervention inequality**: for every permitted transition `q' ∈ P q₀`,
`V(q₀, x₀) ≤ C(x₀, q₀, q') + V(q', x₀)`, hence `V ≤ M V`. -/
theorem hybridValue_le_add_of_mem {P : Q → Set Q} (target : Set E) (qTerm : Q)
    (f : E → A → Q → E) {U : Set A} (hU : U.Nonempty) {q₀ q' : Q} (hq' : q' ∈ P q₀)
    (x₀ : E) {ℓ : E → ℝ} {C : E → Q → Q → ℝ} (hℓ_nonneg : ∀ x, 0 ≤ ℓ x)
    (hC_nonneg : ∀ x q₁ q₂, 0 ≤ C x q₁ q₂) (lam : ℝ) :
    hybridValue P target qTerm f U q₀ x₀ ℓ C lam ≤
      C x₀ q₀ q' + hybridValue P target qTerm f U q' x₀ ℓ C lam := by
  suffices hybridValue P target qTerm f U q₀ x₀ ℓ C lam - C x₀ q₀ q' ≤
      hybridValue P target qTerm f U q' x₀ ℓ C lam by linarith
  rw [le_hybridValue_iff hU hℓ_nonneg hC_nonneg]; intro α σ' hα hαU hσ'
  have hcost := hybridValue_le_hybridCost target qTerm f q₀ x₀ hℓ_nonneg hC_nonneg lam hα hαU
    ((isPermittedSchedule_cons P 0 q₀ 0 q' σ').mpr ⟨le_rfl, hq', hσ'⟩)
  rw [hybridCost_cons_zero target qTerm α q₀ q' x₀ hσ' ℓ C lam] at hcost; linarith

/-- Obstacle inequality `hybridValue ≤ interventionOp _ _ hybridValue`. -/
theorem hybridValue_le_intervention {P : Q → Set Q} (target : Set E) (qTerm : Q)
    (f : E → A → Q → E) {U : Set A} (hU : U.Nonempty) (q₀ : Q) (x₀ : E)
    {ℓ : E → ℝ} {C : E → Q → Q → ℝ} (hℓ_nonneg : ∀ x, 0 ≤ ℓ x)
    (hC_nonneg : ∀ x q₁ q₂, 0 ≤ C x q₁ q₂) (lam : ℝ) :
    hybridValue P target qTerm f U q₀ x₀ ℓ C lam ≤
      interventionOp P C (fun q x ↦ hybridValue P target qTerm f U q x ℓ C lam) q₀ x₀ := by
  classical
  rw [interventionOp_def]; dsimp only; split_ifs with hne
  · rcases hne with ⟨q', hq'⟩
    exact le_csInf ⟨_, q', hq', rfl⟩ fun _ ⟨r, hr, h⟩ ↦
      h ▸ hybridValue_le_add_of_mem target qTerm f hU hr x₀ hℓ_nonneg hC_nonneg lam
  · linarith

end HybridValue

/-! ### Trajectory distance bounds, Dynamic Programming Principle, and regularity -/

section DPP

variable {E A Q : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [SecondCountableTopology E]
  [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace A] [MeasurableSpace A] [BorelSpace A]

/-- Displacement bound `‖flowSegment f α q x₀ t₀ t - x₀‖ ≤ M_f * (t - t₀)` for `t₀ ≤ t`. -/
theorem norm_flowSegment_sub_init_le {f : E → A → Q → E} {M_f L_f : ℝ} (hL₀ : 0 ≤ L_f)
    (hf_cont : ∀ q, Continuous (fun p : E × A ↦ f p.1 p.2 q))
    (hf_bound : ∀ x a q, ‖f x a q‖ ≤ M_f)
    (hf_lip : ∀ x y a q, ‖f x a q - f y a q‖ ≤ L_f * ‖x - y‖)
    {α : ℝ → A} (hα : Measurable α) (q : Q) (x₀ : E) {t₀ t : ℝ} (ht : t₀ ≤ t) :
    ‖flowSegment f α q x₀ t₀ t - x₀‖ ≤ M_f * (t - t₀) := by
  rw [flowSegment_eq_add_intervalIntegral hL₀ hf_cont hf_bound hf_lip hα q x₀ ht,
    add_sub_cancel_left]
  exact (intervalIntegral.norm_integral_le_of_norm_le_const fun s _ ↦ hf_bound _ _ _).trans_eq
    (by rw [abs_of_nonneg (sub_nonneg.mpr ht)])

/-- Displacement bound `‖hybridTrajFrom f α q₀ x₀ t₀ σ t - x₀‖ ≤ M_f * (t - t₀)` for `t₀ ≤ t`.
-/
theorem norm_hybridTrajFrom_sub_init_le {P : Q → Set Q} {f : E → A → Q → E} {M_f L_f : ℝ}
    (hL₀ : 0 ≤ L_f) (hf_cont : ∀ q, Continuous (fun p : E × A ↦ f p.1 p.2 q))
    (hf_bound : ∀ x a q, ‖f x a q‖ ≤ M_f)
    (hf_lip : ∀ x y a q, ‖f x a q - f y a q‖ ≤ L_f * ‖x - y‖)
    {α : ℝ → A} (hα : Measurable α) {q₀ : Q} {x₀ : E} {t₀ t : ℝ} {σ : List (ℝ × Q)}
    (hσ : IsPermittedSchedule P t₀ q₀ σ) (ht : t₀ ≤ t) :
    ‖hybridTrajFrom f α q₀ x₀ t₀ σ t - x₀‖ ≤ M_f * (t - t₀) := by
  induction σ generalizing q₀ x₀ t₀ with
  | nil =>
      rw [hybridTrajFrom_nil]
      exact norm_flowSegment_sub_init_le hL₀ hf_cont hf_bound hf_lip hα q₀ x₀ ht
  | cons p σ' ih =>
      classical
      rcases p with ⟨s, q'⟩; rw [isPermittedSchedule_cons] at hσ; rw [hybridTrajFrom_cons]
      split_ifs with hts
      · exact norm_flowSegment_sub_init_le hL₀ hf_cont hf_bound hf_lip hα q₀ x₀ ht
      · have hst : s ≤ t := (lt_of_not_ge hts).le
        have h1 := ih hσ.2.2 hst (x₀ := flowSegment f α q₀ x₀ t₀ s)
        have h2 := norm_flowSegment_sub_init_le hL₀ hf_cont hf_bound hf_lip hα q₀ x₀ hσ.1
        calc ‖hybridTrajFrom f α q' (flowSegment f α q₀ x₀ t₀ s) s σ' t - x₀‖
            ≤ ‖hybridTrajFrom f α q' (flowSegment f α q₀ x₀ t₀ s) s σ' t -
                  flowSegment f α q₀ x₀ t₀ s‖ +
                ‖flowSegment f α q₀ x₀ t₀ s - x₀‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
          _ ≤ M_f * (t - s) + M_f * (s - t₀) := add_le_add h1 h2
          _ = M_f * (t - t₀) := by ring

/-- **DPP upper half**: for any admissible `(α₁, σ₁)` with switches in `[0, t]` and no exit on
`[0, t)`, `V(q₀, x₀)` is bounded by the prefix cost on `[0, t]` plus
`e^{-λ t} V(finalMode q₀ σ₁, y₁ t)`. -/
theorem hybridValue_dpp_le {P : Q → Set Q} (target : Set E) (qTerm : Q) {f : E → A → Q → E}
    {M_f L_f : ℝ} (hL₀ : 0 ≤ L_f)
    (hf_cont : ∀ q, Continuous (fun p : E × A ↦ f p.1 p.2 q))
    (hf_bound : ∀ x a q, ‖f x a q‖ ≤ M_f)
    (hf_lip : ∀ x y a q, ‖f x a q - f y a q‖ ≤ L_f * ‖x - y‖)
    {U : Set A} (hU : U.Nonempty) {α₁ : ℝ → A} (hα₁ : Measurable α₁) (hα₁U : ∀ r, α₁ r ∈ U)
    {q₀ : Q} {x₀ : E} {σ₁ : List (ℝ × Q)} (hσ₁ : IsPermittedSchedule P 0 q₀ σ₁)
    {ℓ : E → ℝ} (C : E → Q → Q → ℝ) {lam M_ℓ t : ℝ}
    (hlam : 0 < lam) (hℓ_meas : Measurable ℓ) (hℓ_nonneg : ∀ x, 0 ≤ ℓ x)
    (hℓ_bound : ∀ x, ℓ x ≤ M_ℓ) (hC_nonneg : ∀ x q₁ q₂, 0 ≤ C x q₁ q₂)
    (ht : 0 ≤ t) (h₁_le : ∀ p ∈ σ₁, p.1 ≤ t)
    (hno : ∀ s ∈ Ico 0 t, ¬ (hybridTrajFrom f α₁ q₀ x₀ 0 σ₁ s ∈ target ∧
      activeMode q₀ σ₁ s = qTerm)) :
    let y₁ := hybridTrajFrom f α₁ q₀ x₀ 0 σ₁
    hybridValue P target qTerm f U q₀ x₀ ℓ C lam ≤
      (∫ s in (0 : ℝ)..t, Real.exp (-lam * s) * ℓ (y₁ s)) +
        switchingCostSum y₁ C lam (t : WithTop ℝ) q₀ σ₁ +
        Real.exp (-lam * t) *
          hybridValue P target qTerm f U (finalMode q₀ σ₁) (y₁ t) ℓ C lam := by
  intro y₁
  let pref := (∫ s in (0 : ℝ)..t, Real.exp (-lam * s) * ℓ (y₁ s)) +
    switchingCostSum y₁ C lam (t : WithTop ℝ) q₀ σ₁
  have hexp : 0 < Real.exp (-lam * t) := Real.exp_pos _
  have hdiv : (hybridValue P target qTerm f U q₀ x₀ ℓ C lam - pref) / Real.exp (-lam * t) ≤
      hybridValue P target qTerm f U (finalMode q₀ σ₁) (y₁ t) ℓ C lam := by
    rw [le_hybridValue_iff hU hℓ_nonneg hC_nonneg]
    intro α₂ σ₂ hα₂ hα₂U hσ₂
    rw [div_le_iff₀ hexp]
    let α : ℝ → A := fun r ↦ if r < t then α₁ r else α₂ (r - t)
    let σ := σ₁ ++ σ₂.map fun p ↦ (t + p.1, p.2)
    have hα : Measurable α :=
      Measurable.ite measurableSet_Iio hα₁ (hα₂.comp (measurable_id.sub measurable_const))
    have hαU : ∀ r, α r ∈ U := fun r ↦ by
      dsimp only [α]
      split_ifs
      · exact hα₁U r
      · exact hα₂U _
    have hσ : IsPermittedSchedule P 0 q₀ σ := hσ₁.append ht h₁_le (by simpa using hσ₂.map_add)
    have hle := hybridValue_le_hybridCost target qTerm f q₀ x₀ hℓ_nonneg hC_nonneg lam hα hαU hσ
    have hsp := hybridCost_splice target qTerm hL₀ hf_cont hf_bound hf_lip hα₁ hα₂ hσ₁ hσ₂
      C hlam hℓ_meas hℓ_nonneg hℓ_bound ht h₁_le hno
    dsimp only [y₁] at hsp
    linarith
  rw [div_le_iff₀ hexp] at hdiv
  linarith

/-- **DPP lower half**: for any admissible `(α, σ)` with `(t : WithTop ℝ) ≤ exitTime`,
the prefix cost on `[0, t]` plus `e^{-λ t} V(activeMode q₀ σ t, y t)` is bounded by
`hybridCost`. -/
theorem hybridValue_dpp_ge {P : Q → Set Q} (target : Set E) (qTerm : Q) {f : E → A → Q → E}
    {M_f L_f : ℝ} (hL₀ : 0 ≤ L_f)
    (hf_cont : ∀ q, Continuous (fun p : E × A ↦ f p.1 p.2 q))
    (hf_bound : ∀ x a q, ‖f x a q‖ ≤ M_f)
    (hf_lip : ∀ x y a q, ‖f x a q - f y a q‖ ≤ L_f * ‖x - y‖)
    {U : Set A} {α : ℝ → A} (hα : Measurable α) (hαU : ∀ r, α r ∈ U)
    {q₀ : Q} {x₀ : E} {σ : List (ℝ × Q)} (hσ : IsPermittedSchedule P 0 q₀ σ)
    {ℓ : E → ℝ} (C : E → Q → Q → ℝ) {lam M_ℓ t : ℝ}
    (hlam : 0 < lam) (hℓ_meas : Measurable ℓ) (hℓ_nonneg : ∀ x, 0 ≤ ℓ x)
    (hℓ_bound : ∀ x, ℓ x ≤ M_ℓ) (hC_nonneg : ∀ x q₁ q₂, 0 ≤ C x q₁ q₂)
    (ht : 0 ≤ t)
    (hle : (t : WithTop ℝ) ≤ exitTime target qTerm q₀ (hybridTrajFrom f α q₀ x₀ 0 σ) σ) :
    let y := hybridTrajFrom f α q₀ x₀ 0 σ
    (∫ s in (0 : ℝ)..t, Real.exp (-lam * s) * ℓ (y s)) +
        switchingCostSum y C lam (t : WithTop ℝ) q₀ (prefixSchedule t σ) +
        Real.exp (-lam * t) *
          hybridValue P target qTerm f U (activeMode q₀ σ t) (y t) ℓ C lam ≤
      hybridCost target qTerm f α q₀ x₀ σ ℓ C lam := by
  intro y
  have hsp := hybridCost_split target qTerm hL₀ hf_cont hf_bound hf_lip hα hσ C hlam hℓ_meas
    hℓ_nonneg hℓ_bound ht hle
  have htail := hybridValue_le_hybridCost (U := U) target qTerm f (activeMode q₀ σ t) (y t)
    hℓ_nonneg hC_nonneg lam (α := fun r ↦ α (t + r))
    (hα.comp (measurable_const.add measurable_id)) (fun r ↦ hαU (t + r))
    (hσ.suffixSchedule (t := t))
  have hmul := mul_le_mul_of_nonneg_left htail (Real.exp_pos (-lam * t)).le
  dsimp only [y] at hsp
  linarith

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [SecondCountableTopology E]
  [MeasurableSpace E] [BorelSpace E] in
private lemma switchingCostSum_coe_eq_top {y₁ y₂ : ℝ → E} {C : E → Q → Q → ℝ} {lam T : ℝ}
    (heq : EqOn y₁ y₂ (Icc 0 T)) {P : Q → Set Q} {q : Q} {t₀ : ℝ} {τ : List (ℝ × Q)}
    (ht₀ : 0 ≤ t₀) (hτ : IsPermittedSchedule P t₀ q τ) (hτ_le : ∀ p ∈ τ, p.1 ≤ T) :
    switchingCostSum y₁ C lam (T : WithTop ℝ) q τ =
      switchingCostSum y₂ C lam ⊤ q τ := by
  induction τ generalizing q t₀ with
  | nil => simp
  | cons p τ' ih =>
      rcases p with ⟨s, q'⟩
      rw [isPermittedSchedule_cons] at hτ
      have hs : s ∈ Icc 0 T := ⟨ht₀.trans hτ.1, hτ_le (s, q') List.mem_cons_self⟩
      simp only [switchingCostSum_cons, le_top, ↓reduceIte, WithTop.coe_le_coe.mpr hs.2,
        heq hs, ih hs.1 hτ.2.2 (fun r hr ↦ hτ_le r (List.mem_cons_of_mem _ hr))]

/-- **Full Dynamic Programming Principle** when `0 ≤ t` precedes exit for all admissible pairs
`(α, σ)`. -/
theorem hybridValue_dpp {P : Q → Set Q} (target : Set E) (qTerm : Q) {f : E → A → Q → E}
    {M_f L_f : ℝ} (hL₀ : 0 ≤ L_f)
    (hf_cont : ∀ q, Continuous (fun p : E × A ↦ f p.1 p.2 q))
    (hf_bound : ∀ x a q, ‖f x a q‖ ≤ M_f)
    (hf_lip : ∀ x y a q, ‖f x a q - f y a q‖ ≤ L_f * ‖x - y‖)
    {U : Set A} (hU : U.Nonempty) (q₀ : Q) (x₀ : E) {ℓ : E → ℝ} (C : E → Q → Q → ℝ)
    {lam M_ℓ t : ℝ} (hlam : 0 < lam) (hℓ_meas : Measurable ℓ) (hℓ_nonneg : ∀ x, 0 ≤ ℓ x)
    (hℓ_bound : ∀ x, ℓ x ≤ M_ℓ) (hC_nonneg : ∀ x q₁ q₂, 0 ≤ C x q₁ q₂) (ht : 0 ≤ t)
    (hno_all : ∀ (α : ℝ → A) (σ : List (ℝ × Q)), Measurable α → (∀ r, α r ∈ U) →
      IsPermittedSchedule P 0 q₀ σ →
      ∀ s ∈ Ico 0 t, ¬ (hybridTrajFrom f α q₀ x₀ 0 σ s ∈ target ∧ activeMode q₀ σ s = qTerm)) :
    hybridValue P target qTerm f U q₀ x₀ ℓ C lam =
      sInf {r : ℝ | ∃ (α : ℝ → A) (σ : List (ℝ × Q)), Measurable α ∧ (∀ r, α r ∈ U) ∧
        IsPermittedSchedule P 0 q₀ σ ∧
        let y := hybridTrajFrom f α q₀ x₀ 0 σ
        r = (∫ s in (0 : ℝ)..t, Real.exp (-lam * s) * ℓ (y s)) +
          switchingCostSum y C lam (t : WithTop ℝ) q₀ (prefixSchedule t σ) +
          Real.exp (-lam * t) *
            hybridValue P target qTerm f U (activeMode q₀ σ t) (y t) ℓ C lam} := by
  have hne : ({r : ℝ | ∃ (α : ℝ → A) (σ : List (ℝ × Q)), Measurable α ∧ (∀ r, α r ∈ U) ∧
      IsPermittedSchedule P 0 q₀ σ ∧
      let y := hybridTrajFrom f α q₀ x₀ 0 σ
      r = (∫ s in (0 : ℝ)..t, Real.exp (-lam * s) * ℓ (y s)) +
        switchingCostSum y C lam (t : WithTop ℝ) q₀ (prefixSchedule t σ) +
        Real.exp (-lam * t) *
          hybridValue P target qTerm f U (activeMode q₀ σ t) (y t) ℓ C lam}).Nonempty := by
    rcases hU with ⟨a₀, ha₀⟩
    exact ⟨_, fun _ ↦ a₀, [], measurable_const, fun _ ↦ ha₀, by simp, rfl⟩
  refine le_antisymm ?_ ?_
  · refine le_csInf hne ?_
    rintro _ ⟨α, σ, hα, hαU, hσ, rfl⟩
    have hy_eq : EqOn (hybridTrajFrom f α q₀ x₀ 0 (prefixSchedule t σ))
        (hybridTrajFrom f α q₀ x₀ 0 σ) (Icc 0 t) := fun s hs ↦
      hybridTrajFrom_eq_prefixSchedule (f := f) (α := α) (q₀ := q₀) (x₀ := x₀) (t₀ := 0)
        (σ := σ) hs.2
    have hno' : ∀ s ∈ Ico 0 t, ¬ (hybridTrajFrom f α q₀ x₀ 0 (prefixSchedule t σ) s ∈ target ∧
        activeMode q₀ (prefixSchedule t σ) s = qTerm) := fun s hs ⟨hmem, hmode⟩ ↦ by
      apply hno_all α σ hα hαU hσ s hs
      refine ⟨hy_eq (Ico_subset_Icc_self hs) ▸ hmem, ?_⟩
      rwa [← activeMode_prefixSchedule hs.2.le]
    have hle := hybridValue_dpp_le target qTerm hL₀ hf_cont hf_bound hf_lip hU hα hαU
      hσ.prefixSchedule C hlam hℓ_meas hℓ_nonneg hℓ_bound hC_nonneg ht
      (fun _ hp ↦ mem_prefixSchedule_le hp) hno'
    dsimp only at hle
    have hint_eq : ∫ s in (0 : ℝ)..t, Real.exp (-lam * s) *
          ℓ (hybridTrajFrom f α q₀ x₀ 0 (prefixSchedule t σ) s) =
        ∫ s in (0 : ℝ)..t, Real.exp (-lam * s) * ℓ (hybridTrajFrom f α q₀ x₀ 0 σ s) := by
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [uIcc_of_le ht] at hs
      rw [hy_eq hs]
    have hsw_eq : switchingCostSum (hybridTrajFrom f α q₀ x₀ 0 (prefixSchedule t σ)) C lam
          (t : WithTop ℝ) q₀ (prefixSchedule t σ) =
        switchingCostSum (hybridTrajFrom f α q₀ x₀ 0 σ) C lam (t : WithTop ℝ) q₀
          (prefixSchedule t σ) := by
      rw [switchingCostSum_coe_eq_top hy_eq le_rfl hσ.prefixSchedule
          (fun _ hp ↦ mem_prefixSchedule_le hp),
        switchingCostSum_coe_eq_top (fun _ _ ↦ rfl) le_rfl hσ.prefixSchedule
          (fun _ hp ↦ mem_prefixSchedule_le hp)]
    rwa [hint_eq, hsw_eq, finalMode_prefixSchedule, hy_eq ⟨ht, le_rfl⟩] at hle
  · rw [le_hybridValue_iff hU hℓ_nonneg hC_nonneg]
    intro α σ hα hαU hσ
    have hτ : (t : WithTop ℝ) ≤ exitTime target qTerm q₀ (hybridTrajFrom f α q₀ x₀ 0 σ) σ := by
      classical
      rw [exitTime_def]; dsimp only
      split_ifs with hs
      · rw [WithTop.coe_le_coe]
        exact le_csInf hs fun s ⟨hs0, hmem, hmode⟩ ↦ by
          by_contra hlt; exact hno_all α σ hα hαU hσ s ⟨hs0, not_le.mp hlt⟩ ⟨hmem, hmode⟩
      · exact le_top
    have hge := hybridValue_dpp_ge target qTerm hL₀ hf_cont hf_bound hf_lip hα hαU hσ C hlam
      hℓ_meas hℓ_nonneg hℓ_bound hC_nonneg ht hτ
    refine le_trans (csInf_le ⟨0, ?_⟩ ⟨α, σ, hα, hαU, hσ, rfl⟩) hge
    rintro _ ⟨α', σ', _, _, _, rfl⟩
    exact add_nonneg (add_nonneg (intervalIntegral.integral_nonneg ht fun s _ ↦
      mul_nonneg (Real.exp_pos _).le (hℓ_nonneg _)) (switchingCostSum_nonneg _ hC_nonneg _ _ _ _))
      (mul_nonneg (Real.exp_pos _).le
        (hybridValue_nonneg P target qTerm f hU _ _ hℓ_nonneg hC_nonneg lam))

private lemma suffixSchedule_prefixSchedule {t : ℝ} (σ : List (ℝ × Q)) :
    suffixSchedule t (prefixSchedule t σ) = [] := by
  induction σ with
  | nil => simp
  | cons p σ' ih =>
      classical
      rw [prefixSchedule_cons]; by_cases h : p.1 ≤ t <;> simp [h, suffixSchedule_cons, ih]

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [SecondCountableTopology E]
  [MeasurableSpace E] [BorelSpace E] in
private lemma switchingCostSum_sub_le_of_bound {y₁ y₂ : ℝ → E} {C : E → Q → Q → ℝ}
    {lam c₀ η T : ℝ} (hc₀ : 0 < c₀) (hη : 0 ≤ η) (hC_ge : ∀ x q₁ q₂, c₀ ≤ C x q₁ q₂)
    (hdiff : ∀ s ∈ Icc 0 T, ∀ q₁ q₂, C (y₂ s) q₁ q₂ - C (y₁ s) q₁ q₂ ≤ η)
    {P : Q → Set Q} {t₀ : ℝ} {q₀ : Q} {σ : List (ℝ × Q)} (ht₀ : 0 ≤ t₀)
    (hσ : IsPermittedSchedule P t₀ q₀ σ) (hσ_le : ∀ p ∈ σ, p.1 ≤ T) :
    switchingCostSum y₂ C lam ⊤ q₀ σ - switchingCostSum y₁ C lam ⊤ q₀ σ ≤
      (η / c₀) * switchingCostSum y₁ C lam ⊤ q₀ σ := by
  induction σ generalizing t₀ q₀ with
  | nil => simp
  | cons p σ' ih =>
      classical
      rcases p with ⟨s, q'⟩; rw [isPermittedSchedule_cons] at hσ
      simp only [switchingCostSum_cons, le_top, ↓reduceIte]
      have hs_mem : s ∈ Icc 0 T := ⟨ht₀.trans hσ.1, hσ_le (s, q') List.mem_cons_self⟩
      have htail := ih hs_mem.1 hσ.2.2 (fun r hr ↦ hσ_le r (List.mem_cons_of_mem _ hr))
      have h1 : C (y₂ s) q₀ q' - C (y₁ s) q₀ q' ≤ (η / c₀) * C (y₁ s) q₀ q' := by
        calc C (y₂ s) q₀ q' - C (y₁ s) q₀ q' ≤ η := hdiff s hs_mem q₀ q'
          _ = (η / c₀) * c₀ := by field_simp [hc₀.ne']
          _ ≤ (η / c₀) * C (y₁ s) q₀ q' :=
            mul_le_mul_of_nonneg_left (hC_ge (y₁ s) q₀ q') (div_nonneg hη hc₀.le)
      have hhead : Real.exp (-lam * s) * C (y₂ s) q₀ q' - Real.exp (-lam * s) * C (y₁ s) q₀ q' ≤
          (η / c₀) * (Real.exp (-lam * s) * C (y₁ s) q₀ q') := by
        have := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (-lam * s)).le; linarith
      linarith

/-- **Uniform continuity of the hybrid value function** on `E` when `target = ∅`, `ℓ` is
bounded and uniformly continuous, and `C` is bounded below by `c₀ > 0` and equicontinuous in `x`.
-/
theorem uniformContinuous_hybridValue {P : Q → Set Q} (qTerm : Q) {f : E → A → Q → E}
    {M_f L_f : ℝ} (hL₀ : 0 ≤ L_f) (hf_cont : ∀ q, Continuous (fun p : E × A ↦ f p.1 p.2 q))
    (hf_bound : ∀ x a q, ‖f x a q‖ ≤ M_f)
    (hf_lip : ∀ x y a q, ‖f x a q - f y a q‖ ≤ L_f * ‖x - y‖)
    {U : Set A} (hU : U.Nonempty) (q₀ : Q) {ℓ : E → ℝ} {C : E → Q → Q → ℝ}
    {lam M_ℓ c₀ : ℝ} (hlam : 0 < lam) (hc₀ : 0 < c₀)
    (hℓ_uc : UniformContinuous ℓ) (hℓ_nonneg : ∀ x, 0 ≤ ℓ x) (hℓ_bound : ∀ x, ℓ x ≤ M_ℓ)
    (hC_ge : ∀ x q₁ q₂, c₀ ≤ C x q₁ q₂)
    (hC_uc :
      ∀ ε > 0, ∃ δ > 0, ∀ x y : E, ∀ q₁ q₂ : Q, ‖x - y‖ < δ → |C x q₁ q₂ - C y q₁ q₂| < ε) :
    UniformContinuous (fun x ↦ hybridValue P ∅ qTerm f U q₀ x ℓ C lam) := by
  have hC_nn : ∀ x q₁ q₂, 0 ≤ C x q₁ q₂ := fun x q₁ q₂ ↦ hc₀.le.trans (hC_ge x q₁ q₂)
  rw [Metric.uniformContinuous_iff]; intro ε hε
  have hM_nn : 0 ≤ M_ℓ := by have := hℓ_nonneg 0; linarith [hℓ_bound 0]
  have hT_ex : ∃ T : ℝ, 0 ≤ T ∧ (M_ℓ / lam) * Real.exp (-lam * T) < ε / 4 := by
    by_cases hM0 : M_ℓ = 0
    · exact ⟨0, le_rfl, by simp only [hM0, zero_div, zero_mul]; positivity⟩
    · have hlim : Tendsto (fun T : ℝ ↦ (M_ℓ / lam) * Real.exp (-lam * T)) atTop (𝓝 0) := by
        simpa using (Real.tendsto_exp_atBot.comp
          (tendsto_id.const_mul_atTop_of_neg (neg_neg_iff_pos.mpr hlam))).const_mul (M_ℓ / lam)
      obtain ⟨T₀, hT₀⟩ :=
        eventually_atTop.mp (hlim.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < ε / 4)))
      exact ⟨max T₀ 0, le_max_right _ _, hT₀ _ (le_max_left _ _)⟩
  rcases hT_ex with ⟨T, hT0, hT_lt⟩
  let B_sw : ℝ := M_ℓ / lam + 1
  have hB_pos : 0 < 1 / lam + B_sw / c₀ := by
    have : 0 ≤ B_sw := by positivity
    positivity
  set η : ℝ := (ε / 4) / (2 * (1 / lam + B_sw / c₀))
  have hη : 0 < η := by positivity
  obtain ⟨δ₁, hδ₁, hδ₁_spec⟩ := Metric.uniformContinuous_iff.mp hℓ_uc η hη
  obtain ⟨δ₂, hδ₂, hδ₂_spec⟩ := hC_uc η hη
  set δ₀ : ℝ := min δ₁ δ₂
  have hδ₀ : 0 < δ₀ := lt_min hδ₁ hδ₂
  set δ : ℝ := δ₀ / Real.exp (L_f * T)
  refine ⟨δ, div_pos hδ₀ (Real.exp_pos _), fun {y₀ x₀} hdist ↦ ?_⟩
  have h_one_side : ∀ (x₁ x₂ : E), dist x₁ x₂ < δ →
      hybridValue P ∅ qTerm f U q₀ x₁ ℓ C lam - hybridValue P ∅ qTerm f U q₀ x₂ ℓ C lam < ε := by
    intro x₁ x₂ hx₁₂
    obtain ⟨α, σ, hα, hαU, hσ, hcost⟩ := exists_admissible_hybridCost_lt (P := P) (target := ∅)
      (qTerm := qTerm) (f := f) hU (q₀ := q₀) (x₀ := x₂) hℓ_nonneg hC_nn lam
      (lt_min one_pos (by positivity) : 0 < min 1 (ε / 4))
    let σ_T := prefixSchedule T σ
    have hσ_T : IsPermittedSchedule P 0 q₀ σ_T := hσ.prefixSchedule
    have hV_val : hybridValue P ∅ qTerm f U q₀ x₂ ℓ C lam ≤ M_ℓ / lam :=
      hybridValue_le_div P ∅ qTerm hL₀ hf_cont hf_bound hf_lip hU q₀ x₂ C hlam
        hℓ_uc.continuous.measurable hℓ_nonneg hℓ_bound hC_nn
    have hpref₂ : EqOn (hybridTrajFrom f α q₀ x₂ 0 σ_T) (hybridTrajFrom f α q₀ x₂ 0 σ) (Icc 0 T) :=
      fun s hs ↦ hybridTrajFrom_eq_prefixSchedule (f := f) (α := α) (q₀ := q₀) (x₀ := x₂)
        (t₀ := 0) (σ := σ) hs.2
    have hsw_bd : switchingCostSum (hybridTrajFrom f α q₀ x₂ 0 σ_T) C lam ⊤ q₀ σ_T ≤ B_sw := by
      have hsub : switchingCostSum (hybridTrajFrom f α q₀ x₂ 0 σ_T) C lam ⊤ q₀ σ_T ≤
          switchingCostSum (hybridTrajFrom f α q₀ x₂ 0 σ) C lam ⊤ q₀ σ := by
        have hgo : ∀ (q : Q) (t₀ : ℝ) (τ : List (ℝ × Q)), IsPermittedSchedule P t₀ q τ →
            0 ≤ t₀ →
            switchingCostSum (hybridTrajFrom f α q₀ x₂ 0 σ_T) C lam ⊤ q (prefixSchedule T τ) ≤
            switchingCostSum (hybridTrajFrom f α q₀ x₂ 0 σ) C lam ⊤ q τ := by
          intro q t₀ τ hτ ht₀
          induction τ generalizing q t₀ with
          | nil => simp
          | cons p τ' ih =>
              rcases p with ⟨s, q'⟩
              rw [isPermittedSchedule_cons] at hτ; rw [prefixSchedule_cons]
              by_cases hst : s ≤ T
              · simp only [hst, ↓reduceIte, switchingCostSum_cons, le_top]
                rw [hpref₂ ⟨ht₀.trans hτ.1, hst⟩]
                exact add_le_add le_rfl (ih q' s hτ.2.2 (ht₀.trans hτ.1))
              · simp only [hst, ↓reduceIte, switchingCostSum_nil]
                exact switchingCostSum_nonneg _ hC_nn _ _ _ _
        exact hgo q₀ 0 σ hσ le_rfl
      have hτ_top : exitTime ∅ qTerm q₀ (hybridTrajFrom f α q₀ x₂ 0 σ) σ = ⊤ :=
        exitTime_eq_top_iff.mpr (by simp)
      have hcost_eq := hybridCost_eq ∅ qTerm f α q₀ x₂ σ ℓ C lam; rw [hτ_top] at hcost_eq
      have hrun_nn := runningCostIntegral_nonneg (y := hybridTrajFrom f α q₀ x₂ 0 σ)
        (ℓ := ℓ) (lam := lam) le_top hℓ_nonneg
      linarith [min_le_left (1 : ℝ) (ε / 4)]
    have hτ₁ : exitTime ∅ qTerm q₀ (hybridTrajFrom f α q₀ x₁ 0 σ_T) σ_T = ⊤ :=
      exitTime_eq_top_iff.mpr (by simp)
    have hτ₂ : exitTime ∅ qTerm q₀ (hybridTrajFrom f α q₀ x₂ 0 σ) σ = ⊤ :=
      exitTime_eq_top_iff.mpr (by simp)
    have hsp₁ := hybridCost_split ∅ qTerm hL₀ hf_cont hf_bound hf_lip hα hσ_T C hlam
      hℓ_uc.continuous.measurable hℓ_nonneg hℓ_bound hT0 (hτ₁ ▸ le_top)
    have htail₁_le : hybridCost ∅ qTerm f (fun r ↦ α (T + r)) (activeMode q₀ σ_T T)
        (hybridTrajFrom f α q₀ x₁ 0 σ_T T) (suffixSchedule T σ_T) ℓ C lam ≤ M_ℓ / lam := by
      rw [suffixSchedule_prefixSchedule]
      exact hybridCost_nil_le ∅ qTerm hL₀ hf_cont hf_bound hf_lip
        (hα.comp (measurable_const.add measurable_id)) _ _ C hlam
        hℓ_uc.continuous.measurable hℓ_nonneg hℓ_bound
    have hsp₂ := hybridCost_split ∅ qTerm hL₀ hf_cont hf_bound hf_lip hα hσ C hlam
      hℓ_uc.continuous.measurable hℓ_nonneg hℓ_bound hT0 (hτ₂ ▸ le_top)
    have hy_close : ∀ s ∈ Icc 0 T,
        ‖hybridTrajFrom f α q₀ x₁ 0 σ_T s - hybridTrajFrom f α q₀ x₂ 0 σ_T s‖ < δ₀ := fun s hs ↦ by
      have hgron : ‖hybridTrajFrom f α q₀ x₁ 0 σ_T s - hybridTrajFrom f α q₀ x₂ 0 σ_T s‖ ≤
          ‖x₁ - x₂‖ * Real.exp (L_f * s) := by
        simpa using norm_hybridTrajFrom_sub_le hL₀ hf_cont hf_bound hf_lip hα hσ_T x₁ x₂
          (t := s) hs.1
      have hexp_le : Real.exp (L_f * s) ≤ Real.exp (L_f * T) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs.2 hL₀)
      calc ‖hybridTrajFrom f α q₀ x₁ 0 σ_T s - hybridTrajFrom f α q₀ x₂ 0 σ_T s‖
          ≤ ‖x₁ - x₂‖ * Real.exp (L_f * T) :=
            hgron.trans (mul_le_mul_of_nonneg_left hexp_le (norm_nonneg _))
        _ < δ * Real.exp (L_f * T) := mul_lt_mul_of_pos_right
            (by simpa [dist_eq_norm] using hx₁₂) (Real.exp_pos _)
        _ = δ₀ := div_mul_cancel₀ δ₀ (Real.exp_pos _).ne'
    have hrun_diff : (∫ s in (0 : ℝ)..T, Real.exp (-lam * s) *
          ℓ (hybridTrajFrom f α q₀ x₁ 0 σ_T s)) -
        (∫ s in (0 : ℝ)..T, Real.exp (-lam * s) *
          ℓ (hybridTrajFrom f α q₀ x₂ 0 σ s)) ≤ η / lam := by
      have hi1 := intervalIntegrable_exp_neg_mul hlam hℓ_uc.continuous.measurable hℓ_nonneg hℓ_bound
        (continuousOn_hybridTrajFrom hL₀ hf_cont hf_bound hf_lip hα hσ_T x₁) hT0
      have hi2 := intervalIntegrable_exp_neg_mul hlam hℓ_uc.continuous.measurable hℓ_nonneg hℓ_bound
        (continuousOn_hybridTrajFrom hL₀ hf_cont hf_bound hf_lip hα hσ x₂) hT0
      have hi_exp : IntervalIntegrable (fun s : ℝ ↦ η * Real.exp (-lam * s)) volume 0 T :=
        (continuous_const.mul (Real.continuous_exp.comp
          (continuous_const.mul continuous_id))).intervalIntegrable 0 T
      rw [← intervalIntegral.integral_sub hi1 hi2]
      calc ∫ s in (0 : ℝ)..T, Real.exp (-lam * s) * ℓ (hybridTrajFrom f α q₀ x₁ 0 σ_T s) -
              Real.exp (-lam * s) * ℓ (hybridTrajFrom f α q₀ x₂ 0 σ s)
          ≤ ∫ s in (0 : ℝ)..T, η * Real.exp (-lam * s) :=
            intervalIntegral.integral_mono_on hT0 (hi1.sub hi2) hi_exp fun s hs ↦ by
              rw [← hpref₂ hs]
              have hdist_s : dist (hybridTrajFrom f α q₀ x₁ 0 σ_T s)
                  (hybridTrajFrom f α q₀ x₂ 0 σ_T s) < δ₁ := by
                rw [dist_eq_norm]; exact (hy_close s hs).trans_le (min_le_left _ _)
              have hlt := (abs_lt.mp (by simpa [Real.dist_eq] using hδ₁_spec hdist_s)).2
              nlinarith [Real.exp_pos (-lam * s)]
        _ = η * ∫ s in (0 : ℝ)..T, Real.exp (-lam * s) := intervalIntegral.integral_const_mul _ _
        _ ≤ η * (1 / lam) := mul_le_mul_of_nonneg_left (by
            have hle_Ioi : ∫ s in (0 : ℝ)..T, Real.exp (-lam * s) ≤
                ∫ s in Ioi (0 : ℝ), Real.exp (-lam * s) := by
              rw [intervalIntegral.integral_of_le hT0]
              exact setIntegral_mono_set (exp_neg_integrableOn_Ioi 0 hlam)
                (Eventually.of_forall fun s ↦ (Real.exp_pos _).le)
                (Eventually.of_forall fun _ hs ↦ hs.1)
            rwa [integral_exp_neg_Ioi hlam, ← one_div] at hle_Ioi) hη.le
        _ = η / lam := by ring
    have hsw_diff : switchingCostSum (hybridTrajFrom f α q₀ x₁ 0 σ_T) C lam (T : WithTop ℝ) q₀ σ_T -
        switchingCostSum (hybridTrajFrom f α q₀ x₂ 0 σ) C lam (T : WithTop ℝ) q₀ σ_T ≤
        (η / c₀) * B_sw := by
      have hsub := switchingCostSum_sub_le_of_bound (lam := lam)
        (y₁ := hybridTrajFrom f α q₀ x₂ 0 σ_T) (y₂ := hybridTrajFrom f α q₀ x₁ 0 σ_T)
        hc₀ hη.le hC_ge (fun s hs q₁ q₂ ↦ (abs_lt.mp (hδ₂_spec _ _ q₁ q₂
          ((hy_close s hs).trans_le (min_le_right _ _)))).2.le)
        le_rfl hσ_T (fun _ hp ↦ mem_prefixSchedule_le hp)
      rw [switchingCostSum_coe_eq_top (fun _ _ ↦ rfl) le_rfl hσ_T
            (fun _ hp ↦ mem_prefixSchedule_le hp),
        switchingCostSum_coe_eq_top hpref₂.symm le_rfl hσ_T (fun _ hp ↦ mem_prefixSchedule_le hp)]
      exact hsub.trans (mul_le_mul_of_nonneg_left hsw_bd (div_nonneg hη.le hc₀.le))
    have htail₂_nn := hybridCost_nonneg ∅ qTerm f (fun r ↦ α (T + r)) (activeMode q₀ σ T)
      (hybridTrajFrom f α q₀ x₂ 0 σ T) (suffixSchedule T σ) hℓ_nonneg hC_nn lam
    have hV₁_le := hybridValue_le_hybridCost ∅ qTerm f q₀ x₁ hℓ_nonneg hC_nn lam hα hαU hσ_T
    have hη_bd : η / lam + (η / c₀) * B_sw < ε / 4 := by
      rw [show η / lam + (η / c₀) * B_sw = η * (1 / lam + B_sw / c₀) by ring]
      dsimp only [η]
      have heq2 : (ε / 4 / (2 * (1 / lam + B_sw / c₀))) * (1 / lam + B_sw / c₀) = ε / 8 := by
        rw [div_eq_mul_inv, mul_inv, ← mul_assoc, mul_assoc (ε / 4 * 2⁻¹),
          inv_mul_cancel₀ hB_pos.ne']; ring
      linarith
    have hexp_mul_le : Real.exp (-lam * T) *
        hybridCost ∅ qTerm f (fun r ↦ α (T + r)) (activeMode q₀ σ_T T)
          (hybridTrajFrom f α q₀ x₁ 0 σ_T T) (suffixSchedule T σ_T) ℓ C lam < ε / 4 :=
      (mul_le_mul_of_nonneg_left htail₁_le (Real.exp_pos _).le).trans_lt (by linarith)
    have hexp_tail₂ := mul_nonneg (Real.exp_pos (-lam * T)).le htail₂_nn
    have hpp : prefixSchedule T σ_T = σ_T := by
      have hgo :
          ∀ τ : List (ℝ × Q), prefixSchedule T (prefixSchedule T τ) = prefixSchedule T τ := by
        intro τ; induction τ with
        | nil => simp
        | cons p τ' ih =>
            rcases p with ⟨s, q'⟩; rw [prefixSchedule_cons]
            split_ifs with h <;> simp [prefixSchedule_cons, h, ih]
      exact hgo σ
    dsimp only at hsp₁ hsp₂; rw [hpp] at hsp₁
    linarith [min_le_right (1 : ℝ) (ε / 4)]
  rw [Real.dist_eq, abs_lt]
  exact ⟨by have := h_one_side x₀ y₀ (by simpa [dist_comm] using hdist); linarith,
    h_one_side y₀ x₀ hdist⟩

end DPP

/-! ### QVI viscosity solutions -/

section QVIViscosity

variable {E A Q : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Viscosity subsolution predicate for the hybrid Bellman QVI
`max {lam * v q x + H(q, x, ∇ v q x), v q x - M v(q, x)} ≤ 0` on `Ω`. -/
def IsQVISubsol (P : Q → Set Q) (f : E → A → Q → E) (U : Set A) (ℓ : E → ℝ)
    (C : E → Q → Q → ℝ) (lam : ℝ) (Ω : Set E) (v : Q → E → ℝ) : Prop :=
  (∀ q, ∀ x ∈ Ω, v q x ≤ interventionOp P C v q x) ∧
    ∀ q, ∀ x ∈ Ω, ∀ φ : E → ℝ, ContDiffAt ℝ 2 φ x → TouchesFromAboveOn Ω (v q) φ x →
      lam * v q x + bellmanHam f U ℓ q x (∇ φ x) ≤ 0

/-- Definitional unfolding of `PaperLib.Dynamics.IsQVISubsol`. -/
theorem isQVISubsol_def (P : Q → Set Q) (f : E → A → Q → E) (U : Set A) (ℓ : E → ℝ)
    (C : E → Q → Q → ℝ) (lam : ℝ) (Ω : Set E) (v : Q → E → ℝ) :
    IsQVISubsol P f U ℓ C lam Ω v =
      ((∀ q, ∀ x ∈ Ω, v q x ≤ interventionOp P C v q x) ∧
        ∀ q, ∀ x ∈ Ω, ∀ φ : E → ℝ, ContDiffAt ℝ 2 φ x → TouchesFromAboveOn Ω (v q) φ x →
          lam * v q x + bellmanHam f U ℓ q x (∇ φ x) ≤ 0) := by
  rw [IsQVISubsol]

/-- Characterization of `PaperLib.Dynamics.IsQVISubsol`. -/
@[grind =]
theorem isQVISubsol_iff {P : Q → Set Q} {f : E → A → Q → E} {U : Set A} {ℓ : E → ℝ}
    {C : E → Q → Q → ℝ} {lam : ℝ} {Ω : Set E} {v : Q → E → ℝ} :
    IsQVISubsol P f U ℓ C lam Ω v ↔
      (∀ q, ∀ x ∈ Ω, v q x ≤ interventionOp P C v q x) ∧
        ∀ q, ∀ x ∈ Ω, ∀ φ : E → ℝ, ContDiffAt ℝ 2 φ x → TouchesFromAboveOn Ω (v q) φ x →
          lam * v q x + bellmanHam f U ℓ q x (∇ φ x) ≤ 0 := by
  rw [isQVISubsol_def]

/-- Viscosity supersolution predicate for the hybrid Bellman QVI
`max {lam * v q x + H(q, x, ∇ v q x), v q x - M v(q, x)} ≥ 0` on `Ω`. -/
def IsQVISupersol (P : Q → Set Q) (f : E → A → Q → E) (U : Set A) (ℓ : E → ℝ)
    (C : E → Q → Q → ℝ) (lam : ℝ) (Ω : Set E) (v : Q → E → ℝ) : Prop :=
  ∀ q, ∀ x ∈ Ω, v q x < interventionOp P C v q x →
    ∀ φ : E → ℝ, ContDiffAt ℝ 2 φ x → TouchesFromBelowOn Ω (v q) φ x →
      0 ≤ lam * v q x + bellmanHam f U ℓ q x (∇ φ x)

/-- Definitional unfolding of `PaperLib.Dynamics.IsQVISupersol`. -/
theorem isQVISupersol_def (P : Q → Set Q) (f : E → A → Q → E) (U : Set A) (ℓ : E → ℝ)
    (C : E → Q → Q → ℝ) (lam : ℝ) (Ω : Set E) (v : Q → E → ℝ) :
    IsQVISupersol P f U ℓ C lam Ω v =
      (∀ q, ∀ x ∈ Ω, v q x < interventionOp P C v q x →
        ∀ φ : E → ℝ, ContDiffAt ℝ 2 φ x → TouchesFromBelowOn Ω (v q) φ x →
          0 ≤ lam * v q x + bellmanHam f U ℓ q x (∇ φ x)) := by
  rw [IsQVISupersol]

/-- Characterization of `PaperLib.Dynamics.IsQVISupersol`. -/
@[grind =]
theorem isQVISupersol_iff {P : Q → Set Q} {f : E → A → Q → E} {U : Set A} {ℓ : E → ℝ}
    {C : E → Q → Q → ℝ} {lam : ℝ} {Ω : Set E} {v : Q → E → ℝ} :
    IsQVISupersol P f U ℓ C lam Ω v ↔
      ∀ q, ∀ x ∈ Ω, v q x < interventionOp P C v q x →
        ∀ φ : E → ℝ, ContDiffAt ℝ 2 φ x → TouchesFromBelowOn Ω (v q) φ x →
          0 ≤ lam * v q x + bellmanHam f U ℓ q x (∇ φ x) := by
  rw [isQVISupersol_def]

/-- Viscosity solution predicate for the hybrid Bellman QVI on `Ω`. -/
def IsQVISol (P : Q → Set Q) (f : E → A → Q → E) (U : Set A) (ℓ : E → ℝ)
    (C : E → Q → Q → ℝ) (lam : ℝ) (Ω : Set E) (v : Q → E → ℝ) : Prop :=
  IsQVISubsol P f U ℓ C lam Ω v ∧ IsQVISupersol P f U ℓ C lam Ω v

/-- Definitional unfolding of `PaperLib.Dynamics.IsQVISol`. -/
theorem isQVISol_def (P : Q → Set Q) (f : E → A → Q → E) (U : Set A) (ℓ : E → ℝ)
    (C : E → Q → Q → ℝ) (lam : ℝ) (Ω : Set E) (v : Q → E → ℝ) :
    IsQVISol P f U ℓ C lam Ω v =
      (IsQVISubsol P f U ℓ C lam Ω v ∧ IsQVISupersol P f U ℓ C lam Ω v) := by
  rw [IsQVISol]

/-- Characterization of `PaperLib.Dynamics.IsQVISol`. -/
@[simp, grind =]
theorem isQVISol_iff {P : Q → Set Q} {f : E → A → Q → E} {U : Set A} {ℓ : E → ℝ}
    {C : E → Q → Q → ℝ} {lam : ℝ} {Ω : Set E} {v : Q → E → ℝ} :
    IsQVISol P f U ℓ C lam Ω v ↔
      IsQVISubsol P f U ℓ C lam Ω v ∧ IsQVISupersol P f U ℓ C lam Ω v := by
  rw [isQVISol_def]

/-- Semijet bridge: any upper semijet `(p, X) ∈ upperSemijet Ω (v q) x` satisfies the
QVI subsolution inequality via the smooth quadratic test function from `TauCeti.PDE`. -/
theorem IsQVISubsol.le_of_mem_upperSemijet {P : Q → Set Q}
    {f : E → A → Q → E} {U : Set A} {ℓ : E → ℝ} {C : E → Q → Q → ℝ} {lam : ℝ}
    {Ω : Set E} {v : Q → E → ℝ} (hv : IsQVISubsol P f U ℓ C lam Ω v) {q : Q}
    {x p : E} {X : E →L[ℝ] E} (hx : x ∈ Ω) (hq : (p, X) ∈ upperSemijet Ω (v q) x) :
    lam * v q x + bellmanHam f U ℓ q x p ≤ 0 := by
  obtain ⟨hcd, hst, hgrad, _⟩ := strictTouchesFromAboveOn_quadratic_of_mem_upperSemijet hq one_pos
  have hres := (isQVISubsol_iff.mp hv).2 q x hx _ (hcd.contDiffAt.of_le (by simp))
    hst.touchesFromAboveOn
  rwa [hgrad] at hres

/-- Semijet bridge: any lower semijet `(p, X) ∈ lowerSemijet Ω (v q) x` satisfies the
QVI supersolution inequality whenever `v q x < interventionOp P C v q x`. -/
theorem IsQVISupersol.le_of_mem_lowerSemijet {P : Q → Set Q}
    {f : E → A → Q → E} {U : Set A} {ℓ : E → ℝ} {C : E → Q → Q → ℝ} {lam : ℝ}
    {Ω : Set E} {v : Q → E → ℝ} (hv : IsQVISupersol P f U ℓ C lam Ω v) {q : Q}
    {x p : E} {X : E →L[ℝ] E} (hx : x ∈ Ω) (hlt : v q x < interventionOp P C v q x)
    (hq : (p, X) ∈ lowerSemijet Ω (v q) x) :
    0 ≤ lam * v q x + bellmanHam f U ℓ q x p := by
  obtain ⟨hcd, hst, hgrad, _⟩ := strictTouchesFromBelowOn_quadratic_of_mem_lowerSemijet hq one_pos
  have hres := (isQVISupersol_iff.mp hv) q x hx hlt _ (hcd.contDiffAt.of_le (by simp))
    hst.touchesFromBelowOn
  rwa [hgrad] at hres

end QVIViscosity

section QVIProofs

variable {E A Q : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [SecondCountableTopology E]
  [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace A] [MeasurableSpace A] [BorelSpace A]

private lemma integral_hasDerivWithinAt_right_zero {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] {g : ℝ → F} (hg_cont : ContinuousOn g (Ici 0)) :
    HasDerivWithinAt (fun t ↦ ∫ s in (0 : ℝ)..t, g s) (g 0) (Ici 0) 0 :=
  intervalIntegral.integral_hasDerivWithinAt_right (s := Ici 0) (t := Ioi 0)
    IntervalIntegrable.refl
    ((hg_cont.mono Ioi_subset_Ici_self).stronglyMeasurableAtFilter_nhdsWithin measurableSet_Ioi 0)
    ((hg_cont 0 le_rfl).mono_left (nhdsWithin_mono 0 Ioi_subset_Ici_self))

private lemma hasDerivWithinAt_flowSegment_right {f : E → A → Q → E} {M_f L_f : ℝ}
    (hL₀ : 0 ≤ L_f) (hf_cont : ∀ q, Continuous (fun p : E × A ↦ f p.1 p.2 q))
    (hf_bound : ∀ x a q, ‖f x a q‖ ≤ M_f)
    (hf_lip : ∀ x y a q, ‖f x a q - f y a q‖ ≤ L_f * ‖x - y‖)
    (a : A) (q : Q) (x₀ : E) :
    HasDerivWithinAt (flowSegment f (fun _ ↦ a) q x₀ 0) (f x₀ a q) (Ici 0) 0 := by
  let y := flowSegment f (fun _ ↦ a) q x₀ 0
  let g : ℝ → E := fun s ↦ f (y s) a q
  have hy_cont : ContinuousOn y (Ici 0) :=
    continuousOn_flowSegment hL₀ hf_cont hf_bound hf_lip measurable_const q x₀ 0
  have hg_cont : ContinuousOn g (Ici 0) :=
    (hf_cont q).comp_continuousOn (hy_cont.prodMk continuousOn_const)
  have hderiv_int : HasDerivWithinAt (fun t ↦ x₀ + ∫ s in (0 : ℝ)..t, g s) (g 0) (Ici 0) 0 := by
    simpa using (integral_hasDerivWithinAt_right_zero hg_cont).const_add x₀
  have hev : y =ᶠ[𝓝[Ici (0 : ℝ)] 0] fun t ↦ x₀ + ∫ s in (0 : ℝ)..t, g s := by
    refine eventually_of_mem (Icc_mem_nhdsGE zero_lt_one) fun t ht ↦ ?_
    exact flowSegment_eq_add_intervalIntegral hL₀ hf_cont hf_bound hf_lip measurable_const q x₀ ht.1
  have hres := hderiv_int.congr_of_eventuallyEq hev (by simp [y, flowSegment_self])
  simpa [g, y, flowSegment_self] using hres

/-- **QVI Viscosity Subsolution Theorem**: on any open `Ω ⊆ targetᶜ`, `hybridValue` is a
viscosity subsolution of the hybrid Bellman QVI. -/
theorem isQVISubsol_hybridValue {P : Q → Set Q} {target Ω : Set E} (qTerm : Q)
    {f : E → A → Q → E} {M_f L_f : ℝ} (hL₀ : 0 ≤ L_f)
    (hf_cont : ∀ q, Continuous (fun p : E × A ↦ f p.1 p.2 q))
    (hf_bound : ∀ x a q, ‖f x a q‖ ≤ M_f)
    (hf_lip : ∀ x y a q, ‖f x a q - f y a q‖ ≤ L_f * ‖x - y‖)
    {U : Set A} (hU : U.Nonempty) {ℓ : E → ℝ} {C : E → Q → Q → ℝ} {lam M_ℓ : ℝ}
    (hlam : 0 < lam) (hℓ_cont : Continuous ℓ) (hℓ_nonneg : ∀ x, 0 ≤ ℓ x)
    (hℓ_bound : ∀ x, ℓ x ≤ M_ℓ) (hC_nonneg : ∀ x q₁ q₂, 0 ≤ C x q₁ q₂)
    (hΩ_open : IsOpen Ω) (hΩ_sub : Ω ⊆ targetᶜ) :
    IsQVISubsol P f U ℓ C lam Ω
      (fun q x ↦ hybridValue P target qTerm f U q x ℓ C lam) := by
  let v := fun q x ↦ hybridValue P target qTerm f U q x ℓ C lam
  rw [isQVISubsol_iff]
  refine ⟨fun q x _ ↦ hybridValue_le_intervention target qTerm f hU q x hℓ_nonneg hC_nonneg lam,
    fun q₀ x₀ hx₀ φ hφ htouch ↦ ?_⟩
  rw [touchesFromAboveOn_iff] at htouch
  rw [add_comm, ← le_neg_iff_add_nonpos_right, bellmanHam_le_iff hU hf_bound]
  intro a ha
  obtain ⟨r₁, hr₁, hball_Ω⟩ := Metric.isOpen_iff.mp hΩ_open x₀ hx₀
  obtain ⟨r₂, hr₂, hball_touch⟩ := Metric.eventually_nhds_iff.mp
    (eventually_nhdsWithin_iff.mp htouch.2.2)
  set r : ℝ := min r₁ r₂
  have hr : 0 < r := lt_min hr₁ hr₂
  let y := flowSegment f (fun _ ↦ a) q₀ x₀ 0
  have hy_cont : ContinuousOn y (Ici 0) :=
    continuousOn_flowSegment hL₀ hf_cont hf_bound hf_lip measurable_const q₀ x₀ 0
  have hy_eq : ∀ t, 0 ≤ t → hybridTrajFrom f (fun _ ↦ a) q₀ x₀ 0 [] t = y t := fun t _ ↦ by
    simp [y, hybridTrajFrom_nil]
  have hy_d : HasDerivWithinAt y (f x₀ a q₀) (Ici 0) 0 :=
    hasDerivWithinAt_flowSegment_right hL₀ hf_cont hf_bound hf_lip a q₀ x₀
  have hφ_comp : HasDerivWithinAt (fun t ↦ φ (y t)) ⟪∇ φ x₀, f x₀ a q₀⟫_ℝ (Ici 0) 0 := by
    have hfd : HasFDerivAt φ (InnerProductSpace.toDual ℝ E (∇ φ x₀)) (y 0) := by
      rw [show y 0 = x₀ from flowSegment_self _ _ _ _ _]
      exact (hφ.differentiableAt (by simp)).hasGradientAt.hasFDerivAt
    exact (hfd.comp_hasDerivWithinAt 0 hy_d).congr_deriv (by simp)
  have hφ_tend : Tendsto (fun t : ℝ ↦ t⁻¹ * (φ (y t) - φ x₀)) (𝓝[>] 0)
      (𝓝 ⟪∇ φ x₀, f x₀ a q₀⟫_ℝ) := by
    have hs := (hasDerivWithinAt_iff_tendsto_slope.mp hφ_comp).mono_left
      (nhdsWithin_mono 0 (fun _ hx ↦ ⟨(le_of_lt hx), ne_of_gt hx⟩ : Ioi (0 : ℝ) ⊆ Ici 0 \ {0}))
    rwa [show slope (fun t ↦ φ (y t)) 0 = fun t ↦ t⁻¹ * (φ (y t) - φ x₀) by
      ext t; rw [slope_def_field, sub_zero, show y 0 = x₀ from flowSegment_self _ _ _ _ _,
        div_eq_inv_mul]] at hs
  let g : ℝ → ℝ := fun s ↦ Real.exp (-lam * s) * ℓ (y s)
  have hg_cont : ContinuousOn g (Ici 0) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
      (hℓ_cont.comp_continuousOn hy_cont)
  have hg_deriv := integral_hasDerivWithinAt_right_zero hg_cont
  have hg_tend : Tendsto (fun t : ℝ ↦ t⁻¹ * ∫ s in (0 : ℝ)..t, g s) (𝓝[>] 0) (𝓝 (ℓ x₀)) := by
    have hs := (hasDerivWithinAt_iff_tendsto_slope.mp hg_deriv).mono_left
      (nhdsWithin_mono 0 (fun _ hx ↦ ⟨(le_of_lt hx), ne_of_gt hx⟩ : Ioi (0 : ℝ) ⊆ Ici 0 \ {0}))
    rwa [show slope (fun t ↦ ∫ s in (0 : ℝ)..t, g s) 0 = fun t ↦ t⁻¹ * ∫ s in (0 : ℝ)..t, g s by
      ext t; simp [slope_def_field, div_eq_inv_mul],
      show g 0 = ℓ x₀ by simp [g, y, flowSegment_self]] at hs
  have hexp_deriv : HasDerivAt (fun t : ℝ ↦ Real.exp (-lam * t)) (-lam) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (-lam)).exp
  have hexp_tend : Tendsto (fun t : ℝ ↦ t⁻¹ * (Real.exp (-lam * t) - 1)) (𝓝[>] 0) (𝓝 (-lam)) := by
    have hs := (hasDerivAt_iff_tendsto_slope_zero.mp hexp_deriv).mono_left
      (nhdsWithin_mono 0 (fun _ hx ↦ ne_of_gt (Set.mem_Ioi.mp hx)))
    simpa [smul_eq_mul] using hs
  have hexp_cont : Tendsto (fun t : ℝ ↦ Real.exp (-lam * t)) (𝓝[>] 0) (𝓝 1) := by
    simpa using hexp_deriv.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hlim : Tendsto (fun t : ℝ ↦ t⁻¹ * (∫ s in (0 : ℝ)..t, g s) +
      Real.exp (-lam * t) * (t⁻¹ * (φ (y t) - φ x₀)) +
      (t⁻¹ * (Real.exp (-lam * t) - 1)) * v q₀ x₀) (𝓝[>] 0)
      (𝓝 (ℓ x₀ + 1 * ⟪∇ φ x₀, f x₀ a q₀⟫_ℝ + (-lam) * v q₀ x₀)) :=
    (hg_tend.add (hexp_cont.mul hφ_tend)).add (hexp_tend.mul_const _)
  have hge0 : 0 ≤ ℓ x₀ + 1 * ⟪∇ φ x₀, f x₀ a q₀⟫_ℝ + (-lam) * v q₀ x₀ := by
    refine ge_of_tendsto hlim ?_
    have hT : 0 < r / (|M_f| + 1) := div_pos hr (by positivity)
    filter_upwards [self_mem_nhdsWithin, Ioo_mem_nhdsGT hT] with t ht htIoo
    have ht0 : 0 < t := ht
    have hball : ∀ s ∈ Icc 0 t, y s ∈ ball x₀ r := fun s hs ↦ by
      rw [mem_ball, dist_eq_norm]
      have hpos : (0 : ℝ) < |M_f| + 1 := by positivity
      calc ‖y s - x₀‖ ≤ M_f * (s - 0) :=
            norm_flowSegment_sub_init_le hL₀ hf_cont hf_bound hf_lip measurable_const q₀ x₀ hs.1
        _ ≤ |M_f| * t := by
            rw [sub_zero]; exact mul_le_mul (le_abs_self M_f) hs.2 hs.1 (abs_nonneg _)
        _ ≤ (|M_f| + 1) * t := mul_le_mul_of_nonneg_right (by linarith) ht0.le
        _ < (|M_f| + 1) * (r / (|M_f| + 1)) := mul_lt_mul_of_pos_left htIoo.2 hpos
        _ = r := mul_div_cancel₀ r hpos.ne'
    have hno : ∀ s ∈ Ico 0 t, ¬ (hybridTrajFrom f (fun _ ↦ a) q₀ x₀ 0 [] s ∈ target ∧
        activeMode q₀ [] s = qTerm) := fun s hs ⟨hmem, _⟩ ↦ by
      have hyt := hball s (Ico_subset_Icc_self hs)
      rw [hy_eq s hs.1] at hmem
      exact hΩ_sub (hball_Ω (mem_of_mem_of_subset hyt (ball_subset_ball (min_le_left _ _)))) hmem
    have hdpp := hybridValue_dpp_le target qTerm hL₀ hf_cont hf_bound hf_lip hU
      measurable_const (fun _ ↦ ha) (by simp : IsPermittedSchedule P 0 q₀ []) C hlam
      hℓ_cont.measurable hℓ_nonneg hℓ_bound hC_nonneg ht0.le (by simp) hno
    simp only [finalMode_nil, switchingCostSum_nil, add_zero] at hdpp
    have hyt_ball := hball t ⟨ht0.le, le_rfl⟩
    have hyt_Ω : y t ∈ Ω :=
      hball_Ω (mem_of_mem_of_subset hyt_ball (ball_subset_ball (min_le_left _ _)))
    have hyt_le : v q₀ (y t) ≤ φ (y t) :=
      hball_touch (mem_of_mem_of_subset hyt_ball (ball_subset_ball (min_le_right _ _))) hyt_Ω
    have hint_eq : ∫ s in (0 : ℝ)..t,
          Real.exp (-lam * s) * ℓ (hybridTrajFrom f (fun _ ↦ a) q₀ x₀ 0 [] s) =
        ∫ s in (0 : ℝ)..t, g s :=
      intervalIntegral.integral_congr fun s hs ↦ by
        rw [uIcc_of_le ht0.le] at hs; rw [hy_eq s hs.1]
    rw [hint_eq, hy_eq t ht0.le] at hdpp
    have hmul := mul_le_mul_of_nonneg_left hyt_le (Real.exp_pos (-lam * t)).le
    have hstep : 0 ≤ (∫ s in (0 : ℝ)..t, g s) + Real.exp (-lam * t) * (φ (y t) - φ x₀) +
        (Real.exp (-lam * t) - 1) * v q₀ x₀ := by
      have hφx : φ x₀ = v q₀ x₀ := htouch.2.1.symm
      rw [mul_sub, hφx]; dsimp only [v] at hmul ⊢; linarith only [hdpp, hmul]
    have hdiv := mul_nonneg (inv_nonneg.mpr ht0.le) hstep
    convert hdiv using 1; ring
  linarith

private lemma mem_of_mem_prefixSchedule {t : ℝ} {σ : List (ℝ × Q)} {p : ℝ × Q}
    (hp : p ∈ prefixSchedule t σ) : p ∈ σ := by
  induction σ with
  | nil => simp at hp
  | cons a σ' ih =>
      classical
      rw [prefixSchedule_cons] at hp; split_ifs at hp with h
      · rcases List.mem_cons.mp hp with rfl | hp'
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (ih hp')
      · simp at hp

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E] in
private lemma prefixSchedule_sim_lower_bound {P : Q → Set Q} (C : E → Q → Q → ℝ) (v : Q → E → ℝ)
    (lam s₁ : ℝ) (q₀ : Q) (y : ℝ → E) (σ₁ : List (ℝ × Q))
    (hσ₁ : IsPermittedSchedule P 0 q₀ σ₁) (hs₁_eq : ∀ p ∈ σ₁, p.1 = s₁) (hne : σ₁ ≠ [])
    (hv_jump : ∀ q q', q' ∈ P q → v q (y s₁) ≤ C (y s₁) q q' + v q' (y s₁))
    (hbdd : ∀ q, BddBelow ((fun r ↦ C (y s₁) q r + v r (y s₁)) '' P q)) :
    Real.exp (-lam * s₁) * interventionOp P C v q₀ (y s₁) ≤
      switchingCostSum y C lam (s₁ : WithTop ℝ) q₀ σ₁ +
        Real.exp (-lam * s₁) * v (finalMode q₀ σ₁) (y s₁) := by
  cases σ₁ with
  | nil => exact False.elim (hne rfl)
  | cons p σ' =>
      rcases p with ⟨s, q'⟩
      have hs : s = s₁ := hs₁_eq (s, q') List.mem_cons_self
      subst hs
      rw [isPermittedSchedule_cons] at hσ₁
      have h_rest : ∀ (q : Q) (τ : List (ℝ × Q)), IsPermittedSchedule P s q τ →
          (∀ r ∈ τ, r.1 = s) →
          Real.exp (-lam * s) * v q (y s) ≤ switchingCostSum y C lam (s : WithTop ℝ) q τ +
            Real.exp (-lam * s) * v (finalMode q τ) (y s) := by
        intro q τ hτ hτ_eq
        induction τ generalizing q with
        | nil => simp
        | cons r τ' ih =>
            rcases r with ⟨u, q''⟩
            have hu : u = s := hτ_eq (u, q'') List.mem_cons_self
            subst hu
            rw [isPermittedSchedule_cons] at hτ
            simp only [switchingCostSum_cons, le_rfl, ↓reduceIte, finalMode_cons]
            have hih := ih q'' hτ.2.2 (fun z hz ↦ hτ_eq z (List.mem_cons_of_mem _ hz))
            have hmul := mul_le_mul_of_nonneg_left (hv_jump q q'' hτ.2.1)
              (Real.exp_pos (-lam * u)).le
            linarith
      have htail := h_rest q' σ' hσ₁.2.2 (fun z hz ↦ hs₁_eq z (List.mem_cons_of_mem _ hz))
      simp only [switchingCostSum_cons, le_rfl, ↓reduceIte, finalMode_cons]
      have hmul := mul_le_mul_of_nonneg_left (interventionOp_le_add hσ₁.2.1 (hbdd q₀))
        (Real.exp_pos (-lam * s)).le
      linarith

/-- **QVI Viscosity Supersolution Theorem**: on any open `Ω ⊆ targetᶜ`, `hybridValue` is a
viscosity supersolution of the hybrid Bellman QVI when `Q` is finite, `C` is continuous in `x`,
and `hybridValue` is continuous on `Ω`. -/
theorem isQVISupersol_hybridValue [Finite Q] {P : Q → Set Q} {target Ω : Set E} (qTerm : Q)
    {f : E → A → Q → E} {M_f L_f : ℝ} (hL₀ : 0 ≤ L_f)
    (hf_cont : ∀ q, Continuous (fun p : E × A ↦ f p.1 p.2 q))
    (hf_bound : ∀ x a q, ‖f x a q‖ ≤ M_f)
    (hf_lip : ∀ x y a q, ‖f x a q - f y a q‖ ≤ L_f * ‖x - y‖)
    {U : Set A} (hU : U.Nonempty) {ℓ : E → ℝ} {C : E → Q → Q → ℝ} {lam M_ℓ : ℝ}
    (hlam : 0 < lam) (hℓ_cont : Continuous ℓ) (hℓ_nonneg : ∀ x, 0 ≤ ℓ x)
    (hℓ_bound : ∀ x, ℓ x ≤ M_ℓ) (hC_nonneg : ∀ x q₁ q₂, 0 ≤ C x q₁ q₂)
    (hC_cont : ∀ q₁ q₂, Continuous (fun x ↦ C x q₁ q₂))
    (hΩ_open : IsOpen Ω) (hΩ_sub : Ω ⊆ targetᶜ)
    (hv_cont : ∀ q, ContinuousOn (fun x ↦ hybridValue P target qTerm f U q x ℓ C lam) Ω) :
    IsQVISupersol P f U ℓ C lam Ω
      (fun q x ↦ hybridValue P target qTerm f U q x ℓ C lam) := by
  let v := fun q x ↦ hybridValue P target qTerm f U q x ℓ C lam
  rw [isQVISupersol_iff]
  intro q₀ x₀ hx₀ hlt φ hφ htouch
  rw [touchesFromBelowOn_iff] at htouch
  set gap : ℝ := (interventionOp P C v q₀ x₀ - v q₀ x₀) / 4
  have hgap : 0 < gap := by
    have : v q₀ x₀ < interventionOp P C v q₀ x₀ := hlt; dsimp only [gap]; linarith
  have hjump : ∀ y q₁ q₂, q₂ ∈ P q₁ → v q₁ y ≤ C y q₁ q₂ + v q₂ y := fun y q₁ q₂ hq₂ ↦
    hybridValue_le_add_of_mem target qTerm f hU hq₂ y hℓ_nonneg hC_nonneg lam
  have hbdd_M : ∀ y q, BddBelow ((fun r ↦ C y q r + v r y) '' P q) := fun y q ↦
    ⟨0, fun _ ⟨r, _, hr⟩ ↦ hr ▸ add_nonneg (hC_nonneg _ _ _)
      (hybridValue_nonneg P target qTerm f hU r y hℓ_nonneg hC_nonneg lam)⟩
  obtain ⟨rΩ, hrΩ, hball_Ω⟩ := Metric.isOpen_iff.mp hΩ_open x₀ hx₀
  obtain ⟨rt, hrt, hball_touch⟩ := Metric.eventually_nhds_iff.mp
    (eventually_nhdsWithin_iff.mp htouch.2.2)
  have hM_cont : ∃ rM > 0, rM ≤ min rΩ rt ∧
      ∀ y ∈ ball x₀ rM, ∀ q₁ ∈ P q₀, interventionOp P C v q₀ x₀ - gap ≤ C y q₀ q₁ + v q₁ y := by
    by_cases hPne : (P q₀).Nonempty
    · have h_each : ∀ q₁ : Q, ∃ δ_q > 0, ∀ y ∈ ball x₀ δ_q,
          |C y q₀ q₁ - C x₀ q₀ q₁| < gap / 2 ∧
            (y ∈ Ω → |v q₁ y - v q₁ x₀| < gap / 2) := fun q₁ ↦ by
        obtain ⟨d₁, hd₁, h1⟩ := Metric.continuousAt_iff.mp ((hC_cont q₀ q₁).continuousAt (x := x₀))
          (gap / 2) (by positivity)
        have hv1 := (hv_cont q₁ x₀ hx₀).tendsto
        rw [Metric.tendsto_nhdsWithin_nhds] at hv1
        obtain ⟨d₂, hd₂, h2⟩ := hv1 (gap / 2) (by positivity)
        exact ⟨min d₁ d₂, lt_min hd₁ hd₂, fun y hy ↦
          ⟨h1 (mem_of_mem_of_subset hy (ball_subset_ball (min_le_left _ _))), fun hyΩ ↦
            h2 hyΩ (mem_of_mem_of_subset hy (ball_subset_ball (min_le_right _ _)))⟩⟩
      choose d_q hd_q hd_spec using h_each
      let _ := Fintype.ofFinite Q
      let r_min := Finset.univ.inf' ⟨q₀, Finset.mem_univ _⟩ d_q
      have hr_min : 0 < r_min := (Finset.lt_inf'_iff _).2 fun q _ ↦ hd_q q
      refine ⟨min (min rΩ rt) r_min, lt_min (lt_min hrΩ hrt) hr_min, min_le_left _ _,
        fun y hy q₁ hq₁ ↦ ?_⟩
      have hy_Ω : y ∈ Ω := hball_Ω (mem_of_mem_of_subset hy (ball_subset_ball
        ((min_le_left _ _).trans (min_le_left _ _))))
      have hy_dq : y ∈ ball x₀ (d_q q₁) := mem_of_mem_of_subset hy (ball_subset_ball
        ((min_le_right _ _).trans (Finset.inf'_le d_q (Finset.mem_univ q₁))))
      have hsp := hd_spec q₁ y hy_dq
      linarith only [(abs_lt.mp hsp.1).1, (abs_lt.mp (hsp.2 hy_Ω)).1,
        interventionOp_le_add hq₁ (hbdd_M x₀ q₀)]
    · exact ⟨min rΩ rt, lt_min hrΩ hrt, le_rfl, fun _ _ q₁ hq₁ ↦ False.elim (hPne ⟨q₁, hq₁⟩)⟩
  rcases hM_cont with ⟨rM, hrM, hrM_le, hM_lower⟩
  suffices h_eps : ∀ ρ > 0, 0 ≤ lam * v q₀ x₀ + bellmanHam f U ℓ q₀ x₀ (∇ φ x₀) +
      (8 + |M_f|) * ρ by
    by_contra hneg; push Not at hneg
    set A₀ := -(lam * v q₀ x₀ + bellmanHam f U ℓ q₀ x₀ (∇ φ x₀))
    have hA₀ : 0 < A₀ := by dsimp only [A₀]; linarith only [hneg]
    set B₀ := 8 + |M_f|
    have hB₀ : 0 < B₀ := by positivity
    have h1 := h_eps (A₀ / (2 * B₀)) (by positivity)
    have heq : B₀ * (A₀ / (2 * B₀)) = A₀ / 2 := by field_simp [hB₀.ne']
    dsimp only [A₀, B₀] at h1 heq hA₀; linarith only [h1, heq, hA₀]
  intro ρ hρ
  have hφ_fd : HasFDerivAt φ (InnerProductSpace.toDual ℝ E (∇ φ x₀)) x₀ :=
    (hφ.differentiableAt (by simp)).hasGradientAt.hasFDerivAt
  obtain ⟨rφ, hrφ, hball_φ⟩ := Metric.eventually_nhds_iff.mp
    ((hasFDerivAt_iff_isLittleO.mp hφ_fd).bound hρ)
  obtain ⟨rℓ, hrℓ, hball_ℓ⟩ := Metric.continuousAt_iff.mp (hℓ_cont.continuousAt (x := x₀)) ρ hρ
  set r := min rM (min rφ rℓ)
  have hr : 0 < r := lt_min hrM (lt_min hrφ hrℓ)
  have hexp_lim : Tendsto (fun t : ℝ ↦ Real.exp (-lam * t) * (interventionOp P C v q₀ x₀ - gap))
      (𝓝 0) (𝓝 (interventionOp P C v q₀ x₀ - gap)) := by
    have h0 : Continuous (fun t : ℝ ↦ Real.exp (-lam * t) * (interventionOp P C v q₀ x₀ - gap)) :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul continuous_const
    simpa using h0.tendsto 0
  obtain ⟨r_e, hr_e, hball_e⟩ := Metric.eventually_nhds_iff.mp
    (hexp_lim.eventually (Ioi_mem_nhds (a := v q₀ x₀ + gap)
      (by have hlt' : v q₀ x₀ < interventionOp P C v q₀ x₀ := hlt
          dsimp only [gap, v]; linarith only [hlt'])))
  have hexp1_lim : Tendsto (fun t : ℝ ↦ t⁻¹ * (1 - Real.exp (-lam * t))) (𝓝[>] 0) (𝓝 lam) := by
    have hd : HasDerivAt (fun t : ℝ ↦ -Real.exp (-lam * t)) lam 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (-lam)).exp.fun_neg
    have hs := (hasDerivAt_iff_tendsto_slope_zero.mp hd).mono_left
      (nhdsWithin_mono 0 (fun _ hx ↦ ne_of_gt (Set.mem_Ioi.mp hx)))
    simpa [smul_eq_mul, sub_eq_add_neg, add_comm] using hs
  obtain ⟨r_lam, hr_lam, hball_lam⟩ := Metric.eventually_nhds_iff.mp
    (eventually_nhdsWithin_iff.mp (hexp1_lim.eventually
      (Metric.ball_mem_nhds lam (by positivity : (0 : ℝ) < ρ / (|v q₀ x₀| + 1)))))
  have hexp_pos1 : ∃ t > 0, t < r / (|M_f| + 1) ∧ t < r_e ∧ t < r_lam ∧
      L_f * (|M_f| + 1) * ‖∇ φ x₀‖ * t < ρ ∧
      (Real.exp (lam * t) - 1) * (lam * |v q₀ x₀|) < ρ ∧ Real.exp (lam * t) ≤ 2 := by
    have hL_pos : 0 < L_f * (|M_f| + 1) * ‖∇ φ x₀‖ + 1 := by positivity
    have h1 : Tendsto (fun t : ℝ ↦ (Real.exp (lam * t) - 1) * (lam * |v q₀ x₀|)) (𝓝 0) (𝓝 0) := by
      have h1' : Tendsto (fun t : ℝ ↦ (Real.exp (lam * t) - 1) * (lam * |v q₀ x₀|)) (𝓝 0)
          (𝓝 ((Real.exp (lam * 0) - 1) * (lam * |v q₀ x₀|))) :=
        (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).sub
          continuous_const).mul continuous_const).tendsto 0
      simpa using h1'
    obtain ⟨r_l, hr_l, hball_l⟩ := Metric.eventually_nhds_iff.mp (h1.eventually (gt_mem_nhds hρ))
    have h2 : Tendsto (fun t : ℝ ↦ Real.exp (lam * t)) (𝓝 0) (𝓝 1) := by
      have h2' : Tendsto (fun t : ℝ ↦ Real.exp (lam * t)) (𝓝 0) (𝓝 (Real.exp (lam * 0))) :=
        (Real.continuous_exp.comp (continuous_const.mul continuous_id)).tendsto 0
      simpa using h2'
    obtain ⟨r_2, hr_2, hball_2⟩ :=
      Metric.eventually_nhds_iff.mp (h2.eventually (gt_mem_nhds one_lt_two))
    set t_min := min (min (r / (|M_f| + 1)) r_e)
      (min r_lam (min (ρ / (L_f * (|M_f| + 1) * ‖∇ φ x₀‖ + 1)) (min r_l r_2)))
    have ht_min : 0 < t_min := lt_min (lt_min (div_pos hr (by positivity)) hr_e)
      (lt_min hr_lam (lt_min (div_pos hρ hL_pos) (lt_min hr_l hr_2)))
    refine ⟨t_min / 2, by positivity,
      (half_lt_self ht_min).trans_le ((min_le_left _ _).trans (min_le_left _ _)),
      (half_lt_self ht_min).trans_le ((min_le_left _ _).trans (min_le_right _ _)),
      (half_lt_self ht_min).trans_le ((min_le_right _ _).trans (min_le_left _ _)), ?_, ?_, ?_⟩
    · have ht_lt := (half_lt_self ht_min).trans_le ((min_le_right _ _).trans
        ((min_le_right _ _).trans (min_le_left _ _)))
      have hmul := mul_lt_mul_of_pos_left ht_lt hL_pos
      rw [mul_div_cancel₀ ρ hL_pos.ne'] at hmul; nlinarith only [hmul, half_pos ht_min]
    · exact hball_l (by
        rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)]
        exact (half_lt_self ht_min).trans_le ((min_le_right _ _).trans
          ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))))
    · exact (hball_2 (by
        rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)]
        exact (half_lt_self ht_min).trans_le ((min_le_right _ _).trans
          ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))))).le
  rcases hexp_pos1 with ⟨t, ht0, htr, htre, htr_lam, ht_lip, ht_expv, ht_exp2⟩
  obtain ⟨α, σ, hα, hαU, hσ, hcost_lt⟩ := exists_admissible_hybridCost_lt (P := P)
    (target := target) (qTerm := qTerm) (f := f) hU (q₀ := q₀) (x₀ := x₀) hℓ_nonneg hC_nonneg
    lam (lt_min (half_pos hgap) (mul_pos hρ ht0))
  let y := hybridTrajFrom f α q₀ x₀ 0 σ
  have hy_ball : ∀ s ∈ Icc 0 t, y s ∈ ball x₀ r := fun s hs ↦ by
    rw [mem_ball, dist_eq_norm]; have hpos : (0 : ℝ) < |M_f| + 1 := by positivity
    calc ‖y s - x₀‖ ≤ M_f * (s - 0) :=
          norm_hybridTrajFrom_sub_init_le hL₀ hf_cont hf_bound hf_lip hα hσ hs.1
      _ ≤ |M_f| * t := by rw [sub_zero]; exact mul_le_mul (le_abs_self _) hs.2 hs.1 (abs_nonneg _)
      _ ≤ (|M_f| + 1) * t := mul_le_mul_of_nonneg_right (by linarith) ht0.le
      _ < (|M_f| + 1) * (r / (|M_f| + 1)) := mul_lt_mul_of_pos_left htr hpos
      _ = r := mul_div_cancel₀ r hpos.ne'
  have hno_exit : ∀ s ∈ Icc 0 t, y s ∉ target := fun s hs hmem ↦
    hΩ_sub (hball_Ω (mem_of_mem_of_subset (hy_ball s hs)
      (ball_subset_ball ((min_le_left _ _).trans (hrM_le.trans (min_le_left _ _)))))) hmem
  have hτ_ge : (t : WithTop ℝ) ≤ exitTime target qTerm q₀ y σ := by
    classical
    rw [exitTime_def]; dsimp only
    split_ifs with hs
    · rw [WithTop.coe_le_coe]
      refine le_csInf hs fun s ⟨hs0, hmem, _⟩ ↦ ?_
      by_contra hlt_s; exact hno_exit s ⟨hs0, (not_le.mp hlt_s).le⟩ hmem
    · exact le_top
  have hpref_nil : prefixSchedule t σ = [] := by
    by_contra hne
    have h_first : ∃ s₁ q₁, (∀ p ∈ prefixSchedule s₁ σ, p.1 = s₁) ∧ 0 ≤ s₁ ∧ s₁ ≤ t ∧
        q₁ ∈ P q₀ ∧ prefixSchedule s₁ σ ≠ [] := by
      cases σ with
      | nil => simp at hne
      | cons p σ' =>
          rcases p with ⟨s₁, q₁⟩
          rw [prefixSchedule_cons] at hne
          have hs₁_le : s₁ ≤ t := by by_contra hn; simp [hn] at hne
          rw [isPermittedSchedule_cons] at hσ
          refine ⟨s₁, q₁, ?_, hσ.1, hs₁_le, hσ.2.1, ?_⟩
          · intro p hp
            have hmem_s := mem_of_mem_prefixSchedule (t := s₁) (σ := (s₁, q₁) :: σ') hp
            rcases List.mem_cons.mp hmem_s with rfl | hp'
            · rfl
            · exact le_antisymm (mem_prefixSchedule_le hp) (hσ.2.2.le_of_mem hp')
          · rw [prefixSchedule_cons]; simp
    rcases h_first with ⟨s₁, q₁, hs₁_eq, hs₁0, hs₁t, hq₁, hne_s₁⟩
    have hsp := hybridCost_split target qTerm hL₀ hf_cont hf_bound hf_lip hα hσ C hlam
      hℓ_cont.measurable hℓ_nonneg hℓ_bound hs₁0 ((WithTop.coe_le_coe.mpr hs₁t).trans hτ_ge)
    have h_sim := prefixSchedule_sim_lower_bound C v lam s₁ q₀ y (prefixSchedule s₁ σ)
      hσ.prefixSchedule hs₁_eq hne_s₁ (hjump (y s₁)) (hbdd_M (y s₁))
    rw [finalMode_prefixSchedule] at h_sim
    have htail := hybridValue_le_hybridCost (U := U) target qTerm f (activeMode q₀ σ s₁) (y s₁)
      hℓ_nonneg hC_nonneg lam (α := fun r ↦ α (s₁ + r))
      (hα.comp (measurable_const.add measurable_id)) (fun r ↦ hαU (s₁ + r))
      (hσ.suffixSchedule (t := s₁))
    have hrun_nn : 0 ≤ ∫ s in (0 : ℝ)..s₁, Real.exp (-lam * s) * ℓ (y s) :=
      intervalIntegral.integral_nonneg hs₁0 fun s _ ↦ mul_nonneg (Real.exp_pos _).le (hℓ_nonneg _)
    have hy_s₁_M : y s₁ ∈ ball x₀ rM := mem_of_mem_of_subset (hy_ball s₁ ⟨hs₁0, hs₁t⟩)
      (ball_subset_ball (min_le_left _ _))
    have hM_low : interventionOp P C v q₀ x₀ - gap ≤ interventionOp P C v q₀ (y s₁) := by
      classical
      conv_rhs => rw [interventionOp_def]; dsimp only
      have hPne : (P q₀).Nonempty := ⟨q₁, hq₁⟩
      simp only [hPne, ↓reduceIte]
      exact le_csInf (Set.Nonempty.image _ hPne)
        (by rintro _ ⟨q', hq', rfl⟩; exact hM_lower _ hy_s₁_M q' hq')
    have hexp_s₁ : Real.exp (-lam * t) ≤ Real.exp (-lam * s₁) := Real.exp_le_exp.mpr (by nlinarith)
    have hexp_e : v q₀ x₀ + gap < Real.exp (-lam * t) * (interventionOp P C v q₀ x₀ - gap) :=
      hball_e (by rw [Real.dist_eq, sub_zero, abs_of_pos ht0]; exact htre)
    have hM_pos : 0 ≤ interventionOp P C v q₀ x₀ - gap := by
      have : 0 ≤ v q₀ x₀ := hybridValue_nonneg P target qTerm f hU q₀ x₀ hℓ_nonneg hC_nonneg lam
      have hlt' : v q₀ x₀ < interventionOp P C v q₀ x₀ := hlt
      dsimp only [gap]; linarith only [this, hlt']
    have h1 := mul_le_mul hexp_s₁ hM_low hM_pos (Real.exp_pos _).le
    have h2 := mul_le_mul_of_nonneg_left htail (Real.exp_pos (-lam * s₁)).le
    have hlt' := hcost_lt.trans_le (add_le_add le_rfl (min_le_left (gap / 2) (ρ * t)))
    dsimp only [y, gap, v] at *
    have hdiv8 : ((interventionOp P C (fun q x ↦ hybridValue P target qTerm f U q x ℓ C lam) q₀ x₀ -
        hybridValue P target qTerm f U q₀ x₀ ℓ C lam) / 4) / 2 =
        (interventionOp P C (fun q x ↦ hybridValue P target qTerm f U q x ℓ C lam) q₀ x₀ -
        hybridValue P target qTerm f U q₀ x₀ ℓ C lam) / 8 := by ring
    linarith only [hsp, h_sim, h1, h2, hrun_nn, hexp_e, hlt', hdiv8, hgap]
  have hmode_t : activeMode q₀ σ t = q₀ := by
    rw [← activeMode_prefixSchedule le_rfl, hpref_nil, activeMode_nil]
  have hy_seg : ∀ s ∈ Icc 0 t, y s = flowSegment f α q₀ x₀ 0 s := fun s hs ↦ by
    have heq := hybridTrajFrom_eq_prefixSchedule (f := f) (α := α) (q₀ := q₀) (x₀ := x₀)
      (t₀ := 0) (σ := σ) hs.2
    dsimp only [y]; rw [← heq, hpref_nil, hybridTrajFrom_nil]
  have hdpp_ge := hybridValue_dpp_ge target qTerm hL₀ hf_cont hf_bound hf_lip hα hαU hσ C hlam
    hℓ_cont.measurable hℓ_nonneg hℓ_bound hC_nonneg ht0.le hτ_ge
  dsimp only at hdpp_ge
  rw [hpref_nil, switchingCostSum_nil, add_zero, hmode_t] at hdpp_ge
  have hyt_ball := hy_ball t ⟨ht0.le, le_rfl⟩
  have hyt_Ω : y t ∈ Ω := hball_Ω (mem_of_mem_of_subset hyt_ball
    (ball_subset_ball ((min_le_left _ _).trans (hrM_le.trans (min_le_left _ _)))))
  have hyt_φ : φ (y t) ≤ v q₀ (y t) := hball_touch (mem_of_mem_of_subset hyt_ball
    (ball_subset_ball ((min_le_left _ _).trans (hrM_le.trans (min_le_right _ _))))) hyt_Ω
  have hyt_φ_lin : φ (y t) - φ x₀ ≥ ⟪∇ φ x₀, y t - x₀⟫_ℝ - ρ * |M_f| * t := by
    have hfo := hball_φ
      ((mem_ball.mp hyt_ball).trans_le ((min_le_right _ _).trans (min_le_left _ _)))
    rw [Real.norm_eq_abs, InnerProductSpace.toDual_apply_apply] at hfo
    have hdisp' : ‖y t - x₀‖ ≤ |M_f| * t :=
      (norm_hybridTrajFrom_sub_init_le hL₀ hf_cont hf_bound hf_lip hα hσ ht0.le).trans
        (by rw [sub_zero]; exact mul_le_mul_of_nonneg_right (le_abs_self _) ht0.le)
    nlinarith only [(abs_le.mp hfo).1, mul_le_mul_of_nonneg_left hdisp' hρ.le]
  have hy_int : y t - x₀ = ∫ s in (0 : ℝ)..t, f (y s) (α s) q₀ := by
    rw [hy_seg t ⟨ht0.le, le_rfl⟩,
      flowSegment_eq_add_intervalIntegral hL₀ hf_cont hf_bound hf_lip hα q₀ x₀ ht0.le,
      add_sub_cancel_left]
    exact intervalIntegral.integral_congr fun s hs ↦ by
      rw [uIcc_of_le ht0.le] at hs; rw [hy_seg s hs]
  have hf_int : IntervalIntegrable (fun s ↦ f (y s) (α s) q₀) volume 0 t := by
    have h_rhs := integrableOn_flowSegment_rhs hL₀ hf_cont hf_bound hf_lip hα q₀ x₀ ht0.le
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le ht0.le]
    exact h_rhs.congr_fun (fun s hs ↦ by rw [hy_seg s hs]) measurableSet_Icc
  have h_inner_bd : ∀ s ∈ Icc 0 t,
      -bellmanHam f U ℓ q₀ x₀ (∇ φ x₀) - ℓ x₀ - ‖∇ φ x₀‖ * (L_f * (|M_f| * t)) ≤
        ⟪∇ φ x₀, f (y s) (α s) q₀⟫_ℝ := fun s hs ↦ by
    have hham := le_bellmanHam_of_mem (ℓ := ℓ) hf_bound (q := q₀) (x := x₀) (p := ∇ φ x₀) (hαU s)
    have hdisp' : ‖y s - x₀‖ ≤ |M_f| * t :=
      (norm_hybridTrajFrom_sub_init_le hL₀ hf_cont hf_bound hf_lip hα hσ hs.1).trans
        (by rw [sub_zero]; exact mul_le_mul (le_abs_self _) hs.2 hs.1 (abs_nonneg _))
    have hdiff_f := (abs_real_inner_le_norm (∇ φ x₀) (f (y s) (α s) q₀ - f x₀ (α s) q₀)).trans <|
      mul_le_mul_of_nonneg_left ((hf_lip _ _ _ _).trans (mul_le_mul_of_nonneg_left hdisp' hL₀))
        (norm_nonneg _)
    rw [inner_sub_right] at hdiff_f; linarith only [(abs_le.mp hdiff_f).1, hham]
  have hint_lower : (-bellmanHam f U ℓ q₀ x₀ (∇ φ x₀) - ℓ x₀ - ‖∇ φ x₀‖ * (L_f * (|M_f| * t))) * t ≤
      ⟪∇ φ x₀, y t - x₀⟫_ℝ := by
    have hcomm := (innerSL ℝ (∇ φ x₀)).intervalIntegral_comp_comm hf_int
    dsimp only [innerSL_apply_apply] at hcomm
    rw [hy_int, ← hcomm]
    calc (-bellmanHam f U ℓ q₀ x₀ (∇ φ x₀) - ℓ x₀ - ‖∇ φ x₀‖ * (L_f * (|M_f| * t))) * t
        = ∫ _ in (0 : ℝ)..t, (-bellmanHam f U ℓ q₀ x₀ (∇ φ x₀) - ℓ x₀ -
            ‖∇ φ x₀‖ * (L_f * (|M_f| * t))) := by simp [intervalIntegral.integral_const]; ring
      _ ≤ ∫ s in (0 : ℝ)..t, ⟪∇ φ x₀, f (y s) (α s) q₀⟫_ℝ :=
          intervalIntegral.integral_mono_on ht0.le intervalIntegrable_const
            ⟨(innerSL ℝ (∇ φ x₀)).integrable_comp hf_int.1,
              (innerSL ℝ (∇ φ x₀)).integrable_comp hf_int.2⟩ h_inner_bd
  have hrun_lower : (ℓ x₀ - ρ) * ((1 - Real.exp (-lam * t)) / lam) ≤
      ∫ s in (0 : ℝ)..t, Real.exp (-lam * s) * ℓ (y s) := by
    have hi_run := intervalIntegrable_exp_neg_mul hlam hℓ_cont.measurable hℓ_nonneg hℓ_bound
      (continuousOn_hybridTrajFrom hL₀ hf_cont hf_bound hf_lip hα hσ x₀) ht0.le
    have hi_exp : IntervalIntegrable (fun s : ℝ ↦ (ℓ x₀ - ρ) * Real.exp (-lam * s)) volume 0 t :=
      (continuous_const.mul (Real.continuous_exp.comp
        (continuous_const.mul continuous_id))).intervalIntegrable 0 t
    have hexp_int : ∫ s in (0 : ℝ)..t, Real.exp (-lam * s) = (1 - Real.exp (-lam * t)) / lam := by
      have hd : ∀ s : ℝ, HasDerivAt (fun x ↦ -Real.exp (-lam * x) / lam) (Real.exp (-lam * s)) s :=
        fun s ↦ by
          have h1 := (((hasDerivAt_id s).const_mul (-lam)).exp.fun_neg).div_const lam
          have h2 : -(Real.exp (-lam * s) * -lam) / lam = Real.exp (-lam * s) := by
            field_simp [hlam.ne']
          simpa only [id_eq, mul_one, h2] using h1
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hd s)
        ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 t)]
      simp [Real.exp_zero]; ring
    calc (ℓ x₀ - ρ) * ((1 - Real.exp (-lam * t)) / lam)
        = ∫ s in (0 : ℝ)..t, (ℓ x₀ - ρ) * Real.exp (-lam * s) := by
            rw [intervalIntegral.integral_const_mul, hexp_int]
      _ ≤ ∫ s in (0 : ℝ)..t, Real.exp (-lam * s) * ℓ (y s) :=
          intervalIntegral.integral_mono_on ht0.le hi_exp hi_run fun s hs ↦ by
            have hs_dist := (mem_ball.mp (hy_ball s hs)).trans_le
              ((min_le_right _ _).trans (min_le_right _ _))
            nlinarith only [(abs_lt.mp (hball_ℓ hs_dist)).1, Real.exp_pos (-lam * s)]
  have hexp_lam : |t⁻¹ * (1 - Real.exp (-lam * t)) - lam| < ρ / (|v q₀ x₀| + 1) :=
    hball_lam (by rw [Real.dist_eq, sub_zero, abs_of_pos ht0]; exact htr_lam) (ht0 : t ∈ Ioi 0)
  have hlam_v : (1 - Real.exp (-lam * t)) * v q₀ x₀ ≤ lam * v q₀ x₀ * t + ρ * t := by
    have h_abs : |t⁻¹ * (1 - Real.exp (-lam * t)) - lam| * |v q₀ x₀| ≤ ρ := by
      calc |t⁻¹ * (1 - Real.exp (-lam * t)) - lam| * |v q₀ x₀|
          ≤ (ρ / (|v q₀ x₀| + 1)) * |v q₀ x₀| :=
            mul_le_mul_of_nonneg_right hexp_lam.le (abs_nonneg _)
        _ ≤ (ρ / (|v q₀ x₀| + 1)) * (|v q₀ x₀| + 1) :=
            mul_le_mul_of_nonneg_left (by linarith) (div_nonneg hρ.le (by positivity))
        _ = ρ := div_mul_cancel₀ ρ (by positivity)
    have h_mul := mul_le_mul_of_nonneg_right
      ((le_abs_self _).trans ((abs_mul _ _).trans_le h_abs)) ht0.le
    have heq : ((t⁻¹ * (1 - Real.exp (-lam * t)) - lam) * v q₀ x₀) * t =
        (1 - Real.exp (-lam * t)) * v q₀ x₀ - lam * v q₀ x₀ * t := by field_simp [ht0.ne']
    linarith only [h_mul, heq]
  have h_1_sub_le : (1 - Real.exp (-lam * t)) / lam ≤ t := by
    rw [div_le_iff₀ hlam]; linarith only [Real.add_one_le_exp (-lam * t)]
  have hexp_pos : 0 < Real.exp (-lam * t) := Real.exp_pos _
  have hcomb : (ℓ x₀ - ρ) * ((1 - Real.exp (-lam * t)) / lam) +
      Real.exp (-lam * t) * (φ (y t) - φ x₀) ≤ (1 - Real.exp (-lam * t)) * v q₀ x₀ + ρ * t := by
    have hmul := mul_le_mul_of_nonneg_left hyt_φ hexp_pos.le
    have hlt' : hybridCost target qTerm f α q₀ x₀ σ ℓ C lam < v q₀ x₀ + ρ * t :=
      hcost_lt.trans_le (add_le_add le_rfl (min_le_right (gap / 2) (ρ * t)))
    calc (ℓ x₀ - ρ) * ((1 - Real.exp (-lam * t)) / lam) + Real.exp (-lam * t) * (φ (y t) - φ x₀)
        ≤ (∫ s in (0 : ℝ)..t, Real.exp (-lam * s) * ℓ (y s)) +
            (Real.exp (-lam * t) * v q₀ (y t) - Real.exp (-lam * t) * v q₀ x₀) := by
          rw [mul_sub, ← htouch.2.1]; exact add_le_add hrun_lower (sub_le_sub_right hmul _)
      _ = ((∫ s in (0 : ℝ)..t, Real.exp (-lam * s) * ℓ (y s)) +
            Real.exp (-lam * t) * v q₀ (y t)) - Real.exp (-lam * t) * v q₀ x₀ := by ring
      _ ≤ hybridCost target qTerm f α q₀ x₀ σ ℓ C lam - Real.exp (-lam * t) * v q₀ x₀ :=
          sub_le_sub_right hdpp_ge _
      _ ≤ (v q₀ x₀ + ρ * t) - Real.exp (-lam * t) * v q₀ x₀ := sub_le_sub_right hlt'.le _
      _ = (1 - Real.exp (-lam * t)) * v q₀ x₀ + ρ * t := by ring
  have h_mean_lower : Real.exp (-lam * t) * t ≤ (1 - Real.exp (-lam * t)) / lam := by
    have hmul : (lam * t + 1) * Real.exp (-lam * t) ≤ 1 :=
      (mul_le_mul_of_nonneg_right (Real.add_one_le_exp (lam * t)) hexp_pos.le).trans_eq
        (by rw [← Real.exp_add]; ring_nf; exact Real.exp_zero)
    rw [le_div_iff₀ hlam]; linarith only [hmul]
  have hℓ_sub_bd : Real.exp (-lam * t) * (ℓ x₀ * t) ≤ ℓ x₀ * ((1 - Real.exp (-lam * t)) / lam) := by
    have h1 := mul_le_mul_of_nonneg_left h_mean_lower (hℓ_nonneg x₀); linarith only [h1]
  have hρ_le : ρ * ((1 - Real.exp (-lam * t)) / lam) ≤ ρ * t :=
    mul_le_mul_of_nonneg_left h_1_sub_le hρ.le
  have h_final_e := mul_le_mul_of_nonneg_left (show (-bellmanHam f U ℓ q₀ x₀ (∇ φ x₀) -
      ‖∇ φ x₀‖ * (L_f * (|M_f| * t)) - ρ * |M_f|) * t ≤ ℓ x₀ * t + (φ (y t) - φ x₀) by
    nlinarith only [hyt_φ_lin, hint_lower, ht0]) hexp_pos.le
  have h_comb2 : Real.exp (-lam * t) * ((-bellmanHam f U ℓ q₀ x₀ (∇ φ x₀) -
      ‖∇ φ x₀‖ * (L_f * (|M_f| * t)) - ρ * |M_f|) * t) ≤ lam * v q₀ x₀ * t + 3 * ρ * t := by
    have h2 : (ℓ x₀ - ρ) * ((1 - Real.exp (-lam * t)) / lam) =
        ℓ x₀ * ((1 - Real.exp (-lam * t)) / lam) - ρ * ((1 - Real.exp (-lam * t)) / lam) := by ring
    have h_dist : Real.exp (-lam * t) * (ℓ x₀ * t + (φ (y t) - φ x₀)) =
        Real.exp (-lam * t) * (ℓ x₀ * t) + Real.exp (-lam * t) * (φ (y t) - φ x₀) := by ring
    linarith [h_final_e, h_dist, hcomb, h2, hρ_le, hlam_v, hℓ_sub_bd]
  have hmul_pos := mul_le_mul_of_nonneg_left h_comb2
    (mul_nonneg (Real.exp_pos (lam * t)).le (inv_nonneg.mpr ht0.le))
  have hlhs_eq : (Real.exp (lam * t) * t⁻¹) * (Real.exp (-lam * t) * ((-bellmanHam f U ℓ q₀ x₀
      (∇ φ x₀) - ‖∇ φ x₀‖ * (L_f * (|M_f| * t)) - ρ * |M_f|) * t)) =
      -bellmanHam f U ℓ q₀ x₀ (∇ φ x₀) - ‖∇ φ x₀‖ * (L_f * (|M_f| * t)) - ρ * |M_f| := by
    have hid : Real.exp (lam * t) * Real.exp (-lam * t) = 1 := by rw [← Real.exp_add]; simp
    linear_combination ((-bellmanHam f U ℓ q₀ x₀ (∇ φ x₀) - ‖∇ φ x₀‖ * (L_f * (|M_f| * t)) -
      ρ * |M_f|) * (t⁻¹ * t)) * hid + (-bellmanHam f U ℓ q₀ x₀ (∇ φ x₀) -
      ‖∇ φ x₀‖ * (L_f * (|M_f| * t)) - ρ * |M_f|) * inv_mul_cancel₀ ht0.ne'
  have hrhs_eq : (Real.exp (lam * t) * t⁻¹) * (lam * v q₀ x₀ * t + 3 * ρ * t) =
      Real.exp (lam * t) * (lam * v q₀ x₀) + 3 * Real.exp (lam * t) * ρ := by field_simp [ht0.ne']
  rw [hlhs_eq, hrhs_eq] at hmul_pos
  have h_lip_small : ‖∇ φ x₀‖ * (L_f * (|M_f| * t)) < ρ := by
    nlinarith [mul_nonneg hL₀ (mul_nonneg (norm_nonneg (∇ φ x₀)) ht0.le), ht_lip]
  have h_exp_v_small : (Real.exp (lam * t) - 1) * (lam * v q₀ x₀) < ρ := by
    have hnn : 0 ≤ Real.exp (lam * t) - 1 := by
      simpa using sub_nonneg.mpr (Real.one_le_exp (mul_nonneg hlam.le ht0.le))
    exact
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (le_abs_self _) hlam.le) hnn).trans_lt
        ht_expv
  nlinarith only [hmul_pos, h_lip_small, h_exp_v_small, ht_exp2, hρ]

/-- **QVI Viscosity Solution Theorem**: when `target = ∅` and the data satisfy uniform continuity
and positive switching-cost assumptions, `hybridValue` is a viscosity solution of the hybrid
Bellman QVI on `univ`. -/
theorem isQVISol_hybridValue [Finite Q] {P : Q → Set Q} (qTerm : Q) {f : E → A → Q → E}
    {M_f L_f : ℝ} (hL₀ : 0 ≤ L_f) (hf_cont : ∀ q, Continuous (fun p : E × A ↦ f p.1 p.2 q))
    (hf_bound : ∀ x a q, ‖f x a q‖ ≤ M_f)
    (hf_lip : ∀ x y a q, ‖f x a q - f y a q‖ ≤ L_f * ‖x - y‖)
    {U : Set A} (hU : U.Nonempty) {ℓ : E → ℝ} {C : E → Q → Q → ℝ} {lam M_ℓ c₀ : ℝ}
    (hlam : 0 < lam) (hc₀ : 0 < c₀) (hℓ_uc : UniformContinuous ℓ) (hℓ_nonneg : ∀ x, 0 ≤ ℓ x)
    (hℓ_bound : ∀ x, ℓ x ≤ M_ℓ) (hC_ge : ∀ x q₁ q₂, c₀ ≤ C x q₁ q₂)
    (hC_uc :
      ∀ ε > 0, ∃ δ > 0, ∀ x y : E, ∀ q₁ q₂ : Q, ‖x - y‖ < δ → |C x q₁ q₂ - C y q₁ q₂| < ε) :
    IsQVISol P f U ℓ C lam univ (fun q x ↦ hybridValue P ∅ qTerm f U q x ℓ C lam) := by
  have hC_nn : ∀ x q₁ q₂, 0 ≤ C x q₁ q₂ := fun x q₁ q₂ ↦ hc₀.le.trans (hC_ge x q₁ q₂)
  have hC_cont : ∀ q₁ q₂, Continuous (fun x ↦ C x q₁ q₂) := fun q₁ q₂ ↦
    Metric.continuous_iff.mpr fun x ε hε ↦ let ⟨δ, hδ, hs⟩ := hC_uc ε hε
      ⟨δ, hδ, fun y hy ↦ by
        rw [Real.dist_eq]; exact hs y x q₁ q₂ (by simpa [dist_eq_norm] using hy)⟩
  have hv_cont : ∀ q, ContinuousOn (fun x ↦ hybridValue P ∅ qTerm f U q x ℓ C lam) univ := fun q ↦
    (uniformContinuous_hybridValue qTerm hL₀ hf_cont hf_bound hf_lip hU q hlam hc₀
      hℓ_uc hℓ_nonneg hℓ_bound hC_ge hC_uc).continuous.continuousOn
  exact isQVISol_iff.mpr
    ⟨isQVISubsol_hybridValue qTerm hL₀ hf_cont hf_bound hf_lip hU hlam hℓ_uc.continuous
        hℓ_nonneg hℓ_bound hC_nn isOpen_univ (by simp),
      isQVISupersol_hybridValue qTerm hL₀ hf_cont hf_bound hf_lip hU hlam hℓ_uc.continuous
        hℓ_nonneg hℓ_bound hC_nn hC_cont isOpen_univ (by simp) hv_cont⟩

end QVIProofs
end PaperLib.Dynamics
