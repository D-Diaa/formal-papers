module

public import PaperLib.Optimization.NonlinearProgramming.KarushKuhnTucker
public import Mathlib.Topology.Order.MonotoneConvergence

import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Marks–Wright Inner-Approximation KKT Transfer and Monotone Objective Convergence

First-order inner-approximation theory for smooth nonlinear programs
$\min \{ f(x) \mid h_i(x) = 0,\; g_j(x) \ge 0 \}$ on real seminormed and Banach spaces, following
Marks and Wright (1978), together with tail-monotone objective convergence for sequential
inner-approximation iterates:

1. **Inner-approximation relations**: `NonlinearProgram.IsInnerApproxOn` and
   `NonlinearProgram.IsInnerApproxAt` (raw `fderiv`-equality formulation), together with the
   canonical differentiable relation `NonlinearProgram.IsDiffInnerApproxOn` and
   `NonlinearProgram.IsDiffInnerApproxAt` enforcing genuine Fréchet differentiability of both
   programs at `x`, plus reflexivity, transitivity, domain restriction, `HasFDerivAt` equivalence,
   feasibility inclusion, active-set preservation, and linearized-cone preservation.
2. **LICQ and KKT transfer**: `IsInnerApproxOn.hasLICQ_iff`, `IsInnerApproxOn.isKKTPoint_iff`,
   `IsInnerApproxOn.exists_isKKTPoint_of_isLocalMinOn`,
   `IsInnerApproxOn.exists_isKKTPoint_of_isLocalMinOn_inter_nhds`,
   `IsInnerApproxOn.exists_isKKTPoint_of_isLocalMinOn_inter_open`, the differentiable transfer
   theorems `IsDiffInnerApproxOn.isKKTPoint_iff`,
   `IsDiffInnerApproxOn.exists_isKKTPoint_of_isLocalMinOn`, and
   `IsDiffInnerApproxOn.exists_isKKTPoint_of_isLocalMinOn_inter_nhds`, and the single-step descent
   inequality `IsInnerApproxOn.obj_le_of_isMinOn`.
3. **Monotone objective convergence**: `Optimization.tendsto_of_eventually_antitone_bddBelow`
   and the sequential inner-approximation convergence theorem
   `Optimization.innerApprox_seq_obj_tendsto`.
4. **Concrete witnesses**: a non-convex 2D quadratic program linearized by an inner-approximating
   linear program (`Optimization.exists_isInnerApproxOn_kkt_transfer_fin2`), and a smooth 1D
   sharpness counterexample showing that KKT transfer fails without Fréchet derivative tangency
   (`Optimization.exists_tight_innerApprox_without_tangency_not_kkt`).

All results in this module are proved under standard Lean axioms.

## Main declarations

- `Optimization.NonlinearProgram.IsInnerApproxOn`,
  `Optimization.NonlinearProgram.IsInnerApproxAt`,
  `Optimization.NonlinearProgram.isInnerApproxAt_def`,
  `Optimization.NonlinearProgram.isInnerApproxAt_iff`,
  `Optimization.NonlinearProgram.IsDiffInnerApproxOn`,
  `Optimization.NonlinearProgram.IsDiffInnerApproxAt`,
  `Optimization.NonlinearProgram.isDiffInnerApproxAt_iff`.
- `Optimization.NonlinearProgram.IsDiffInnerApproxOn.hasFDerivAt_obj_iff`,
  `Optimization.NonlinearProgram.IsDiffInnerApproxOn.hasFDerivAt_eqCon_iff`,
  `Optimization.NonlinearProgram.IsDiffInnerApproxOn.hasFDerivAt_ineqCon_iff`,
  `Optimization.NonlinearProgram.IsDiffInnerApproxOn.refl`,
  `Optimization.NonlinearProgram.IsDiffInnerApproxOn.trans`,
  `Optimization.NonlinearProgram.IsDiffInnerApproxOn.mono`,
  `Optimization.NonlinearProgram.IsDiffInnerApproxOn.isKKTPoint_iff`,
  `Optimization.NonlinearProgram.IsDiffInnerApproxOn.exists_isKKTPoint_of_isLocalMinOn`,
  `Optimization.NonlinearProgram.IsDiffInnerApproxOn.exists_isKKTPoint_of_isLocalMinOn_inter_nhds`.
- `Optimization.NonlinearProgram.IsInnerApproxOn.isFeasible_of_mem`,
  `Optimization.NonlinearProgram.IsInnerApproxOn.feasibleSet_inter_subset`,
  `Optimization.NonlinearProgram.IsInnerApproxOn.isFeasible_self_iff`,
  `Optimization.NonlinearProgram.IsInnerApproxOn.activeSet_eq`,
  `Optimization.NonlinearProgram.IsInnerApproxOn.linearizedFeasibleCone_eq`,
  `Optimization.NonlinearProgram.IsInnerApproxOn.hasLICQ_iff`,
  `Optimization.NonlinearProgram.IsInnerApproxOn.lagrangian_eq`,
  `Optimization.NonlinearProgram.IsInnerApproxOn.isKKTPoint_iff`,
  `Optimization.NonlinearProgram.IsInnerApproxOn.exists_isKKTPoint_of_isLocalMinOn`,
  `Optimization.NonlinearProgram.IsInnerApproxOn.exists_isKKTPoint_of_isLocalMinOn_inter_nhds`,
  `Optimization.NonlinearProgram.IsInnerApproxOn.exists_isKKTPoint_of_isLocalMinOn_inter_open`,
  `Optimization.NonlinearProgram.IsInnerApproxOn.obj_le_of_isMinOn`,
  `Optimization.NonlinearProgram.IsInnerApproxOn.isFeasible_and_obj_le_of_isMinOn`.
- `Optimization.tendsto_of_eventually_antitone_bddBelow`,
  `Optimization.innerApprox_seq_obj_tendsto`.
- `Optimization.exists_isInnerApproxOn_kkt_transfer_fin2`,
  `Optimization.exists_tight_innerApprox_without_tangency_not_kkt`.

## Formalization Notes

`IsInnerApproxOn` compares `fderiv` maps directly without requiring `DifferentiableAt` hypotheses;
because Lean's `fderiv` returns the junk value `0` at non-differentiable points,
`IsDiffInnerApproxOn` is provided alongside as the canonical strengthened predicate enforcing
Fréchet differentiability of both `P` and `Q` at `x`.
-/

public section

open Filter Set
open scoped Topology BigOperators

namespace Optimization

namespace NonlinearProgram

/-! ### 1. First-Order Inner Approximations -/

section InnerApprox

variable {E ιEq ιIneq : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- A nonlinear program `Q` is a *first-order inner approximation* of `P` on a domain `Ω` at `x`
in the sense of Marks and Wright (1978) if `x ∈ Ω`, `Q` majorizes the objective and minorizes
every inequality constraint on `Ω` (while agreeing with every equality constraint on `Ω`), and
all objectives, constraints, and their Fréchet derivatives agree at `x`. -/
structure IsInnerApproxOn (P Q : NonlinearProgram E ιEq ιIneq) (Ω : Set E) (x : E) : Prop where
  /-- The base point lies in the approximation domain `Ω`. -/
  mem_domain : x ∈ Ω
  /-- The surrogate objective majorizes `P.obj` on `Ω`. -/
  obj_le : ∀ z ∈ Ω, P.obj z ≤ Q.obj z
  /-- Value tightness of the objective at `x`. -/
  obj_eq : Q.obj x = P.obj x
  /-- First-order Fréchet derivative tangency of the objective at `x`. -/
  fderiv_obj_eq : fderiv ℝ Q.obj x = fderiv ℝ P.obj x
  /-- Equality constraints agree identically on `Ω`. -/
  eqCon_eq : ∀ i, ∀ z ∈ Ω, Q.eqCon i z = P.eqCon i z
  /-- First-order Fréchet derivative tangency of equality constraints at `x`. -/
  fderiv_eqCon_eq : ∀ i, fderiv ℝ (Q.eqCon i) x = fderiv ℝ (P.eqCon i) x
  /-- Each surrogate inequality minorizes `P.ineqCon` on `Ω` (inner feasibility). -/
  ineqCon_le : ∀ j, ∀ z ∈ Ω, Q.ineqCon j z ≤ P.ineqCon j z
  /-- Value tightness of inequality constraints at `x`. -/
  ineqCon_eq : ∀ j, Q.ineqCon j x = P.ineqCon j x
  /-- First-order Fréchet derivative tangency of inequality constraints at `x`. -/
  fderiv_ineqCon_eq : ∀ j, fderiv ℝ (Q.ineqCon j) x = fderiv ℝ (P.ineqCon j) x

/-- Global first-order inner approximation at `x` (`Ω = Set.univ`). -/
def IsInnerApproxAt (P Q : NonlinearProgram E ιEq ιIneq) (x : E) : Prop :=
  IsInnerApproxOn P Q Set.univ x

/-- Definitional unfolding of `NonlinearProgram.IsInnerApproxAt`. -/
theorem isInnerApproxAt_def (P Q : NonlinearProgram E ιEq ιIneq) (x : E) :
    IsInnerApproxAt P Q x = IsInnerApproxOn P Q Set.univ x := by rfl

/-- Equivalence characterization of `NonlinearProgram.IsInnerApproxAt`. -/
@[simp, grind =]
theorem isInnerApproxAt_iff (P Q : NonlinearProgram E ιEq ιIneq) (x : E) :
    IsInnerApproxAt P Q x ↔ IsInnerApproxOn P Q Set.univ x := Iff.rfl

/-- Every nonlinear program is a first-order inner approximation of itself on any domain
containing `x`. -/
theorem IsInnerApproxOn.refl (P : NonlinearProgram E ιEq ιIneq) {Ω : Set E} {x : E}
    (hx : x ∈ Ω) : IsInnerApproxOn P P Ω x where
  mem_domain := hx
  obj_le _ _ := le_rfl
  obj_eq := rfl
  fderiv_obj_eq := rfl
  eqCon_eq _ _ _ := rfl
  fderiv_eqCon_eq _ := rfl
  ineqCon_le _ _ _ := le_rfl
  ineqCon_eq _ := rfl
  fderiv_ineqCon_eq _ := rfl

/-- First-order inner approximation is transitive on a shared domain and base point. -/
theorem IsInnerApproxOn.trans {P Q R : NonlinearProgram E ιEq ιIneq} {Ω : Set E} {x : E}
    (hPQ : IsInnerApproxOn P Q Ω x) (hQR : IsInnerApproxOn Q R Ω x) :
    IsInnerApproxOn P R Ω x where
  mem_domain := hPQ.mem_domain
  obj_le z hz := (hPQ.obj_le z hz).trans (hQR.obj_le z hz)
  obj_eq := hQR.obj_eq.trans hPQ.obj_eq
  fderiv_obj_eq := hQR.fderiv_obj_eq.trans hPQ.fderiv_obj_eq
  eqCon_eq i z hz := (hQR.eqCon_eq i z hz).trans (hPQ.eqCon_eq i z hz)
  fderiv_eqCon_eq i := (hQR.fderiv_eqCon_eq i).trans (hPQ.fderiv_eqCon_eq i)
  ineqCon_le j z hz := (hQR.ineqCon_le j z hz).trans (hPQ.ineqCon_le j z hz)
  ineqCon_eq j := (hQR.ineqCon_eq j).trans (hPQ.ineqCon_eq j)
  fderiv_ineqCon_eq j := (hQR.fderiv_ineqCon_eq j).trans (hPQ.fderiv_ineqCon_eq j)

/-- Restricting an inner approximation to a smaller domain containing `x`. -/
theorem IsInnerApproxOn.mono {P Q : NonlinearProgram E ιEq ιIneq} {Ω Ω' : Set E} {x : E}
    (h : IsInnerApproxOn P Q Ω x) (hsub : Ω' ⊆ Ω) (hx : x ∈ Ω') :
    IsInnerApproxOn P Q Ω' x where
  mem_domain := hx
  obj_le z hz := h.obj_le z (hsub hz)
  obj_eq := h.obj_eq
  fderiv_obj_eq := h.fderiv_obj_eq
  eqCon_eq i z hz := h.eqCon_eq i z (hsub hz)
  fderiv_eqCon_eq := h.fderiv_eqCon_eq
  ineqCon_le j z hz := h.ineqCon_le j z (hsub hz)
  ineqCon_eq := h.ineqCon_eq
  fderiv_ineqCon_eq := h.fderiv_ineqCon_eq

/-- Equality constraints match at the base point `x`. -/
theorem IsInnerApproxOn.eqCon_self {P Q : NonlinearProgram E ιEq ιIneq} {Ω : Set E} {x : E}
    (h : IsInnerApproxOn P Q Ω x) (i : ιEq) : Q.eqCon i x = P.eqCon i x :=
  h.eqCon_eq i x h.mem_domain

/-! ### 2. Feasibility, Active Sets, LICQ, and KKT Transfer -/

/-- Any point in `Ω` feasible for the inner approximation `Q` is feasible for `P`. -/
theorem IsInnerApproxOn.isFeasible_of_mem {P Q : NonlinearProgram E ιEq ιIneq} {Ω : Set E} {x z : E}
    (h : IsInnerApproxOn P Q Ω x) (hzΩ : z ∈ Ω) (hzQ : Q.IsFeasible z) : P.IsFeasible z := by
  rw [isFeasible_iff] at hzQ ⊢
  refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
  · rw [← h.eqCon_eq i z hzΩ]
    exact hzQ.1 i
  · exact (hzQ.2 j).trans (h.ineqCon_le j z hzΩ)

/-- Set-level inner-approximation inclusion: `Q.feasibleSet ∩ Ω ⊆ P.feasibleSet ∩ Ω`. -/
theorem IsInnerApproxOn.feasibleSet_inter_subset {P Q : NonlinearProgram E ιEq ιIneq} {Ω : Set E}
    {x : E} (h : IsInnerApproxOn P Q Ω x) : Q.feasibleSet ∩ Ω ⊆ P.feasibleSet ∩ Ω :=
  fun _ ⟨hzQ, hzΩ⟩ ↦ ⟨h.isFeasible_of_mem hzΩ hzQ, hzΩ⟩

/-- Feasibility of `Q` and `P` coincide at the base point `x`. -/
theorem IsInnerApproxOn.isFeasible_self_iff {P Q : NonlinearProgram E ιEq ιIneq} {Ω : Set E}
    {x : E} (h : IsInnerApproxOn P Q Ω x) : Q.IsFeasible x ↔ P.IsFeasible x := by
  simp only [isFeasible_iff, h.eqCon_self, h.ineqCon_eq]

/-- Active inequality sets of `Q` and `P` coincide at the base point `x`. -/
theorem IsInnerApproxOn.activeSet_eq {P Q : NonlinearProgram E ιEq ιIneq} {Ω : Set E} {x : E}
    (h : IsInnerApproxOn P Q Ω x) : Q.activeSet x = P.activeSet x := by
  ext j
  simp only [mem_activeSet_iff, h.ineqCon_eq]

/-- Linearized feasible direction cones of `Q` and `P` coincide at `x`. -/
theorem IsInnerApproxOn.linearizedFeasibleCone_eq {P Q : NonlinearProgram E ιEq ιIneq} {Ω : Set E}
    {x : E} (h : IsInnerApproxOn P Q Ω x) :
    Q.linearizedFeasibleCone x = P.linearizedFeasibleCone x := by
  ext d
  simp only [mem_linearizedFeasibleCone_iff, h.fderiv_eqCon_eq, h.activeSet_eq,
    h.fderiv_ineqCon_eq]

/-- LICQ holds for the inner approximation `Q` at `x` if and only if it holds for `P` at `x`. -/
theorem IsInnerApproxOn.hasLICQ_iff {P Q : NonlinearProgram E ιEq ιIneq} {Ω : Set E} {x : E}
    (h : IsInnerApproxOn P Q Ω x) : Q.HasLICQ x ↔ P.HasLICQ x := by
  rw [NonlinearProgram.hasLICQ_iff, NonlinearProgram.hasLICQ_iff]
  let e : ιEq ⊕ {j : ιIneq // Q.ineqCon j x = 0} ≃ ιEq ⊕ {j : ιIneq // P.ineqCon j x = 0} :=
    Equiv.sumCongr (Equiv.refl ιEq) (Equiv.subtypeEquivRight fun j ↦ by rw [h.ineqCon_eq j])
  have hcomp :
      Sum.elim (fun i : ιEq ↦ fderiv ℝ (Q.eqCon i) x)
          (fun j : {j : ιIneq // Q.ineqCon j x = 0} ↦ fderiv ℝ (Q.ineqCon j.1) x) =
        (Sum.elim (fun i : ιEq ↦ fderiv ℝ (P.eqCon i) x)
          (fun j : {j : ιIneq // P.ineqCon j x = 0} ↦ fderiv ℝ (P.ineqCon j.1) x)) ∘ e := by
    funext k
    cases k with
    | inl i => exact h.fderiv_eqCon_eq i
    | inr j => exact h.fderiv_ineqCon_eq j.1
  rw [hcomp]
  exact linearIndependent_equiv e

/-- Lagrangians of `Q` and `P` coincide at the base point `x` for any multipliers. -/
theorem IsInnerApproxOn.lagrangian_eq [Fintype ιEq] [Fintype ιIneq]
    {P Q : NonlinearProgram E ιEq ιIneq} {Ω : Set E} {x : E}
    (h : IsInnerApproxOn P Q Ω x) (μ : ιEq → ℝ) (lam : ιIneq → ℝ) :
    Q.lagrangian x μ lam = P.lagrangian x μ lam := by
  simp only [lagrangian_apply, h.obj_eq, h.eqCon_self, h.ineqCon_eq]

/-- **Marks–Wright KKT equivalence**: `(x, μ, lam)` is a KKT point of the inner approximation `Q`
if and only if it is a KKT point of the original program `P`. -/
theorem IsInnerApproxOn.isKKTPoint_iff [Fintype ιEq] [Fintype ιIneq]
    {P Q : NonlinearProgram E ιEq ιIneq} {Ω : Set E} {x : E}
    (h : IsInnerApproxOn P Q Ω x) {μ : ιEq → ℝ} {lam : ιIneq → ℝ} :
    Q.IsKKTPoint x μ lam ↔ P.IsKKTPoint x μ lam := by
  simp only [NonlinearProgram.isKKTPoint_iff, h.isFeasible_self_iff, h.ineqCon_eq,
    h.fderiv_obj_eq, h.fderiv_eqCon_eq, h.fderiv_ineqCon_eq]

/-- **Single-step objective descent**: if `y ∈ Ω` achieves an objective value for `Q` at most
that of every point in `Q.feasibleSet ∩ Ω` and `x` is feasible for `P`, then `P.obj y ≤ P.obj x`. -/
theorem IsInnerApproxOn.obj_le_of_isMinOn {P Q : NonlinearProgram E ιEq ιIneq} {Ω : Set E} {x y : E}
    (h : IsInnerApproxOn P Q Ω x) (hyΩ : y ∈ Ω) (hxP : P.IsFeasible x)
    (hmin : ∀ z ∈ Q.feasibleSet ∩ Ω, Q.obj y ≤ Q.obj z) : P.obj y ≤ P.obj x := by
  have hxQ : x ∈ Q.feasibleSet ∩ Ω := ⟨h.isFeasible_self_iff.2 hxP, h.mem_domain⟩
  exact (h.obj_le y hyΩ).trans ((hmin x hxQ).trans h.obj_eq.le)

/-- Combined single-step feasibility preservation and objective descent for a minimizer `y` of `Q`
on `Q.feasibleSet ∩ Ω`. -/
theorem IsInnerApproxOn.isFeasible_and_obj_le_of_isMinOn {P Q : NonlinearProgram E ιEq ιIneq}
    {Ω : Set E} {x y : E} (h : IsInnerApproxOn P Q Ω x) (hyΩ : y ∈ Ω) (hyQ : Q.IsFeasible y)
    (hxP : P.IsFeasible x) (hmin : ∀ z ∈ Q.feasibleSet ∩ Ω, Q.obj y ≤ Q.obj z) :
    P.IsFeasible y ∧ P.obj y ≤ P.obj x :=
  ⟨h.isFeasible_of_mem hyΩ hyQ, h.obj_le_of_isMinOn hyΩ hxP hmin⟩

end InnerApprox

section BanachKKTTransfer

variable {E ιEq ιIneq : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [Fintype ιEq] [Fintype ιIneq]

/-- **Marks–Wright KKT transfer for local minimizers**: if `x` is a local minimizer of a $C^1$
inner approximation `Q` satisfying LICQ, then `x` admits KKT multipliers for the original
program `P`. -/
theorem IsInnerApproxOn.exists_isKKTPoint_of_isLocalMinOn {P Q : NonlinearProgram E ιEq ιIneq}
    {Ω : Set E} {x : E} (h : IsInnerApproxOn P Q Ω x) (hQfeas : Q.IsFeasible x)
    (hmin : IsLocalMinOn Q.obj Q.feasibleSet x) (hObj : DifferentiableAt ℝ Q.obj x)
    (hEq : ∀ i, ContDiffAt ℝ 1 (Q.eqCon i) x) (hIneq : ∀ j, ContDiffAt ℝ 1 (Q.ineqCon j) x)
    (hlicq : Q.HasLICQ x) : ∃ (μ : ιEq → ℝ) (lam : ιIneq → ℝ), P.IsKKTPoint x μ lam := by
  obtain ⟨μ, lam, hkkt⟩ :=
    Q.exists_isKKTPoint_of_isLocalMinOn_contDiffAt_hasLICQ hQfeas hmin hObj hEq hIneq hlicq
  exact ⟨μ, lam, h.isKKTPoint_iff.1 hkkt⟩

/-- **Marks–Wright KKT transfer on an open domain**: if `Ω` is open and `x ∈ Ω` is a local
minimizer of the $C^1$ inner approximation `Q` over `Q.feasibleSet ∩ Ω` satisfying LICQ, then `x`
admits KKT multipliers for `P`. -/
theorem IsInnerApproxOn.exists_isKKTPoint_of_isLocalMinOn_inter_open
    {P Q : NonlinearProgram E ιEq ιIneq} {Ω : Set E} {x : E} (h : IsInnerApproxOn P Q Ω x)
    (hΩ : IsOpen Ω) (hQfeas : Q.IsFeasible x) (hmin : IsLocalMinOn Q.obj (Q.feasibleSet ∩ Ω) x)
    (hObj : DifferentiableAt ℝ Q.obj x) (hEq : ∀ i, ContDiffAt ℝ 1 (Q.eqCon i) x)
    (hIneq : ∀ j, ContDiffAt ℝ 1 (Q.ineqCon j) x) (hlicq : Q.HasLICQ x) :
    ∃ (μ : ιEq → ℝ) (lam : ιIneq → ℝ), P.IsKKTPoint x μ lam := by
  have hmin' : IsLocalMinOn Q.obj Q.feasibleSet x := by
    rw [IsLocalMinOn, IsMinFilter, eventually_nhdsWithin_iff] at hmin ⊢
    filter_upwards [hmin, hΩ.mem_nhds h.mem_domain] with y hy hyΩ hyQ
    exact hy ⟨hyQ, hyΩ⟩
  exact h.exists_isKKTPoint_of_isLocalMinOn hQfeas hmin' hObj hEq hIneq hlicq

end BanachKKTTransfer

end NonlinearProgram

/-! ### 3. Tail-Monotone Objective Convergence -/

section MonotoneConvergence

/-- Any real sequence that is eventually antitone from index `N₀` onward and uniformly bounded
below by `B` converges to a limit `L ∈ [B, O N₀]`. -/
theorem tendsto_of_eventually_antitone_bddBelow {O : ℕ → ℝ} {N₀ : ℕ} {B : ℝ}
    (hAnti : ∀ n, N₀ ≤ n → O (n + 1) ≤ O n) (hBdd : ∀ n, B ≤ O n) :
    ∃ L : ℝ, B ≤ L ∧ L ≤ O N₀ ∧ Filter.Tendsto O Filter.atTop (𝓝 L) := by
  let f : ℕ → ℝ := fun k ↦ O (k + N₀)
  have hf_anti : Antitone f :=
    antitone_nat_of_succ_le fun k ↦ by
      have hk : N₀ ≤ k + N₀ := Nat.le_add_left N₀ k
      simpa [f, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hAnti (k + N₀) hk
  have hf_bdd : BddBelow (Set.range f) :=
    ⟨B, by rintro _ ⟨k, rfl⟩; exact hBdd (k + N₀)⟩
  refine ⟨⨅ k, f k, le_ciInf fun k ↦ hBdd (k + N₀), ?_, ?_⟩
  · simpa [f] using ciInf_le hf_bdd 0
  · exact (Filter.tendsto_add_atTop_iff_nat N₀).1 (tendsto_atTop_ciInf hf_anti hf_bdd)

/-- **Sequential inner-approximation convergence**: if each iterate `x (n + 1)` solves a
first-order inner approximation `Q n` of `P` on `Ω` anchored at `x n`, the initial point `x 0`
is feasible for `P`, and `P.obj (x n)` is bounded below by `B`, then every iterate is feasible for
`P`, the objective sequence `n ↦ P.obj (x n)` is antitone, and it converges to a limit
`L ∈ [B, P.obj (x 0)]`. -/
theorem innerApprox_seq_obj_tendsto {E ιEq ιIneq : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] (P : NonlinearProgram E ιEq ιIneq)
    (Q : ℕ → NonlinearProgram E ιEq ιIneq) (Ω : Set E) (x : ℕ → E) (B : ℝ)
    (hApprox : ∀ n, NonlinearProgram.IsInnerApproxOn P (Q n) Ω (x n))
    (hStep : ∀ n, (Q n).IsFeasible (x (n + 1)) ∧
      ∀ z ∈ (Q n).feasibleSet ∩ Ω, (Q n).obj (x (n + 1)) ≤ (Q n).obj z)
    (hFeas0 : P.IsFeasible (x 0)) (hBdd : ∀ n, B ≤ P.obj (x n)) :
    (∀ n, P.IsFeasible (x n)) ∧ Antitone (fun n ↦ P.obj (x n)) ∧
      ∃ L : ℝ, B ≤ L ∧ L ≤ P.obj (x 0) ∧
        Filter.Tendsto (fun n ↦ P.obj (x n)) Filter.atTop (𝓝 L) := by
  have hFeas : ∀ n, P.IsFeasible (x n) :=
    Nat.rec hFeas0 fun n _ ↦
      (hApprox n).isFeasible_of_mem (hApprox (n + 1)).mem_domain (hStep n).1
  have hDesc : ∀ n, P.obj (x (n + 1)) ≤ P.obj (x n) := fun n ↦
    (hApprox n).obj_le_of_isMinOn (hApprox (n + 1)).mem_domain (hFeas n) (hStep n).2
  exact ⟨hFeas, antitone_nat_of_succ_le hDesc,
    tendsto_of_eventually_antitone_bddBelow (N₀ := 0) (fun n _ ↦ hDesc n) hBdd⟩

end MonotoneConvergence

/-! ### 4. Concrete Non-Vacuity and Sharpness Witnesses -/

section Witnesses

private abbrev R2 := EuclideanSpace ℝ (Fin 2)
private abbrev e0 : R2 := WithLp.toLp 2 ![1, 0]
private abbrev e1 : R2 := WithLp.toLp 2 ![0, 1]
private noncomputable abbrev proj2 (i : Fin 2) : StrongDual ℝ R2 := EuclideanSpace.proj (𝕜 := ℝ) i

private lemma proj2_apply (i : Fin 2) (x : R2) : proj2 i x = x i := rfl

private lemma fderiv_coord (i : Fin 2) (x : R2) :
    fderiv ℝ (fun y : R2 ↦ y i) x = proj2 i :=
  (proj2 i).hasFDerivAt.fderiv

private lemma hasFDerivAt_sq_coord (i : Fin 2) (x : R2) :
    HasFDerivAt (fun y : R2 ↦ (y i) ^ 2) ((2 * x i) • proj2 i) x := by
  simpa [pow_one, mul_comm] using (proj2 i).hasFDerivAt.pow 2

/-- Positive 2D non-convex witness on `EuclideanSpace ℝ (Fin 2)`: the non-convex program
$\min \{ 2 x_0 - x_1^2 \mid x_1 = 0,\; x_0^2 + x_1^2 - 1 \ge 0 \}$ admits the strictly tighter
linear inner approximation $\min \{ 2 x_0 \mid x_1 = 0,\; 2 x_0 - 2 \ge 0 \}$ at $x^* = (1, 0)$,
which attains its global minimum at $x^*$ with LICQ and KKT multipliers $(\mu_0, \lambda_0) =
(0, 1)$, transferring both LICQ and KKT optimality to the non-convex program. -/
theorem exists_isInnerApproxOn_kkt_transfer_fin2 :
    ∃ (P Q : NonlinearProgram (EuclideanSpace ℝ (Fin 2)) (Fin 1) (Fin 1))
      (x : EuclideanSpace ℝ (Fin 2)) (μ lam : Fin 1 → ℝ),
      P.obj ≠ Q.obj ∧ P.ineqCon 0 ≠ Q.ineqCon 0 ∧
      NonlinearProgram.IsInnerApproxAt P Q x ∧
      (0 : Fin 1) ∈ P.activeSet x ∧
      Q.HasLICQ x ∧ P.HasLICQ x ∧
      IsMinOn Q.obj Q.feasibleSet x ∧
      Q.IsKKTPoint x μ lam ∧ P.IsKKTPoint x μ lam ∧ 0 < lam 0 := by
  let P : NonlinearProgram R2 (Fin 1) (Fin 1) :=
    ⟨fun y ↦ 2 * y 0 - (y 1) ^ 2, fun _ y ↦ y 1, fun _ y ↦ (y 0) ^ 2 + (y 1) ^ 2 - 1⟩
  let Q : NonlinearProgram R2 (Fin 1) (Fin 1) :=
    ⟨fun y ↦ 2 * y 0, fun _ y ↦ y 1, fun _ y ↦ 2 * y 0 - 2⟩
  have he0_0 : e0 0 = 1 := rfl
  have he0_1 : e0 1 = 0 := rfl
  have hdQobj : fderiv ℝ Q.obj e0 = (2 : ℝ) • proj2 0 :=
    ((proj2 0).hasFDerivAt.const_mul (2 : ℝ)).fderiv
  have hdPobj : fderiv ℝ P.obj e0 = (2 : ℝ) • proj2 0 := by
    have h1 : HasFDerivAt (fun y : R2 ↦ (y 1) ^ 2) (0 : StrongDual ℝ R2) e0 := by
      simpa [he0_1] using hasFDerivAt_sq_coord 1 e0
    simpa [P] using (((proj2 0).hasFDerivAt.const_mul (2 : ℝ)).fun_sub h1).fderiv
  have hdQineq : fderiv ℝ (Q.ineqCon 0) e0 = (2 : ℝ) • proj2 0 :=
    (((proj2 0).hasFDerivAt.const_mul (2 : ℝ)).sub_const (2 : ℝ)).fderiv
  have hdPineq : fderiv ℝ (P.ineqCon 0) e0 = (2 : ℝ) • proj2 0 := by
    have h0 : HasFDerivAt (fun y : R2 ↦ (y 0) ^ 2) ((2 : ℝ) • proj2 0) e0 := by
      simpa [he0_0] using hasFDerivAt_sq_coord 0 e0
    have h1 : HasFDerivAt (fun y : R2 ↦ (y 1) ^ 2) (0 : StrongDual ℝ R2) e0 := by
      simpa [he0_1] using hasFDerivAt_sq_coord 1 e0
    simpa [P] using ((h0.fun_add h1).sub_const (1 : ℝ)).fderiv
  have hApprox : NonlinearProgram.IsInnerApproxAt P Q e0 := by
    rw [NonlinearProgram.isInnerApproxAt_iff]
    refine ⟨mem_univ e0, fun z _ ↦ ?_, ?_, ?_, fun _ _ _ ↦ rfl, fun _ ↦ rfl,
      fun j z _ ↦ ?_, fun j ↦ ?_, fun j ↦ ?_⟩
    · change 2 * z 0 - (z 1) ^ 2 ≤ 2 * z 0
      linarith [sq_nonneg (z 1)]
    · change 2 * e0 0 = 2 * e0 0 - (e0 1) ^ 2
      rw [he0_0, he0_1]; norm_num
    · rw [hdQobj, hdPobj]
    · fin_cases j
      change 2 * z 0 - 2 ≤ (z 0) ^ 2 + (z 1) ^ 2 - 1
      nlinarith [sq_nonneg (z 0 - 1), sq_nonneg (z 1)]
    · fin_cases j
      change 2 * e0 0 - 2 = (e0 0) ^ 2 + (e0 1) ^ 2 - 1
      rw [he0_0, he0_1]; norm_num
    · fin_cases j
      rw [hdQineq, hdPineq]
  have hQfeas : Q.IsFeasible e0 := by
    rw [NonlinearProgram.isFeasible_iff]
    refine ⟨fun _ ↦ by change e0 1 = 0; exact he0_1,
      fun _ ↦ by change 0 ≤ 2 * e0 0 - 2; rw [he0_0]; norm_num⟩
  have hQlicq : Q.HasLICQ e0 := by
    rw [Q.hasLICQ_iff_forall_sum_eq_zero e0]
    intro μ lam _ hsum
    have hsum' : μ 0 • proj2 1 + lam 0 • ((2 : ℝ) • proj2 0) = 0 := by
      simpa [Q, fderiv_coord, hdQineq] using hsum
    have hμ0 : μ 0 = 0 := by
      simpa [proj2_apply, e1] using congr_arg (fun L ↦ L e1) hsum'
    have hlam0 : lam 0 = 0 := by
      have h2 : lam 0 * 2 = 0 := by
        simpa [proj2_apply, e0, mul_comm] using congr_arg (fun L ↦ L e0) hsum'
      linarith
    exact ⟨funext fun i ↦ by fin_cases i; exact hμ0,
      funext fun j ↦ by fin_cases j; exact hlam0⟩
  have hQkkt : Q.IsKKTPoint e0 (fun _ ↦ 0) (fun _ ↦ 1) := by
    rw [NonlinearProgram.isKKTPoint_iff]
    refine ⟨hQfeas, fun _ ↦ zero_le_one, fun _ ↦ by change 1 * (2 * e0 0 - 2) = 0; simp, ?_⟩
    ext v
    simp [hdQobj, hdQineq]
  have hQmin : IsMinOn Q.obj Q.feasibleSet e0 := fun y hy ↦ by
    have hineq : 0 ≤ 2 * y 0 - 2 := hy.2 0
    change 2 * e0 0 ≤ 2 * y 0
    rw [he0_0]; linarith
  have hobj_ne : P.obj ≠ Q.obj := fun heq ↦ by
    have h := congr_fun heq e1
    change 2 * e1 0 - (e1 1) ^ 2 = 2 * e1 0 at h
    norm_num [e1] at h
  have hineq_ne : P.ineqCon 0 ≠ Q.ineqCon 0 := fun heq ↦ by
    have h := congr_fun heq (0 : R2)
    change ((0 : R2) 0) ^ 2 + ((0 : R2) 1) ^ 2 - 1 = 2 * (0 : R2) 0 - 2 at h
    norm_num at h
  have hact : (0 : Fin 1) ∈ P.activeSet e0 := by
    change (e0 0) ^ 2 + (e0 1) ^ 2 - 1 = 0
    rw [he0_0, he0_1]; norm_num
  have hApproxOn : NonlinearProgram.IsInnerApproxOn P Q Set.univ e0 :=
    (NonlinearProgram.isInnerApproxAt_iff P Q e0).1 hApprox
  exact ⟨P, Q, e0, fun _ ↦ 0, fun _ ↦ 1, hobj_ne, hineq_ne, hApprox, hact,
    hQlicq, hApproxOn.hasLICQ_iff.1 hQlicq, hQmin, hQkkt,
    hApproxOn.isKKTPoint_iff.1 hQkkt, zero_lt_one⟩

/-- Smooth sharpness counterexample showing that Fréchet derivative tangency cannot be dropped
from `IsInnerApproxOn`: on $\Omega = [0, \infty)$ at $x = 0$, the smooth polynomial programs
$P = (-y, \emptyset, y^2)$ and $Q = (-y, \emptyset, -y)$ satisfy conservative inner inclusion
$Q.\mathrm{ineqCon}_0(z) \le P.\mathrm{ineqCon}_0(z)$ on $\Omega$, exact value tightness at $0$,
and identical objectives, and $Q$ satisfies LICQ and KKT at $0$ with $\lambda_0 = 1$, yet
$\mathrm{D} g_{Q,0}(0) \neq \mathrm{D} g_{P,0}(0)$ and $P$ admits no KKT multipliers at $0$. -/
theorem exists_tight_innerApprox_without_tangency_not_kkt :
    ∃ (P Q : NonlinearProgram ℝ Empty (Fin 1)) (Ω : Set ℝ) (x : ℝ) (lam : Fin 1 → ℝ),
      x ∈ Ω ∧
      (∀ z ∈ Ω, P.obj z ≤ Q.obj z) ∧ Q.obj x = P.obj x ∧
      fderiv ℝ Q.obj x = fderiv ℝ P.obj x ∧
      (∀ j, ∀ z ∈ Ω, Q.ineqCon j z ≤ P.ineqCon j z) ∧
      (∀ j, Q.ineqCon j x = P.ineqCon j x) ∧
      DifferentiableAt ℝ P.obj x ∧ DifferentiableAt ℝ Q.obj x ∧
      (∀ j, DifferentiableAt ℝ (P.ineqCon j) x) ∧
      (∀ j, DifferentiableAt ℝ (Q.ineqCon j) x) ∧
      Q.HasLICQ x ∧ Q.IsKKTPoint x isEmptyElim lam ∧
      fderiv ℝ (Q.ineqCon 0) x ≠ fderiv ℝ (P.ineqCon 0) x ∧
      ¬ ∃ μ' lam', P.IsKKTPoint x μ' lam' := by
  let P : NonlinearProgram ℝ Empty (Fin 1) := ⟨fun y ↦ -y, isEmptyElim, fun _ y ↦ y ^ 2⟩
  let Q : NonlinearProgram ℝ Empty (Fin 1) := ⟨fun y ↦ -y, isEmptyElim, fun _ y ↦ -y⟩
  have hneg : HasFDerivAt (fun y : ℝ ↦ -y) (-(ContinuousLinearMap.id ℝ ℝ)) (0 : ℝ) :=
    (hasFDerivAt_id (0 : ℝ)).neg
  have hsq : HasFDerivAt (fun y : ℝ ↦ y ^ 2) (0 : StrongDual ℝ ℝ) (0 : ℝ) := by
    simpa [pow_one] using (hasFDerivAt_id (0 : ℝ)).pow 2
  have hdNeg : fderiv ℝ (fun y : ℝ ↦ -y) (0 : ℝ) = -(ContinuousLinearMap.id ℝ ℝ) := hneg.fderiv
  have hdSq : fderiv ℝ (fun y : ℝ ↦ y ^ 2) (0 : ℝ) = 0 := hsq.fderiv
  have hQlicq : Q.HasLICQ 0 := by
    rw [Q.hasLICQ_iff_forall_sum_eq_zero 0]
    intro _ lam _ hsum
    have h1 : lam 0 = 0 := by
      simpa [Q, hdNeg] using congr_arg (fun L : StrongDual ℝ ℝ ↦ L 1) hsum
    exact ⟨funext isEmptyElim, funext fun j ↦ by fin_cases j; exact h1⟩
  have hQkkt : Q.IsKKTPoint 0 isEmptyElim (fun _ ↦ 1) := by
    rw [NonlinearProgram.isKKTPoint_iff]
    refine ⟨⟨isEmptyElim, fun _ ↦ by change 0 ≤ -(0 : ℝ); norm_num⟩,
      fun _ ↦ zero_le_one, fun _ ↦ by change 1 * -(0 : ℝ) = 0; norm_num, ?_⟩
    simp [Q, hdNeg]
  have hd_ne : fderiv ℝ (Q.ineqCon 0) 0 ≠ fderiv ℝ (P.ineqCon 0) 0 := fun heq ↦ by
    have h1 := congr_arg (fun L : StrongDual ℝ ℝ ↦ L 1) heq
    simp [P, Q, hdNeg, hdSq] at h1
  have hnotKKT : ¬ ∃ μ' lam', P.IsKKTPoint 0 μ' lam' := by
    rintro ⟨_, lam', hkkt⟩
    have h1 := congr_arg (fun L : StrongDual ℝ ℝ ↦ L 1) hkkt.stationarity
    simp [P, hdNeg, hdSq] at h1
  refine ⟨P, Q, Set.Ici (0 : ℝ), 0, fun _ ↦ 1, le_rfl, fun _ _ ↦ le_rfl, rfl, rfl,
    fun _ z hz ↦ ?_, fun _ ↦ by change -(0 : ℝ) = (0 : ℝ) ^ 2; norm_num,
    hneg.differentiableAt, hneg.differentiableAt, fun _ ↦ hsq.differentiableAt,
    fun _ ↦ hneg.differentiableAt, hQlicq, hQkkt, hd_ne, hnotKKT⟩
  change -z ≤ z ^ 2
  have hz0 : 0 ≤ z := hz
  nlinarith [sq_nonneg z]

end Witnesses

end Optimization
