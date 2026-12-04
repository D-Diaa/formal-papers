/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Viscosity.HamiltonJacobi
public import Mathlib.Data.Finset.Lattice.Fold

import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Calculus.Gradient

/-!
# Hybrid Quasi-Variational Inequality Viscosity Solutions

Foundational viscosity solution theory for stationary and evolutionary first-order hybrid
Hamilton–Jacobi–Bellman quasi-variational inequalities (HJB–QVI) over a real inner product space
`E` and a mode space `Q`:

1. **Switching Bellman operator and punctured terminal domain**:
   `PaperLib.PDE.switchingBellmanOp` (guarded in `WithTop ℝ` so empty admissible switching sets
   `P q = ∅` evaluate to `⊤`), together with `_def`, `switchingBellmanOp_eq_top_iff`,
   `le_switchingBellmanOp_iff`, `switchingBellmanOp_le_iff`, `switchingBellmanOp_mono`, and
   `switchingBellmanOp_add_const`; and `PaperLib.PDE.qviDomain` with `isOpen_qviDomain`.
2. **Stationary Hybrid HJB–QVI viscosity solutions**:
   `PaperLib.PDE.IsHybridQVISubsolOn`, `PaperLib.PDE.IsHybridQVISupersolOn`,
   `PaperLib.PDE.IsHybridQVISolOn`, and `PaperLib.PDE.IsHybridQVIDirichletSol`, with `_def`,
   `_iff`, `switchingBellmanOp` characterizations, strict-touching equivalences,
   open-subdomain monotonicity, congruence, and classical $C^1$ bridges.
3. **Evolutionary (backward and forward) Hybrid HJB–QVI viscosity solutions**:
   `PaperLib.PDE.IsEvoHybridQVISubsolOn`, `PaperLib.PDE.IsEvoHybridQVISupersolOn`,
   `PaperLib.PDE.IsEvoHybridQVISolOn`, and forward counterparts
   `PaperLib.PDE.IsFwdHybridQVISubsolOn`, `PaperLib.PDE.IsFwdHybridQVISupersolOn`,
   `PaperLib.PDE.IsFwdHybridQVISolOn`, with strict-touching equivalences, time-reversal bridges
   `t ↦ T - t`, and classical $C^1$ equivalences.

## Main definitions

* `PaperLib.PDE.switchingBellmanOp`, `PaperLib.PDE.qviDomain`.
* `PaperLib.PDE.IsHybridQVISubsolOn`, `PaperLib.PDE.IsHybridQVISupersolOn`,
  `PaperLib.PDE.IsHybridQVISolOn`, `PaperLib.PDE.IsHybridQVIDirichletSol`.
* `PaperLib.PDE.IsEvoHybridQVISubsolOn`, `PaperLib.PDE.IsEvoHybridQVISupersolOn`,
  `PaperLib.PDE.IsEvoHybridQVISolOn`, `PaperLib.PDE.IsFwdHybridQVISubsolOn`,
  `PaperLib.PDE.IsFwdHybridQVISupersolOn`, `PaperLib.PDE.IsFwdHybridQVISolOn`.

## Main results

* `PaperLib.PDE.switchingBellmanOp_eq_top_iff`, `PaperLib.PDE.le_switchingBellmanOp_iff`,
  `PaperLib.PDE.switchingBellmanOp_le_iff`, `PaperLib.PDE.switchingBellmanOp_mono`,
  `PaperLib.PDE.switchingBellmanOp_add_const`, `PaperLib.PDE.isOpen_qviDomain`.
* `PaperLib.PDE.isHybridQVISubsolOn_iff_strict`, `PaperLib.PDE.isHybridQVISupersolOn_iff_strict`,
  `PaperLib.PDE.isHybridQVISubsolOn_iff_classical`,
  `PaperLib.PDE.isHybridQVISupersolOn_iff_classical`,
  `PaperLib.PDE.isHybridQVISolOn_iff_classical`.
* `PaperLib.PDE.isEvoHybridQVISubsolOn_iff_isFwdHybridQVISubsolOn_timeRev`,
  `PaperLib.PDE.isEvoHybridQVISolOn_iff_classical`.

## References

* M. Bardi and I. Capuzzo-Dolcetta, *Optimal Control and Viscosity Solutions of
  Hamilton-Jacobi-Bellman Equations*, Birkhäuser, 1997, DOI: `10.1007/978-0-8176-4755-1`.
* M. G. Crandall, H. Ishii, and P.-L. Lions, *User's guide to viscosity solutions of second order
  partial differential equations*, Bull. Amer. Math. Soc. **27** (1992), 1–67,
  DOI: `10.1090/s0273-0979-1992-00266-5`.
* S. Dharmatti and M. Ramaswamy, *Hybrid Control Systems and Viscosity Solutions*,
  SIAM J. Control Optim. **44** (2005), 1259–1288, DOI: `10.1137/040618072`.
* G. Barles, *Deterministic Impulse Control Problems*, SIAM J. Control Optim. **23** (1985),
  419–432, DOI: `10.1137/0323027`.
-/

public section

noncomputable section

open Filter InnerProductSpace Metric Set Topology TauCeti.PDE
open scoped Gradient

namespace PaperLib.PDE

/-! ### Section 1: Switching Bellman Operator and Punctured Terminal Domain -/

section SwitchingBellmanOp

variable {E Q : Type*} [Fintype Q]

/-- Discrete switching Bellman operator in `WithTop ℝ`:
$\mathcal{N} u(x, q) = \inf_{q' \in P(q)} (u(x, q') + C(x, q, q'))$, evaluating to `⊤`
whenever `P q = ∅`. -/
def switchingBellmanOp (P : Q → Set Q) (C : E → Q → Q → ℝ)
    (u : E → Q → ℝ) (x : E) (q : Q) : WithTop ℝ :=
  @Finset.inf (WithTop ℝ) Q _ _
    (@Finset.filter Q (· ∈ P q) (Classical.decPred _) Finset.univ)
    (fun q' ↦ ((u x q' + C x q q' : ℝ) : WithTop ℝ))

/-- Definitional unfolding of `switchingBellmanOp`. -/
theorem switchingBellmanOp_def (P : Q → Set Q) (C : E → Q → Q → ℝ)
    (u : E → Q → ℝ) (x : E) (q : Q) :
    switchingBellmanOp P C u x q =
      @Finset.inf (WithTop ℝ) Q _ _
        (@Finset.filter Q (· ∈ P q) (Classical.decPred _) Finset.univ)
        (fun q' ↦ ((u x q' + C x q q' : ℝ) : WithTop ℝ)) := by
  rw [switchingBellmanOp]

/-- `switchingBellmanOp` evaluates to `⊤` if and only if `P q = ∅`. -/
@[simp, grind =]
theorem switchingBellmanOp_eq_top_iff (P : Q → Set Q) (C : E → Q → Q → ℝ)
    (u : E → Q → ℝ) (x : E) (q : Q) :
    switchingBellmanOp P C u x q = ⊤ ↔ P q = ∅ := by
  classical
  rw [switchingBellmanOp_def, Finset.inf_eq_top_iff]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, WithTop.coe_ne_top, imp_false,
    Set.eq_empty_iff_forall_notMem]

/-- Lower-bound characterization for `switchingBellmanOp`:
`(r : WithTop ℝ) ≤ switchingBellmanOp P C u x q ↔ ∀ q' ∈ P q, r ≤ u x q' + C x q q'`. -/
theorem le_switchingBellmanOp_iff (P : Q → Set Q) (C : E → Q → Q → ℝ)
    (u : E → Q → ℝ) (x : E) (q : Q) (r : ℝ) :
    (r : WithTop ℝ) ≤ switchingBellmanOp P C u x q ↔ ∀ q' ∈ P q, r ≤ u x q' + C x q q' := by
  classical
  rw [switchingBellmanOp_def, Finset.le_inf_iff]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, WithTop.coe_le_coe]

/-- Upper-bound characterization for `switchingBellmanOp`:
`switchingBellmanOp P C u x q ≤ (r : WithTop ℝ) ↔ ∃ q' ∈ P q, u x q' + C x q q' ≤ r`. -/
theorem switchingBellmanOp_le_iff (P : Q → Set Q) (C : E → Q → Q → ℝ)
    (u : E → Q → ℝ) (x : E) (q : Q) (r : ℝ) :
    switchingBellmanOp P C u x q ≤ (r : WithTop ℝ) ↔ ∃ q' ∈ P q, u x q' + C x q q' ≤ r := by
  classical
  rw [switchingBellmanOp_def]
  set f : Q → WithTop ℝ := fun q' ↦ ((u x q' + C x q q' : ℝ) : WithTop ℝ)
  set S : Finset Q := @Finset.filter Q (· ∈ P q) (Classical.decPred _) Finset.univ
  have hS : S.inf f ≤ (r : WithTop ℝ) ↔ ∃ q' ∈ S, f q' ≤ (r : WithTop ℝ) := by
    induction S using Finset.induction with
    | empty => simp [WithTop.coe_ne_top]
    | @insert a s _ ih =>
      rw [Finset.inf_insert, min_le_iff, ih]
      simp only [Finset.mem_insert, exists_eq_or_imp]
  simpa only [S, f, Finset.mem_filter, Finset.mem_univ, true_and, WithTop.coe_le_coe] using hS

/-- Monotonicity of `switchingBellmanOp` with respect to `u x ·` on `P q`. -/
theorem switchingBellmanOp_mono (P : Q → Set Q) (C : E → Q → Q → ℝ)
    {u v : E → Q → ℝ} {x : E} {q : Q} (h : ∀ q' ∈ P q, u x q' ≤ v x q') :
    switchingBellmanOp P C u x q ≤ switchingBellmanOp P C v x q := by
  classical
  rw [switchingBellmanOp_def, switchingBellmanOp_def, Finset.le_inf_iff]
  intro q' hq'
  have hmem : q' ∈ P q := (Finset.mem_filter.mp hq').2
  exact (Finset.inf_le hq').trans (WithTop.coe_le_coe.mpr (add_le_add (h q' hmem) le_rfl))

/-- Constant-shift equivariance of `switchingBellmanOp`:
shifting `u` by `c : ℝ` shifts `switchingBellmanOp` by `(c : WithTop ℝ)`. -/
theorem switchingBellmanOp_add_const (P : Q → Set Q) (C : E → Q → Q → ℝ)
    (u : E → Q → ℝ) (x : E) (q : Q) (c : ℝ) :
    switchingBellmanOp P C (fun y q' ↦ u y q' + c) x q =
      switchingBellmanOp P C u x q + (c : WithTop ℝ) := by
  by_cases hP : P q = ∅
  · have h1 : switchingBellmanOp P C (fun y q' ↦ u y q' + c) x q = ⊤ :=
      (switchingBellmanOp_eq_top_iff P C _ x q).mpr hP
    have h2 : switchingBellmanOp P C u x q = ⊤ :=
      (switchingBellmanOp_eq_top_iff P C u x q).mpr hP
    rw [h1, h2, WithTop.top_add]
  · have hne1 : switchingBellmanOp P C (fun y q' ↦ u y q' + c) x q ≠ ⊤ :=
      mt (switchingBellmanOp_eq_top_iff P C _ x q).mp hP
    have hne2 : switchingBellmanOp P C u x q ≠ ⊤ :=
      mt (switchingBellmanOp_eq_top_iff P C u x q).mp hP
    set r1 : ℝ := (switchingBellmanOp P C (fun y q' ↦ u y q' + c) x q).untop hne1
    set r2 : ℝ := (switchingBellmanOp P C u x q).untop hne2
    have hr1 : switchingBellmanOp P C (fun y q' ↦ u y q' + c) x q = (r1 : WithTop ℝ) :=
      (WithTop.coe_untop _ hne1).symm
    have hr2 : switchingBellmanOp P C u x q = (r2 : WithTop ℝ) :=
      (WithTop.coe_untop _ hne2).symm
    rw [hr1, hr2, ← WithTop.coe_add, WithTop.coe_eq_coe]
    apply le_antisymm
    · rw [← WithTop.coe_le_coe, ← hr1, switchingBellmanOp_le_iff]
      obtain ⟨q', hq', hq'le⟩ := (switchingBellmanOp_le_iff P C u x q r2).mp hr2.le
      exact ⟨q', hq', by linarith⟩
    · obtain ⟨q', hq', hq'le⟩ := (switchingBellmanOp_le_iff P C
        (fun y q' ↦ u y q' + c) x q r1).mp hr1.le
      have hle2 := (le_switchingBellmanOp_iff P C u x q r2).mp hr2.ge q' hq'
      linarith

end SwitchingBellmanOp

section QVIDomain

variable {E Q : Type*}

/-- Canonical mode-wise open domain for hybrid Dirichlet QVI problems with closed target set
`𝒜 : Set E` and terminal mode `qTerm : Q`: `𝒜ᶜ` in mode `qTerm`, and `Set.univ` in all other
modes. -/
def qviDomain (𝒜 : Set E) (qTerm : Q) (q : Q) : Set E :=
  let _ : Decidable (q = qTerm) := Classical.propDecidable (q = qTerm)
  if q = qTerm then 𝒜ᶜ else Set.univ

/-- Definitional unfolding of `qviDomain`. -/
theorem qviDomain_def (𝒜 : Set E) (qTerm : Q) (q : Q) :
    qviDomain 𝒜 qTerm q =
      @ite (Set E) (q = qTerm) (Classical.propDecidable _) 𝒜ᶜ Set.univ := by
  rw [qviDomain]

/-- In the terminal mode `qTerm`, `qviDomain 𝒜 qTerm qTerm = 𝒜ᶜ`. -/
@[simp, grind =]
theorem qviDomain_self (𝒜 : Set E) (qTerm : Q) :
    qviDomain 𝒜 qTerm qTerm = 𝒜ᶜ := by
  rw [qviDomain_def]
  exact @ite_eq_left_iff _ (qTerm = qTerm) (Classical.propDecidable _) _ _ |>.mpr
    fun h ↦ (h rfl).elim

/-- Away from `qTerm`, `qviDomain 𝒜 qTerm q = Set.univ`. -/
@[simp, grind =]
theorem qviDomain_of_ne (𝒜 : Set E) {qTerm q : Q} (hq : q ≠ qTerm) :
    qviDomain 𝒜 qTerm q = Set.univ := by
  rw [qviDomain_def]
  exact @ite_eq_right_iff _ (q = qTerm) (Classical.propDecidable _) _ _ |>.mpr
    fun h ↦ (hq h).elim

/-- Membership characterization for `qviDomain`. -/
theorem mem_qviDomain_iff {𝒜 : Set E} {qTerm q : Q} {x : E} :
    x ∈ qviDomain 𝒜 qTerm q ↔ (q = qTerm → x ∉ 𝒜) := by
  by_cases hq : q = qTerm
  · subst hq; simp
  · simp [hq]

/-- When `𝒜` is closed in `E`, `qviDomain 𝒜 qTerm q` is open for every mode `q`. -/
theorem isOpen_qviDomain [TopologicalSpace E] {𝒜 : Set E} (h𝒜 : IsClosed 𝒜) (qTerm q : Q) :
    IsOpen (qviDomain 𝒜 qTerm q) := by
  by_cases hq : q = qTerm
  · subst hq; simp [h𝒜.isOpen_compl]
  · simp [hq, isOpen_univ]

end QVIDomain

/-! ### Section 2: Stationary Hybrid HJB–QVI Viscosity Solutions -/

section StationaryHelpers

private lemma gradient_add_norm_sq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (φ : E → ℝ) (x₀ : E) (hφ : DifferentiableAt ℝ φ x₀) :
    gradient (fun y ↦ φ y + ‖y - x₀‖ ^ 2) x₀ = gradient φ x₀ := by
  have hnorm : DifferentiableAt ℝ (fun y : E ↦ ‖y - x₀‖ ^ 2) x₀ :=
    (TauCeti.hasGradientAt_norm_sq_sub x₀ x₀).differentiableAt
  have hgrad0 : (toDual ℝ E).symm (fderiv ℝ (fun y : E ↦ ‖y - x₀‖ ^ 2) x₀) = 0 := by
    simpa [gradient] using (TauCeti.hasGradientAt_norm_sq_sub x₀ x₀).gradient
  have hf : fderiv ℝ (fun y ↦ φ y + ‖y - x₀‖ ^ 2) x₀ =
      fderiv ℝ φ x₀ + fderiv ℝ (fun y : E ↦ ‖y - x₀‖ ^ 2) x₀ :=
    fderiv_add hφ hnorm
  simp only [gradient, hf, map_add, hgrad0, add_zero]

private lemma fderiv_eq_of_touchesFromAboveOn {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {Ω : Set E} (hΩ : IsOpen Ω) {u φ : E → ℝ} {x₀ : E}
    (hu : DifferentiableAt ℝ u x₀) (hφ : DifferentiableAt ℝ φ x₀)
    (ht : TouchesFromAboveOn Ω u φ x₀) :
    gradient φ x₀ = gradient u x₀ := by
  rw [touchesFromAboveOn_iff] at ht
  rcases ht with ⟨hx₀, _, hle⟩
  rw [nhdsWithin_eq_nhds.mpr (hΩ.mem_nhds hx₀)] at hle
  have hmax : IsLocalMax (u - φ) x₀ := hle.mono fun y hy ↦ by simp only [Pi.sub_apply]; linarith
  have h0 : fderiv ℝ u x₀ - fderiv ℝ φ x₀ = 0 := by
    simpa [fderiv_sub hu hφ] using hmax.fderiv_eq_zero
  have hf : fderiv ℝ φ x₀ = fderiv ℝ u x₀ := (sub_eq_zero.mp h0).symm
  simp only [gradient, hf]

end StationaryHelpers

section StationaryQVI

variable {E Q : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- `u : E → Q → ℝ` is a viscosity **subsolution** of the stationary hybrid HJB–QVI
$\max\bigl(u(x,q) - \mathcal{N}u(x,q),\; \lambda u(x,q) + H(x, q, \nabla u(x,q))\bigr) = 0$
on mode-wise domains `Ω : Q → Set E`. -/
def IsHybridQVISubsolOn (H : E → Q → E → ℝ) (P : Q → Set Q) (C : E → Q → Q → ℝ)
    (lam : ℝ) (Ω : Q → Set E) (u : E → Q → ℝ) : Prop :=
  ∀ (q : Q) (x₀ : E) (φ : E → ℝ),
    ContDiffAt ℝ 1 φ x₀ → TouchesFromAboveOn (Ω q) (fun x ↦ u x q) φ x₀ →
      (∀ q' ∈ P q, u x₀ q ≤ u x₀ q' + C x₀ q q') ∧
        lam * u x₀ q + H x₀ q (gradient φ x₀) ≤ 0

/-- `u : E → Q → ℝ` is a viscosity **supersolution** of the stationary hybrid HJB–QVI
$\max\bigl(u(x,q) - \mathcal{N}u(x,q),\; \lambda u(x,q) + H(x, q, \nabla u(x,q))\bigr) = 0$
on mode-wise domains `Ω : Q → Set E`. -/
def IsHybridQVISupersolOn (H : E → Q → E → ℝ) (P : Q → Set Q) (C : E → Q → Q → ℝ)
    (lam : ℝ) (Ω : Q → Set E) (u : E → Q → ℝ) : Prop :=
  ∀ (q : Q) (x₀ : E) (φ : E → ℝ),
    ContDiffAt ℝ 1 φ x₀ → TouchesFromBelowOn (Ω q) (fun x ↦ u x q) φ x₀ →
      (∃ q' ∈ P q, u x₀ q' + C x₀ q q' ≤ u x₀ q) ∨
        0 ≤ lam * u x₀ q + H x₀ q (gradient φ x₀)

/-- `u : E → Q → ℝ` is a viscosity **solution** of the stationary hybrid HJB–QVI on `Ω`. -/
def IsHybridQVISolOn (H : E → Q → E → ℝ) (P : Q → Set Q) (C : E → Q → Q → ℝ)
    (lam : ℝ) (Ω : Q → Set E) (u : E → Q → ℝ) : Prop :=
  IsHybridQVISubsolOn H P C lam Ω u ∧ IsHybridQVISupersolOn H P C lam Ω u

/-- Dirichlet boundary wrapper for the stationary hybrid HJB–QVI on `qviDomain 𝒜 qTerm`
with prescribed terminal datum `g : E → ℝ` on `𝒜 × {qTerm}`. -/
def IsHybridQVIDirichletSol (H : E → Q → E → ℝ) (P : Q → Set Q) (C : E → Q → Q → ℝ)
    (lam : ℝ) (𝒜 : Set E) (qTerm : Q) (g : E → ℝ) (u : E → Q → ℝ) : Prop :=
  IsHybridQVISolOn H P C lam (qviDomain 𝒜 qTerm) u ∧ ∀ x ∈ 𝒜, u x qTerm = g x

/-- Definitional unfolding of `IsHybridQVISubsolOn`. -/
theorem isHybridQVISubsolOn_def (H : E → Q → E → ℝ) (P : Q → Set Q) (C : E → Q → Q → ℝ)
    (lam : ℝ) (Ω : Q → Set E) (u : E → Q → ℝ) :
    IsHybridQVISubsolOn H P C lam Ω u =
      (∀ (q : Q) (x₀ : E) (φ : E → ℝ),
        ContDiffAt ℝ 1 φ x₀ → TouchesFromAboveOn (Ω q) (fun x ↦ u x q) φ x₀ →
          (∀ q' ∈ P q, u x₀ q ≤ u x₀ q' + C x₀ q q') ∧
            lam * u x₀ q + H x₀ q (gradient φ x₀) ≤ 0) := by
  rw [IsHybridQVISubsolOn]

/-- Definitional unfolding of `IsHybridQVISupersolOn`. -/
theorem isHybridQVISupersolOn_def (H : E → Q → E → ℝ) (P : Q → Set Q) (C : E → Q → Q → ℝ)
    (lam : ℝ) (Ω : Q → Set E) (u : E → Q → ℝ) :
    IsHybridQVISupersolOn H P C lam Ω u =
      (∀ (q : Q) (x₀ : E) (φ : E → ℝ),
        ContDiffAt ℝ 1 φ x₀ → TouchesFromBelowOn (Ω q) (fun x ↦ u x q) φ x₀ →
          (∃ q' ∈ P q, u x₀ q' + C x₀ q q' ≤ u x₀ q) ∨
            0 ≤ lam * u x₀ q + H x₀ q (gradient φ x₀)) := by
  rw [IsHybridQVISupersolOn]

/-- Definitional unfolding of `IsHybridQVISolOn`. -/
theorem isHybridQVISolOn_def (H : E → Q → E → ℝ) (P : Q → Set Q) (C : E → Q → Q → ℝ)
    (lam : ℝ) (Ω : Q → Set E) (u : E → Q → ℝ) :
    IsHybridQVISolOn H P C lam Ω u =
      (IsHybridQVISubsolOn H P C lam Ω u ∧ IsHybridQVISupersolOn H P C lam Ω u) := by
  rw [IsHybridQVISolOn]

/-- Definitional unfolding of `IsHybridQVIDirichletSol`. -/
theorem isHybridQVIDirichletSol_def (H : E → Q → E → ℝ) (P : Q → Set Q) (C : E → Q → Q → ℝ)
    (lam : ℝ) (𝒜 : Set E) (qTerm : Q) (g : E → ℝ) (u : E → Q → ℝ) :
    IsHybridQVIDirichletSol H P C lam 𝒜 qTerm g u =
      (IsHybridQVISolOn H P C lam (qviDomain 𝒜 qTerm) u ∧ ∀ x ∈ 𝒜, u x qTerm = g x) := by
  rw [IsHybridQVIDirichletSol]

@[grind =]
theorem isHybridQVISubsolOn_iff {H : E → Q → E → ℝ} {P : Q → Set Q} {C : E → Q → Q → ℝ}
    {lam : ℝ} {Ω : Q → Set E} {u : E → Q → ℝ} :
    IsHybridQVISubsolOn H P C lam Ω u ↔
      ∀ (q : Q) (x₀ : E) (φ : E → ℝ),
        ContDiffAt ℝ 1 φ x₀ → TouchesFromAboveOn (Ω q) (fun x ↦ u x q) φ x₀ →
          (∀ q' ∈ P q, u x₀ q ≤ u x₀ q' + C x₀ q q') ∧
            lam * u x₀ q + H x₀ q (gradient φ x₀) ≤ 0 := by
  rw [isHybridQVISubsolOn_def]

@[grind =]
theorem isHybridQVISupersolOn_iff {H : E → Q → E → ℝ} {P : Q → Set Q} {C : E → Q → Q → ℝ}
    {lam : ℝ} {Ω : Q → Set E} {u : E → Q → ℝ} :
    IsHybridQVISupersolOn H P C lam Ω u ↔
      ∀ (q : Q) (x₀ : E) (φ : E → ℝ),
        ContDiffAt ℝ 1 φ x₀ → TouchesFromBelowOn (Ω q) (fun x ↦ u x q) φ x₀ →
          (∃ q' ∈ P q, u x₀ q' + C x₀ q q' ≤ u x₀ q) ∨
            0 ≤ lam * u x₀ q + H x₀ q (gradient φ x₀) := by
  rw [isHybridQVISupersolOn_def]

@[simp, grind =]
theorem isHybridQVISolOn_iff {H : E → Q → E → ℝ} {P : Q → Set Q} {C : E → Q → Q → ℝ}
    {lam : ℝ} {Ω : Q → Set E} {u : E → Q → ℝ} :
    IsHybridQVISolOn H P C lam Ω u ↔
      IsHybridQVISubsolOn H P C lam Ω u ∧ IsHybridQVISupersolOn H P C lam Ω u := by
  rw [isHybridQVISolOn_def]

@[grind =]
theorem isHybridQVIDirichletSol_iff {H : E → Q → E → ℝ} {P : Q → Set Q} {C : E → Q → Q → ℝ}
    {lam : ℝ} {𝒜 : Set E} {qTerm : Q} {g : E → ℝ} {u : E → Q → ℝ} :
    IsHybridQVIDirichletSol H P C lam 𝒜 qTerm g u ↔
      IsHybridQVISolOn H P C lam (qviDomain 𝒜 qTerm) u ∧ ∀ x ∈ 𝒜, u x qTerm = g x := by
  rw [isHybridQVIDirichletSol_def]

/-- Outside `qviDomain 𝒜 qTerm q`, a Dirichlet solution `u` takes the boundary datum `g x`. -/
theorem IsHybridQVIDirichletSol.eq_of_notMem_qviDomain {H : E → Q → E → ℝ} {P : Q → Set Q}
    {C : E → Q → Q → ℝ} {lam : ℝ} {𝒜 : Set E} {qTerm : Q} {g : E → ℝ} {u : E → Q → ℝ}
    (hu : IsHybridQVIDirichletSol H P C lam 𝒜 qTerm g u) {q : Q} {x : E}
    (hx : x ∉ qviDomain 𝒜 qTerm q) : u x q = g x := by
  rw [mem_qviDomain_iff, not_forall] at hx
  rcases hx with ⟨rfl, hx𝒜⟩
  exact hu.2 x (not_not.mp hx𝒜)

/-- Characterization of `IsHybridQVISubsolOn` using `switchingBellmanOp` in `WithTop ℝ`. -/
theorem isHybridQVISubsolOn_iff_switchingBellmanOp [Fintype Q] {H : E → Q → E → ℝ}
    {P : Q → Set Q} {C : E → Q → Q → ℝ} {lam : ℝ} {Ω : Q → Set E} {u : E → Q → ℝ} :
    IsHybridQVISubsolOn H P C lam Ω u ↔
      ∀ (q : Q) (x₀ : E) (φ : E → ℝ),
        ContDiffAt ℝ 1 φ x₀ → TouchesFromAboveOn (Ω q) (fun x ↦ u x q) φ x₀ →
          ((u x₀ q : ℝ) : WithTop ℝ) ≤ switchingBellmanOp P C u x₀ q ∧
            lam * u x₀ q + H x₀ q (gradient φ x₀) ≤ 0 := by
  simp only [isHybridQVISubsolOn_iff, le_switchingBellmanOp_iff]

/-- Characterization of `IsHybridQVISupersolOn` using `switchingBellmanOp` in `WithTop ℝ`. -/
theorem isHybridQVISupersolOn_iff_switchingBellmanOp [Fintype Q] {H : E → Q → E → ℝ}
    {P : Q → Set Q} {C : E → Q → Q → ℝ} {lam : ℝ} {Ω : Q → Set E} {u : E → Q → ℝ} :
    IsHybridQVISupersolOn H P C lam Ω u ↔
      ∀ (q : Q) (x₀ : E) (φ : E → ℝ),
        ContDiffAt ℝ 1 φ x₀ → TouchesFromBelowOn (Ω q) (fun x ↦ u x q) φ x₀ →
          switchingBellmanOp P C u x₀ q ≤ (u x₀ q : WithTop ℝ) ∨
            0 ≤ lam * u x₀ q + H x₀ q (gradient φ x₀) := by
  simp only [isHybridQVISupersolOn_iff, switchingBellmanOp_le_iff]

/-- Open-subdomain monotonicity for `IsHybridQVISubsolOn`. -/
theorem IsHybridQVISubsolOn.mono {H : E → Q → E → ℝ} {P : Q → Set Q} {C : E → Q → Q → ℝ}
    {lam : ℝ} {Ω Ω' : Q → Set E} {u : E → Q → ℝ}
    (hu : IsHybridQVISubsolOn H P C lam Ω u) (hΩ' : ∀ q, IsOpen (Ω' q)) (hsub : ∀ q, Ω' q ⊆ Ω q) :
    IsHybridQVISubsolOn H P C lam Ω' u := fun q x₀ φ hφ ht ↦ by
  rw [touchesFromAboveOn_iff] at ht
  have ht' : TouchesFromAboveOn (Ω q) (fun x ↦ u x q) φ x₀ := by
    rw [touchesFromAboveOn_iff]
    refine ⟨hsub q ht.1, ht.2.1, ?_⟩
    have hle := ht.2.2
    rw [nhdsWithin_eq_nhds.mpr ((hΩ' q).mem_nhds ht.1)] at hle
    exact hle.filter_mono nhdsWithin_le_nhds
  exact hu q x₀ φ hφ ht'

/-- Open-subdomain monotonicity for `IsHybridQVISupersolOn`. -/
theorem IsHybridQVISupersolOn.mono {H : E → Q → E → ℝ} {P : Q → Set Q} {C : E → Q → Q → ℝ}
    {lam : ℝ} {Ω Ω' : Q → Set E} {u : E → Q → ℝ}
    (hu : IsHybridQVISupersolOn H P C lam Ω u) (hΩ' : ∀ q, IsOpen (Ω' q))
    (hsub : ∀ q, Ω' q ⊆ Ω q) :
    IsHybridQVISupersolOn H P C lam Ω' u := fun q x₀ φ hφ ht ↦ by
  rw [touchesFromBelowOn_iff] at ht
  have ht' : TouchesFromBelowOn (Ω q) (fun x ↦ u x q) φ x₀ := by
    rw [touchesFromBelowOn_iff]
    refine ⟨hsub q ht.1, ht.2.1, ?_⟩
    have hle := ht.2.2
    rw [nhdsWithin_eq_nhds.mpr ((hΩ' q).mem_nhds ht.1)] at hle
    exact hle.filter_mono nhdsWithin_le_nhds
  exact hu q x₀ φ hφ ht'

/-- Open-subdomain monotonicity for `IsHybridQVISolOn`. -/
theorem IsHybridQVISolOn.mono {H : E → Q → E → ℝ} {P : Q → Set Q} {C : E → Q → Q → ℝ}
    {lam : ℝ} {Ω Ω' : Q → Set E} {u : E → Q → ℝ}
    (hu : IsHybridQVISolOn H P C lam Ω u) (hΩ' : ∀ q, IsOpen (Ω' q)) (hsub : ∀ q, Ω' q ⊆ Ω q) :
    IsHybridQVISolOn H P C lam Ω' u :=
  ⟨hu.1.mono hΩ' hsub, hu.2.mono hΩ' hsub⟩

/-- Congruence of `IsHybridQVISubsolOn` under pointwise equality of `u` on `Ω` (and `P`-targets),
`H`, and `C`. -/
theorem IsHybridQVISubsolOn.congr {H₁ H₂ : E → Q → E → ℝ} {P : Q → Set Q}
    {C₁ C₂ : E → Q → Q → ℝ} {lam : ℝ} {Ω : Q → Set E} {u₁ u₂ : E → Q → ℝ}
    (hu : IsHybridQVISubsolOn H₁ P C₁ lam Ω u₁)
    (hH : ∀ q, ∀ x ∈ Ω q, ∀ p, H₁ x q p = H₂ x q p)
    (hC : ∀ q, ∀ x ∈ Ω q, ∀ q' ∈ P q, C₁ x q q' = C₂ x q q')
    (hu_eq : ∀ q, ∀ x ∈ Ω q, u₁ x q = u₂ x q)
    (hu_sw : ∀ q, ∀ x ∈ Ω q, ∀ q' ∈ P q, u₁ x q' = u₂ x q') :
    IsHybridQVISubsolOn H₂ P C₂ lam Ω u₂ := fun q x₀ φ hφ ht ↦ by
  rw [touchesFromAboveOn_iff] at ht
  have ht' : TouchesFromAboveOn (Ω q) (fun x ↦ u₁ x q) φ x₀ := by
    rw [touchesFromAboveOn_iff]
    refine ⟨ht.1, (hu_eq q x₀ ht.1).trans ht.2.1, ?_⟩
    filter_upwards [ht.2.2, self_mem_nhdsWithin] with y hy hyΩ
    rw [hu_eq q y hyΩ]
    exact hy
  obtain ⟨hsw, hpde⟩ := hu q x₀ φ hφ ht'
  refine ⟨fun q' hq' ↦ ?_, ?_⟩
  · have := hsw q' hq'
    rwa [hu_eq q x₀ ht.1, hu_sw q x₀ ht.1 q' hq', hC q x₀ ht.1 q' hq'] at this
  · rwa [hu_eq q x₀ ht.1, hH q x₀ ht.1 (gradient φ x₀)] at hpde

/-- Congruence of `IsHybridQVISupersolOn`. -/
theorem IsHybridQVISupersolOn.congr {H₁ H₂ : E → Q → E → ℝ} {P : Q → Set Q}
    {C₁ C₂ : E → Q → Q → ℝ} {lam : ℝ} {Ω : Q → Set E} {u₁ u₂ : E → Q → ℝ}
    (hu : IsHybridQVISupersolOn H₁ P C₁ lam Ω u₁)
    (hH : ∀ q, ∀ x ∈ Ω q, ∀ p, H₁ x q p = H₂ x q p)
    (hC : ∀ q, ∀ x ∈ Ω q, ∀ q' ∈ P q, C₁ x q q' = C₂ x q q')
    (hu_eq : ∀ q, ∀ x ∈ Ω q, u₁ x q = u₂ x q)
    (hu_sw : ∀ q, ∀ x ∈ Ω q, ∀ q' ∈ P q, u₁ x q' = u₂ x q') :
    IsHybridQVISupersolOn H₂ P C₂ lam Ω u₂ := fun q x₀ φ hφ ht ↦ by
  rw [touchesFromBelowOn_iff] at ht
  have ht' : TouchesFromBelowOn (Ω q) (fun x ↦ u₁ x q) φ x₀ := by
    rw [touchesFromBelowOn_iff]
    refine ⟨ht.1, (hu_eq q x₀ ht.1).trans ht.2.1, ?_⟩
    filter_upwards [ht.2.2, self_mem_nhdsWithin] with y hy hyΩ
    rw [hu_eq q y hyΩ]
    exact hy
  rcases hu q x₀ φ hφ ht' with ⟨q', hq', hle⟩ | hpde
  · left; refine ⟨q', hq', ?_⟩
    rwa [hu_eq q x₀ ht.1, hu_sw q x₀ ht.1 q' hq', hC q x₀ ht.1 q' hq'] at hle
  · right
    rwa [hu_eq q x₀ ht.1, hH q x₀ ht.1 (gradient φ x₀)] at hpde

/-- **Strict-touching equivalence for stationary hybrid QVI subsolutions**:
testing against `TouchesFromAboveOn` is equivalent to testing against `StrictTouchesFromAboveOn`. -/
theorem isHybridQVISubsolOn_iff_strict {H : E → Q → E → ℝ} {P : Q → Set Q} {C : E → Q → Q → ℝ}
    {lam : ℝ} {Ω : Q → Set E} {u : E → Q → ℝ} :
    IsHybridQVISubsolOn H P C lam Ω u ↔
      ∀ (q : Q) (x₀ : E) (φ : E → ℝ),
        ContDiffAt ℝ 1 φ x₀ → StrictTouchesFromAboveOn (Ω q) (fun x ↦ u x q) φ x₀ →
          (∀ q' ∈ P q, u x₀ q ≤ u x₀ q' + C x₀ q q') ∧
            lam * u x₀ q + H x₀ q (gradient φ x₀) ≤ 0 := by
  rw [isHybridQVISubsolOn_iff]
  refine ⟨fun h q x₀ φ hφ ht ↦ h q x₀ φ hφ ht.touchesFromAboveOn, fun h q x₀ φ hφ ht ↦ ?_⟩
  let ψ : E → ℝ := fun y ↦ φ y + ‖y - x₀‖ ^ 2
  have hψ_cd : ContDiffAt ℝ 1 ψ x₀ :=
    hφ.add (((contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)).contDiffAt.of_le le_top)
  have hψ_st : StrictTouchesFromAboveOn (Ω q) (fun x ↦ u x q) ψ x₀ := by
    rw [touchesFromAboveOn_iff] at ht
    rw [strictTouchesFromAboveOn_iff]
    refine ⟨ht.1, by simp [ψ, ht.2.1], ht.2.2.mono fun y hy hne ↦ ?_⟩
    have hpos : 0 < ‖y - x₀‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne))
    dsimp only [ψ]; linarith
  have hres := h q x₀ ψ hψ_cd hψ_st
  rwa [gradient_add_norm_sq φ x₀ (hφ.differentiableAt one_ne_zero)] at hres

/-- **Strict-touching equivalence for stationary hybrid QVI supersolutions**:
testing against `TouchesFromBelowOn` is equivalent to testing against `StrictTouchesFromBelowOn`. -/
theorem isHybridQVISupersolOn_iff_strict {H : E → Q → E → ℝ} {P : Q → Set Q} {C : E → Q → Q → ℝ}
    {lam : ℝ} {Ω : Q → Set E} {u : E → Q → ℝ} :
    IsHybridQVISupersolOn H P C lam Ω u ↔
      ∀ (q : Q) (x₀ : E) (φ : E → ℝ),
        ContDiffAt ℝ 1 φ x₀ → StrictTouchesFromBelowOn (Ω q) (fun x ↦ u x q) φ x₀ →
          (∃ q' ∈ P q, u x₀ q' + C x₀ q q' ≤ u x₀ q) ∨
            0 ≤ lam * u x₀ q + H x₀ q (gradient φ x₀) := by
  rw [isHybridQVISupersolOn_iff]
  refine ⟨fun h q x₀ φ hφ ht ↦ h q x₀ φ hφ ht.touchesFromBelowOn, fun h q x₀ φ hφ ht ↦ ?_⟩
  let ψ : E → ℝ := fun y ↦ φ y - ‖y - x₀‖ ^ 2
  have hψ_cd : ContDiffAt ℝ 1 ψ x₀ :=
    hφ.sub (((contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)).contDiffAt.of_le le_top)
  have hψ_st : StrictTouchesFromBelowOn (Ω q) (fun x ↦ u x q) ψ x₀ := by
    rw [touchesFromBelowOn_iff] at ht
    rw [strictTouchesFromBelowOn_iff]
    refine ⟨ht.1, by simp [ψ, ht.2.1], ht.2.2.mono fun y hy hne ↦ ?_⟩
    have hpos : 0 < ‖y - x₀‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne))
    dsimp only [ψ]; linarith
  have hg : gradient ψ x₀ = gradient φ x₀ := by
    have hnorm : DifferentiableAt ℝ (fun y : E ↦ ‖y - x₀‖ ^ 2) x₀ :=
      (TauCeti.hasGradientAt_norm_sq_sub x₀ x₀).differentiableAt
    have hgrad0 : (toDual ℝ E).symm (fderiv ℝ (fun y : E ↦ ‖y - x₀‖ ^ 2) x₀) = 0 := by
      simpa [gradient] using (TauCeti.hasGradientAt_norm_sq_sub x₀ x₀).gradient
    have hf : fderiv ℝ ψ x₀ = fderiv ℝ φ x₀ - fderiv ℝ (fun y : E ↦ ‖y - x₀‖ ^ 2) x₀ :=
      fderiv_sub (hφ.differentiableAt one_ne_zero) hnorm
    simp only [gradient, hf, map_sub, hgrad0, sub_zero]
  have hres := h q x₀ ψ hψ_cd hψ_st
  rwa [hg] at hres

/-- **Classical $C^1$ bridge for stationary hybrid QVI subsolutions** on open mode domains `Ω`. -/
theorem isHybridQVISubsolOn_iff_classical {H : E → Q → E → ℝ} {P : Q → Set Q}
    {C : E → Q → Q → ℝ} {lam : ℝ} {Ω : Q → Set E} (hΩ : ∀ q, IsOpen (Ω q))
    {u : E → Q → ℝ} (hu : ∀ q, ContDiffOn ℝ 1 (fun x ↦ u x q) (Ω q)) :
    IsHybridQVISubsolOn H P C lam Ω u ↔
      ∀ q, ∀ x₀ ∈ Ω q,
        (∀ q' ∈ P q, u x₀ q ≤ u x₀ q' + C x₀ q q') ∧
          lam * u x₀ q + H x₀ q (gradient (fun x ↦ u x q) x₀) ≤ 0 := by
  rw [isHybridQVISubsolOn_iff]
  refine ⟨fun h q x₀ hx₀ ↦ ?_, fun h q x₀ φ hφ ht ↦ ?_⟩
  · exact h q x₀ (fun x ↦ u x q) ((hu q).contDiffAt ((hΩ q).mem_nhds hx₀))
      (touchesFromAboveOn_iff.mpr ⟨hx₀, rfl, .of_forall fun _ ↦ le_rfl⟩)
  · have hx₀ := (touchesFromAboveOn_iff.mp ht).1
    have hu_diff : DifferentiableAt ℝ (fun x ↦ u x q) x₀ :=
      ((hu q).contDiffAt ((hΩ q).mem_nhds hx₀)).differentiableAt one_ne_zero
    rw [fderiv_eq_of_touchesFromAboveOn (hΩ q) hu_diff (hφ.differentiableAt one_ne_zero) ht]
    exact h q x₀ hx₀

/-- **Classical $C^1$ bridge for stationary hybrid QVI supersolutions** on open mode domains `Ω`. -/
theorem isHybridQVISupersolOn_iff_classical {H : E → Q → E → ℝ} {P : Q → Set Q}
    {C : E → Q → Q → ℝ} {lam : ℝ} {Ω : Q → Set E} (hΩ : ∀ q, IsOpen (Ω q))
    {u : E → Q → ℝ} (hu : ∀ q, ContDiffOn ℝ 1 (fun x ↦ u x q) (Ω q)) :
    IsHybridQVISupersolOn H P C lam Ω u ↔
      ∀ q, ∀ x₀ ∈ Ω q,
        (∃ q' ∈ P q, u x₀ q' + C x₀ q q' ≤ u x₀ q) ∨
          0 ≤ lam * u x₀ q + H x₀ q (gradient (fun x ↦ u x q) x₀) := by
  rw [isHybridQVISupersolOn_iff]
  refine ⟨fun h q x₀ hx₀ ↦ ?_, fun h q x₀ φ hφ ht ↦ ?_⟩
  · exact h q x₀ (fun x ↦ u x q) ((hu q).contDiffAt ((hΩ q).mem_nhds hx₀))
      (touchesFromBelowOn_iff.mpr ⟨hx₀, rfl, .of_forall fun _ ↦ le_rfl⟩)
  · have hx₀ := (touchesFromBelowOn_iff.mp ht).1
    have hu_diff : DifferentiableAt ℝ (fun x ↦ u x q) x₀ :=
      ((hu q).contDiffAt ((hΩ q).mem_nhds hx₀)).differentiableAt one_ne_zero
    have ht_neg : TouchesFromAboveOn (Ω q) (fun x ↦ -u x q) (fun x ↦ -φ x) x₀ :=
      touchesFromBelowOn_iff_neg.mp ht
    have hg := fderiv_eq_of_touchesFromAboveOn (hΩ q) hu_diff.neg
      (hφ.differentiableAt one_ne_zero).neg ht_neg
    simp only [TauCeti.gradient_neg, neg_inj] at hg
    rw [hg]
    exact h q x₀ hx₀

/-- **Classical $C^1$ equivalence for stationary hybrid QVI solutions** on open mode domains `Ω`. -/
theorem isHybridQVISolOn_iff_classical {H : E → Q → E → ℝ} {P : Q → Set Q}
    {C : E → Q → Q → ℝ} {lam : ℝ} {Ω : Q → Set E} (hΩ : ∀ q, IsOpen (Ω q))
    {u : E → Q → ℝ} (hu : ∀ q, ContDiffOn ℝ 1 (fun x ↦ u x q) (Ω q)) :
    IsHybridQVISolOn H P C lam Ω u ↔
      ∀ q, ∀ x₀ ∈ Ω q,
        ((∀ q' ∈ P q, u x₀ q ≤ u x₀ q' + C x₀ q q') ∧
          lam * u x₀ q + H x₀ q (gradient (fun x ↦ u x q) x₀) ≤ 0) ∧
        ((∃ q' ∈ P q, u x₀ q' + C x₀ q q' ≤ u x₀ q) ∨
          0 ≤ lam * u x₀ q + H x₀ q (gradient (fun x ↦ u x q) x₀)) := by
  rw [isHybridQVISolOn_iff, isHybridQVISubsolOn_iff_classical hΩ hu,
    isHybridQVISupersolOn_iff_classical hΩ hu]
  exact ⟨fun ⟨h1, h2⟩ q x₀ hx₀ ↦ ⟨h1 q x₀ hx₀, h2 q x₀ hx₀⟩,
    fun h ↦ ⟨fun q x₀ hx₀ ↦ (h q x₀ hx₀).1, fun q x₀ hx₀ ↦ (h q x₀ hx₀).2⟩⟩

end StationaryQVI

/-! ### Section 3: Evolutionary (Backward and Forward) Hybrid HJB–QVI Viscosity Solutions -/

section EvoHelpers

private lemma deriv_add_spaceTimeQuad {E : Type*} [NormedAddCommGroup E]
    (φ : ℝ → E → ℝ) (t₀ : ℝ) (x₀ : E) (hφt : DifferentiableAt ℝ (fun t ↦ φ t x₀) t₀) :
    deriv (fun t ↦ φ t x₀ + ((t - t₀) ^ 2 + ‖x₀ - x₀‖ ^ 2)) t₀ =
      deriv (fun t ↦ φ t x₀) t₀ := by
  have hq : HasDerivAt (fun t : ℝ ↦ (t - t₀) ^ 2 + ‖x₀ - x₀‖ ^ 2) 0 t₀ := by
    have h1 : HasDerivAt (fun t : ℝ ↦ t - t₀) 1 t₀ := (hasDerivAt_id t₀).sub_const t₀
    have h2 : HasDerivAt (fun t : ℝ ↦ (t - t₀) ^ 2) ((2 : ℕ) * (t₀ - t₀) ^ (2 - 1) * 1) t₀ :=
      h1.pow 2
    simpa using h2.add_const (‖x₀ - x₀‖ ^ 2)
  exact (hφt.hasDerivAt.add hq).deriv.trans (add_zero _)

private lemma deriv_sub_spaceTimeQuad {E : Type*} [NormedAddCommGroup E]
    (φ : ℝ → E → ℝ) (t₀ : ℝ) (x₀ : E) (hφt : DifferentiableAt ℝ (fun t ↦ φ t x₀) t₀) :
    deriv (fun t ↦ φ t x₀ - ((t - t₀) ^ 2 + ‖x₀ - x₀‖ ^ 2)) t₀ =
      deriv (fun t ↦ φ t x₀) t₀ := by
  have hq : HasDerivAt (fun t : ℝ ↦ (t - t₀) ^ 2 + ‖x₀ - x₀‖ ^ 2) 0 t₀ := by
    have h1 : HasDerivAt (fun t : ℝ ↦ t - t₀) 1 t₀ := (hasDerivAt_id t₀).sub_const t₀
    have h2 : HasDerivAt (fun t : ℝ ↦ (t - t₀) ^ 2) ((2 : ℕ) * (t₀ - t₀) ^ (2 - 1) * 1) t₀ :=
      h1.pow 2
    simpa using h2.add_const (‖x₀ - x₀‖ ^ 2)
  exact (hφt.hasDerivAt.sub hq).deriv.trans (sub_zero _)

private lemma gradient_add_spaceTimeQuad {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (φ : ℝ → E → ℝ) (t₀ : ℝ) (x₀ : E)
    (hφx : DifferentiableAt ℝ (fun x ↦ φ t₀ x) x₀) :
    gradient (fun x ↦ φ t₀ x + ((t₀ - t₀) ^ 2 + ‖x - x₀‖ ^ 2)) x₀ =
      gradient (φ t₀) x₀ := by
  have hnorm : DifferentiableAt ℝ (fun x : E ↦ (t₀ - t₀) ^ 2 + ‖x - x₀‖ ^ 2) x₀ :=
    ((TauCeti.hasGradientAt_norm_sq_sub x₀ x₀).differentiableAt).const_add ((t₀ - t₀) ^ 2)
  have hgrad0 : (toDual ℝ E).symm
      (fderiv ℝ (fun x : E ↦ (t₀ - t₀) ^ 2 + ‖x - x₀‖ ^ 2) x₀) = 0 := by
    rw [fderiv_const_add]
    simpa [gradient] using (TauCeti.hasGradientAt_norm_sq_sub x₀ x₀).gradient
  have hf : fderiv ℝ (fun x ↦ φ t₀ x + ((t₀ - t₀) ^ 2 + ‖x - x₀‖ ^ 2)) x₀ =
      fderiv ℝ (φ t₀) x₀ + fderiv ℝ (fun x : E ↦ (t₀ - t₀) ^ 2 + ‖x - x₀‖ ^ 2) x₀ :=
    fderiv_add hφx hnorm
  simp only [gradient, hf, map_add, hgrad0, add_zero]

private lemma gradient_sub_spaceTimeQuad {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (φ : ℝ → E → ℝ) (t₀ : ℝ) (x₀ : E)
    (hφx : DifferentiableAt ℝ (fun x ↦ φ t₀ x) x₀) :
    gradient (fun x ↦ φ t₀ x - ((t₀ - t₀) ^ 2 + ‖x - x₀‖ ^ 2)) x₀ =
      gradient (φ t₀) x₀ := by
  have hnorm : DifferentiableAt ℝ (fun x : E ↦ (t₀ - t₀) ^ 2 + ‖x - x₀‖ ^ 2) x₀ :=
    ((TauCeti.hasGradientAt_norm_sq_sub x₀ x₀).differentiableAt).const_add ((t₀ - t₀) ^ 2)
  have hgrad0 : (toDual ℝ E).symm
      (fderiv ℝ (fun x : E ↦ (t₀ - t₀) ^ 2 + ‖x - x₀‖ ^ 2) x₀) = 0 := by
    rw [fderiv_const_add]
    simpa [gradient] using (TauCeti.hasGradientAt_norm_sq_sub x₀ x₀).gradient
  have hf : fderiv ℝ (fun x ↦ φ t₀ x - ((t₀ - t₀) ^ 2 + ‖x - x₀‖ ^ 2)) x₀ =
      fderiv ℝ (φ t₀) x₀ - fderiv ℝ (fun x : E ↦ (t₀ - t₀) ^ 2 + ‖x - x₀‖ ^ 2) x₀ :=
    fderiv_sub hφx hnorm
  simp only [gradient, hf, map_sub, hgrad0, sub_zero]

private lemma contDiff_spaceTimeQuad {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (t₀ : ℝ) (x₀ : E) :
    ContDiff ℝ ⊤ (fun q : ℝ × E ↦ (q.1 - t₀) ^ 2 + ‖q.2 - x₀‖ ^ 2) :=
  ((contDiff_fst.sub contDiff_const).pow 2).add
    ((contDiff_norm_sq ℝ).comp (contDiff_snd.sub contDiff_const))

private lemma contDiffAt_timeRev {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : ℝ) {φ : ℝ → E → ℝ} {t₀ : ℝ} {x₀ : E}
    (hφ : ContDiffAt ℝ 1 (Function.uncurry φ) (T - t₀, x₀)) :
    ContDiffAt ℝ 1 (Function.uncurry (fun s x ↦ φ (T - s) x)) (t₀, x₀) := by
  change ContDiffAt ℝ 1 ((Function.uncurry φ) ∘ (fun q : ℝ × E ↦ (T - q.1, q.2))) (t₀, x₀)
  refine hφ.comp (t₀, x₀) ?_
  exact ((contDiff_const.sub contDiff_fst).prodMk contDiff_snd).contDiffAt.of_le le_top

private lemma deriv_timeRev (T : ℝ) (g : ℝ → ℝ) (s₀ : ℝ)
    (hg : DifferentiableAt ℝ g (T - s₀)) :
    deriv (fun s ↦ g (T - s)) s₀ = -deriv g (T - s₀) := by
  have hline : HasDerivAt (fun s : ℝ ↦ T - s) (-1) s₀ := by
    have h1 := (hasDerivAt_id s₀).const_sub T
    simpa using h1
  exact (hg.hasDerivAt.comp s₀ hline).deriv.trans (by ring)

private lemma tendsto_timeRev_nhdsWithin {E : Type*} [TopologicalSpace E]
    (T : ℝ) (I : Set ℝ) (Ωq : Set E) (t₀ : ℝ) (x₀ : E) :
    Tendsto (fun p : ℝ × E ↦ (T - p.1, p.2))
      (𝓝[((fun s ↦ T - s) ⁻¹' I) ×ˢ Ωq] (t₀, x₀)) (𝓝[I ×ˢ Ωq] (T - t₀, x₀)) := by
  have hcont : Continuous (fun p : ℝ × E ↦ (T - p.1, p.2)) :=
    (continuous_const.sub continuous_fst).prodMk continuous_snd
  refine tendsto_nhdsWithin_iff.mpr ⟨hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds, ?_⟩
  filter_upwards [self_mem_nhdsWithin] with p hp
  exact ⟨hp.1, hp.2⟩

private lemma tendsto_timeRev_nhdsWithin' {E : Type*} [TopologicalSpace E]
    (T : ℝ) (I : Set ℝ) (Ωq : Set E) (t₀ : ℝ) (x₀ : E) :
    Tendsto (fun p : ℝ × E ↦ (T - p.1, p.2))
      (𝓝[I ×ˢ Ωq] (t₀, x₀)) (𝓝[((fun s ↦ T - s) ⁻¹' I) ×ˢ Ωq] (T - t₀, x₀)) := by
  have hcont : Continuous (fun p : ℝ × E ↦ (T - p.1, p.2)) :=
    (continuous_const.sub continuous_fst).prodMk continuous_snd
  refine tendsto_nhdsWithin_iff.mpr ⟨hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds, ?_⟩
  filter_upwards [self_mem_nhdsWithin] with p hp
  exact ⟨by simpa using hp.1, hp.2⟩

end EvoHelpers

section EvolutionaryQVI

variable {E Q : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- `u : ℝ → E → Q → ℝ` is a viscosity **subsolution** of the backward-in-time evolutionary
hybrid HJB–QVI
$\max\bigl(u - \mathcal{N}u,\; -\partial_t u + \lambda u + H(x, q, \nabla_x u)\bigr) = 0$
on `I ×ˢ Ω q`. -/
def IsEvoHybridQVISubsolOn (H : E → Q → E → ℝ) (P : Q → Set Q) (C : E → Q → Q → ℝ)
    (lam : ℝ) (I : Set ℝ) (Ω : Q → Set E) (u : ℝ → E → Q → ℝ) : Prop :=
  ∀ (q : Q) (t₀ : ℝ) (x₀ : E) (φ : ℝ → E → ℝ),
    ContDiffAt ℝ 1 (Function.uncurry φ) (t₀, x₀) →
    TouchesEvoFromAboveOn I (Ω q) (fun t x ↦ u t x q) φ t₀ x₀ →
      (∀ q' ∈ P q, u t₀ x₀ q ≤ u t₀ x₀ q' + C x₀ q q') ∧
        -deriv (fun t ↦ φ t x₀) t₀ + lam * u t₀ x₀ q + H x₀ q (gradient (φ t₀) x₀) ≤ 0

/-- `u : ℝ → E → Q → ℝ` is a viscosity **supersolution** of the backward-in-time evolutionary
hybrid HJB–QVI
$\max\bigl(u - \mathcal{N}u,\; -\partial_t u + \lambda u + H(x, q, \nabla_x u)\bigr) = 0$
on `I ×ˢ Ω q`. -/
def IsEvoHybridQVISupersolOn (H : E → Q → E → ℝ) (P : Q → Set Q) (C : E → Q → Q → ℝ)
    (lam : ℝ) (I : Set ℝ) (Ω : Q → Set E) (u : ℝ → E → Q → ℝ) : Prop :=
  ∀ (q : Q) (t₀ : ℝ) (x₀ : E) (φ : ℝ → E → ℝ),
    ContDiffAt ℝ 1 (Function.uncurry φ) (t₀, x₀) →
    TouchesEvoFromBelowOn I (Ω q) (fun t x ↦ u t x q) φ t₀ x₀ →
      (∃ q' ∈ P q, u t₀ x₀ q' + C x₀ q q' ≤ u t₀ x₀ q) ∨
        0 ≤ -deriv (fun t ↦ φ t x₀) t₀ + lam * u t₀ x₀ q + H x₀ q (gradient (φ t₀) x₀)

/-- `u : ℝ → E → Q → ℝ` is a viscosity **solution** of the backward-in-time evolutionary hybrid
HJB–QVI on `I ×ˢ Ω q`. -/
def IsEvoHybridQVISolOn (H : E → Q → E → ℝ) (P : Q → Set Q) (C : E → Q → Q → ℝ)
    (lam : ℝ) (I : Set ℝ) (Ω : Q → Set E) (u : ℝ → E → Q → ℝ) : Prop :=
  IsEvoHybridQVISubsolOn H P C lam I Ω u ∧ IsEvoHybridQVISupersolOn H P C lam I Ω u

/-- `u : ℝ → E → Q → ℝ` is a viscosity **subsolution** of the forward-in-time evolutionary hybrid
HJB–QVI $\max\bigl(u - \mathcal{N}u,\; \partial_t u + \lambda u + H(x, q, \nabla_x u)\bigr) = 0$
on `I ×ˢ Ω q`. -/
def IsFwdHybridQVISubsolOn (H : E → Q → E → ℝ) (P : Q → Set Q) (C : E → Q → Q → ℝ)
    (lam : ℝ) (I : Set ℝ) (Ω : Q → Set E) (u : ℝ → E → Q → ℝ) : Prop :=
  ∀ (q : Q) (t₀ : ℝ) (x₀ : E) (φ : ℝ → E → ℝ),
    ContDiffAt ℝ 1 (Function.uncurry φ) (t₀, x₀) →
    TouchesEvoFromAboveOn I (Ω q) (fun t x ↦ u t x q) φ t₀ x₀ →
      (∀ q' ∈ P q, u t₀ x₀ q ≤ u t₀ x₀ q' + C x₀ q q') ∧
        deriv (fun t ↦ φ t x₀) t₀ + lam * u t₀ x₀ q + H x₀ q (gradient (φ t₀) x₀) ≤ 0

/-- `u : ℝ → E → Q → ℝ` is a viscosity **supersolution** of the forward-in-time evolutionary
hybrid HJB–QVI
$\max\bigl(u - \mathcal{N}u,\; \partial_t u + \lambda u + H(x, q, \nabla_x u)\bigr) = 0$
on `I ×ˢ Ω q`. -/
def IsFwdHybridQVISupersolOn (H : E → Q → E → ℝ) (P : Q → Set Q) (C : E → Q → Q → ℝ)
    (lam : ℝ) (I : Set ℝ) (Ω : Q → Set E) (u : ℝ → E → Q → ℝ) : Prop :=
  ∀ (q : Q) (t₀ : ℝ) (x₀ : E) (φ : ℝ → E → ℝ),
    ContDiffAt ℝ 1 (Function.uncurry φ) (t₀, x₀) →
    TouchesEvoFromBelowOn I (Ω q) (fun t x ↦ u t x q) φ t₀ x₀ →
      (∃ q' ∈ P q, u t₀ x₀ q' + C x₀ q q' ≤ u t₀ x₀ q) ∨
        0 ≤ deriv (fun t ↦ φ t x₀) t₀ + lam * u t₀ x₀ q + H x₀ q (gradient (φ t₀) x₀)

/-- `u : ℝ → E → Q → ℝ` is a viscosity **solution** of the forward-in-time evolutionary hybrid
HJB–QVI on `I ×ˢ Ω q`. -/
def IsFwdHybridQVISolOn (H : E → Q → E → ℝ) (P : Q → Set Q) (C : E → Q → Q → ℝ)
    (lam : ℝ) (I : Set ℝ) (Ω : Q → Set E) (u : ℝ → E → Q → ℝ) : Prop :=
  IsFwdHybridQVISubsolOn H P C lam I Ω u ∧ IsFwdHybridQVISupersolOn H P C lam I Ω u

/-- Definitional unfolding of `IsEvoHybridQVISubsolOn`. -/
theorem isEvoHybridQVISubsolOn_def (H : E → Q → E → ℝ) (P : Q → Set Q) (C : E → Q → Q → ℝ)
    (lam : ℝ) (I : Set ℝ) (Ω : Q → Set E) (u : ℝ → E → Q → ℝ) :
    IsEvoHybridQVISubsolOn H P C lam I Ω u =
      (∀ (q : Q) (t₀ : ℝ) (x₀ : E) (φ : ℝ → E → ℝ),
        ContDiffAt ℝ 1 (Function.uncurry φ) (t₀, x₀) →
        TouchesEvoFromAboveOn I (Ω q) (fun t x ↦ u t x q) φ t₀ x₀ →
          (∀ q' ∈ P q, u t₀ x₀ q ≤ u t₀ x₀ q' + C x₀ q q') ∧
            -deriv (fun t ↦ φ t x₀) t₀ + lam * u t₀ x₀ q + H x₀ q (gradient (φ t₀) x₀) ≤ 0) := by
  rw [IsEvoHybridQVISubsolOn]

/-- Definitional unfolding of `IsEvoHybridQVISupersolOn`. -/
theorem isEvoHybridQVISupersolOn_def (H : E → Q → E → ℝ) (P : Q → Set Q) (C : E → Q → Q → ℝ)
    (lam : ℝ) (I : Set ℝ) (Ω : Q → Set E) (u : ℝ → E → Q → ℝ) :
    IsEvoHybridQVISupersolOn H P C lam I Ω u =
      (∀ (q : Q) (t₀ : ℝ) (x₀ : E) (φ : ℝ → E → ℝ),
        ContDiffAt ℝ 1 (Function.uncurry φ) (t₀, x₀) →
        TouchesEvoFromBelowOn I (Ω q) (fun t x ↦ u t x q) φ t₀ x₀ →
          (∃ q' ∈ P q, u t₀ x₀ q' + C x₀ q q' ≤ u t₀ x₀ q) ∨
            0 ≤ -deriv (fun t ↦ φ t x₀) t₀ + lam * u t₀ x₀ q +
              H x₀ q (gradient (φ t₀) x₀)) := by
  rw [IsEvoHybridQVISupersolOn]

/-- Definitional unfolding of `IsEvoHybridQVISolOn`. -/
theorem isEvoHybridQVISolOn_def (H : E → Q → E → ℝ) (P : Q → Set Q) (C : E → Q → Q → ℝ)
    (lam : ℝ) (I : Set ℝ) (Ω : Q → Set E) (u : ℝ → E → Q → ℝ) :
    IsEvoHybridQVISolOn H P C lam I Ω u =
      (IsEvoHybridQVISubsolOn H P C lam I Ω u ∧ IsEvoHybridQVISupersolOn H P C lam I Ω u) := by
  rw [IsEvoHybridQVISolOn]

/-- Definitional unfolding of `IsFwdHybridQVISubsolOn`. -/
theorem isFwdHybridQVISubsolOn_def (H : E → Q → E → ℝ) (P : Q → Set Q) (C : E → Q → Q → ℝ)
    (lam : ℝ) (I : Set ℝ) (Ω : Q → Set E) (u : ℝ → E → Q → ℝ) :
    IsFwdHybridQVISubsolOn H P C lam I Ω u =
      (∀ (q : Q) (t₀ : ℝ) (x₀ : E) (φ : ℝ → E → ℝ),
        ContDiffAt ℝ 1 (Function.uncurry φ) (t₀, x₀) →
        TouchesEvoFromAboveOn I (Ω q) (fun t x ↦ u t x q) φ t₀ x₀ →
          (∀ q' ∈ P q, u t₀ x₀ q ≤ u t₀ x₀ q' + C x₀ q q') ∧
            deriv (fun t ↦ φ t x₀) t₀ + lam * u t₀ x₀ q + H x₀ q (gradient (φ t₀) x₀) ≤ 0) := by
  rw [IsFwdHybridQVISubsolOn]

/-- Definitional unfolding of `IsFwdHybridQVISupersolOn`. -/
theorem isFwdHybridQVISupersolOn_def (H : E → Q → E → ℝ) (P : Q → Set Q) (C : E → Q → Q → ℝ)
    (lam : ℝ) (I : Set ℝ) (Ω : Q → Set E) (u : ℝ → E → Q → ℝ) :
    IsFwdHybridQVISupersolOn H P C lam I Ω u =
      (∀ (q : Q) (t₀ : ℝ) (x₀ : E) (φ : ℝ → E → ℝ),
        ContDiffAt ℝ 1 (Function.uncurry φ) (t₀, x₀) →
        TouchesEvoFromBelowOn I (Ω q) (fun t x ↦ u t x q) φ t₀ x₀ →
          (∃ q' ∈ P q, u t₀ x₀ q' + C x₀ q q' ≤ u t₀ x₀ q) ∨
            0 ≤ deriv (fun t ↦ φ t x₀) t₀ + lam * u t₀ x₀ q +
              H x₀ q (gradient (φ t₀) x₀)) := by
  rw [IsFwdHybridQVISupersolOn]

/-- Definitional unfolding of `IsFwdHybridQVISolOn`. -/
theorem isFwdHybridQVISolOn_def (H : E → Q → E → ℝ) (P : Q → Set Q) (C : E → Q → Q → ℝ)
    (lam : ℝ) (I : Set ℝ) (Ω : Q → Set E) (u : ℝ → E → Q → ℝ) :
    IsFwdHybridQVISolOn H P C lam I Ω u =
      (IsFwdHybridQVISubsolOn H P C lam I Ω u ∧ IsFwdHybridQVISupersolOn H P C lam I Ω u) := by
  rw [IsFwdHybridQVISolOn]

@[grind =]
theorem isEvoHybridQVISubsolOn_iff {H : E → Q → E → ℝ} {P : Q → Set Q} {C : E → Q → Q → ℝ}
    {lam : ℝ} {I : Set ℝ} {Ω : Q → Set E} {u : ℝ → E → Q → ℝ} :
    IsEvoHybridQVISubsolOn H P C lam I Ω u ↔
      ∀ (q : Q) (t₀ : ℝ) (x₀ : E) (φ : ℝ → E → ℝ),
        ContDiffAt ℝ 1 (Function.uncurry φ) (t₀, x₀) →
        TouchesEvoFromAboveOn I (Ω q) (fun t x ↦ u t x q) φ t₀ x₀ →
          (∀ q' ∈ P q, u t₀ x₀ q ≤ u t₀ x₀ q' + C x₀ q q') ∧
            -deriv (fun t ↦ φ t x₀) t₀ + lam * u t₀ x₀ q + H x₀ q (gradient (φ t₀) x₀) ≤ 0 := by
  rw [isEvoHybridQVISubsolOn_def]

@[grind =]
theorem isEvoHybridQVISupersolOn_iff {H : E → Q → E → ℝ} {P : Q → Set Q} {C : E → Q → Q → ℝ}
    {lam : ℝ} {I : Set ℝ} {Ω : Q → Set E} {u : ℝ → E → Q → ℝ} :
    IsEvoHybridQVISupersolOn H P C lam I Ω u ↔
      ∀ (q : Q) (t₀ : ℝ) (x₀ : E) (φ : ℝ → E → ℝ),
        ContDiffAt ℝ 1 (Function.uncurry φ) (t₀, x₀) →
        TouchesEvoFromBelowOn I (Ω q) (fun t x ↦ u t x q) φ t₀ x₀ →
          (∃ q' ∈ P q, u t₀ x₀ q' + C x₀ q q' ≤ u t₀ x₀ q) ∨
            0 ≤ -deriv (fun t ↦ φ t x₀) t₀ + lam * u t₀ x₀ q + H x₀ q (gradient (φ t₀) x₀) := by
  rw [isEvoHybridQVISupersolOn_def]

@[simp, grind =]
theorem isEvoHybridQVISolOn_iff {H : E → Q → E → ℝ} {P : Q → Set Q} {C : E → Q → Q → ℝ}
    {lam : ℝ} {I : Set ℝ} {Ω : Q → Set E} {u : ℝ → E → Q → ℝ} :
    IsEvoHybridQVISolOn H P C lam I Ω u ↔
      IsEvoHybridQVISubsolOn H P C lam I Ω u ∧ IsEvoHybridQVISupersolOn H P C lam I Ω u := by
  rw [isEvoHybridQVISolOn_def]

@[grind =]
theorem isFwdHybridQVISubsolOn_iff {H : E → Q → E → ℝ} {P : Q → Set Q} {C : E → Q → Q → ℝ}
    {lam : ℝ} {I : Set ℝ} {Ω : Q → Set E} {u : ℝ → E → Q → ℝ} :
    IsFwdHybridQVISubsolOn H P C lam I Ω u ↔
      ∀ (q : Q) (t₀ : ℝ) (x₀ : E) (φ : ℝ → E → ℝ),
        ContDiffAt ℝ 1 (Function.uncurry φ) (t₀, x₀) →
        TouchesEvoFromAboveOn I (Ω q) (fun t x ↦ u t x q) φ t₀ x₀ →
          (∀ q' ∈ P q, u t₀ x₀ q ≤ u t₀ x₀ q' + C x₀ q q') ∧
            deriv (fun t ↦ φ t x₀) t₀ + lam * u t₀ x₀ q + H x₀ q (gradient (φ t₀) x₀) ≤ 0 := by
  rw [isFwdHybridQVISubsolOn_def]

@[grind =]
theorem isFwdHybridQVISupersolOn_iff {H : E → Q → E → ℝ} {P : Q → Set Q} {C : E → Q → Q → ℝ}
    {lam : ℝ} {I : Set ℝ} {Ω : Q → Set E} {u : ℝ → E → Q → ℝ} :
    IsFwdHybridQVISupersolOn H P C lam I Ω u ↔
      ∀ (q : Q) (t₀ : ℝ) (x₀ : E) (φ : ℝ → E → ℝ),
        ContDiffAt ℝ 1 (Function.uncurry φ) (t₀, x₀) →
        TouchesEvoFromBelowOn I (Ω q) (fun t x ↦ u t x q) φ t₀ x₀ →
          (∃ q' ∈ P q, u t₀ x₀ q' + C x₀ q q' ≤ u t₀ x₀ q) ∨
            0 ≤ deriv (fun t ↦ φ t x₀) t₀ + lam * u t₀ x₀ q + H x₀ q (gradient (φ t₀) x₀) := by
  rw [isFwdHybridQVISupersolOn_def]

@[simp, grind =]
theorem isFwdHybridQVISolOn_iff {H : E → Q → E → ℝ} {P : Q → Set Q} {C : E → Q → Q → ℝ}
    {lam : ℝ} {I : Set ℝ} {Ω : Q → Set E} {u : ℝ → E → Q → ℝ} :
    IsFwdHybridQVISolOn H P C lam I Ω u ↔
      IsFwdHybridQVISubsolOn H P C lam I Ω u ∧ IsFwdHybridQVISupersolOn H P C lam I Ω u := by
  rw [isFwdHybridQVISolOn_def]

/-- Characterization of `IsEvoHybridQVISubsolOn` using `switchingBellmanOp`. -/
theorem isEvoHybridQVISubsolOn_iff_switchingBellmanOp [Fintype Q] {H : E → Q → E → ℝ}
    {P : Q → Set Q} {C : E → Q → Q → ℝ} {lam : ℝ} {I : Set ℝ} {Ω : Q → Set E}
    {u : ℝ → E → Q → ℝ} :
    IsEvoHybridQVISubsolOn H P C lam I Ω u ↔
      ∀ (q : Q) (t₀ : ℝ) (x₀ : E) (φ : ℝ → E → ℝ),
        ContDiffAt ℝ 1 (Function.uncurry φ) (t₀, x₀) →
        TouchesEvoFromAboveOn I (Ω q) (fun t x ↦ u t x q) φ t₀ x₀ →
          ((u t₀ x₀ q : ℝ) : WithTop ℝ) ≤ switchingBellmanOp P C (u t₀) x₀ q ∧
            -deriv (fun t ↦ φ t x₀) t₀ + lam * u t₀ x₀ q + H x₀ q (gradient (φ t₀) x₀) ≤ 0 := by
  simp only [isEvoHybridQVISubsolOn_iff, le_switchingBellmanOp_iff]

/-- Characterization of `IsEvoHybridQVISupersolOn` using `switchingBellmanOp`. -/
theorem isEvoHybridQVISupersolOn_iff_switchingBellmanOp [Fintype Q] {H : E → Q → E → ℝ}
    {P : Q → Set Q} {C : E → Q → Q → ℝ} {lam : ℝ} {I : Set ℝ} {Ω : Q → Set E}
    {u : ℝ → E → Q → ℝ} :
    IsEvoHybridQVISupersolOn H P C lam I Ω u ↔
      ∀ (q : Q) (t₀ : ℝ) (x₀ : E) (φ : ℝ → E → ℝ),
        ContDiffAt ℝ 1 (Function.uncurry φ) (t₀, x₀) →
        TouchesEvoFromBelowOn I (Ω q) (fun t x ↦ u t x q) φ t₀ x₀ →
          switchingBellmanOp P C (u t₀) x₀ q ≤ (u t₀ x₀ q : WithTop ℝ) ∨
            0 ≤ -deriv (fun t ↦ φ t x₀) t₀ + lam * u t₀ x₀ q + H x₀ q (gradient (φ t₀) x₀) := by
  simp only [isEvoHybridQVISupersolOn_iff, switchingBellmanOp_le_iff]

/-- **Strict-touching equivalence for evolutionary hybrid QVI subsolutions**. -/
theorem isEvoHybridQVISubsolOn_iff_strict {H : E → Q → E → ℝ} {P : Q → Set Q}
    {C : E → Q → Q → ℝ} {lam : ℝ} {I : Set ℝ} {Ω : Q → Set E} {u : ℝ → E → Q → ℝ} :
    IsEvoHybridQVISubsolOn H P C lam I Ω u ↔
      ∀ (q : Q) (t₀ : ℝ) (x₀ : E) (φ : ℝ → E → ℝ),
        ContDiffAt ℝ 1 (Function.uncurry φ) (t₀, x₀) →
        StrictTouchesEvoFromAboveOn I (Ω q) (fun t x ↦ u t x q) φ t₀ x₀ →
          (∀ q' ∈ P q, u t₀ x₀ q ≤ u t₀ x₀ q' + C x₀ q q') ∧
            -deriv (fun t ↦ φ t x₀) t₀ + lam * u t₀ x₀ q + H x₀ q (gradient (φ t₀) x₀) ≤ 0 := by
  rw [isEvoHybridQVISubsolOn_iff]
  refine ⟨fun h q t₀ x₀ φ hφ ht ↦ h q t₀ x₀ φ hφ ht.touchesEvoFromAboveOn,
    fun h q t₀ x₀ φ hφ ht ↦ ?_⟩
  let ψ : ℝ → E → ℝ := fun t x ↦ φ t x + ((t - t₀) ^ 2 + ‖x - x₀‖ ^ 2)
  have hψ_cd : ContDiffAt ℝ 1 (Function.uncurry ψ) (t₀, x₀) := by
    change ContDiffAt ℝ 1
      (fun p : ℝ × E ↦ Function.uncurry φ p + ((p.1 - t₀) ^ 2 + ‖p.2 - x₀‖ ^ 2)) (t₀, x₀)
    exact hφ.add ((contDiff_spaceTimeQuad t₀ x₀).contDiffAt.of_le le_top)
  have hψ_st : StrictTouchesEvoFromAboveOn I (Ω q) (fun t x ↦ u t x q) ψ t₀ x₀ := by
    rw [touchesEvoFromAboveOn_iff] at ht
    rw [strictTouchesEvoFromAboveOn_iff]
    refine ⟨ht.1, ht.2.1, by simp [ψ, ht.2.2.1], ht.2.2.2.mono fun p hp hne ↦ ?_⟩
    have hne' : p.1 ≠ t₀ ∨ p.2 ≠ x₀ := by
      by_contra hnot; push Not at hnot; exact hne (Prod.ext hnot.1 hnot.2)
    have hpos : 0 < (p.1 - t₀) ^ 2 + ‖p.2 - x₀‖ ^ 2 := by
      rcases hne' with htne | hxne
      · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (sub_ne_zero.mpr htne)) (sq_nonneg _)
      · exact add_pos_of_nonneg_of_pos (sq_nonneg _)
          (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hxne)))
    dsimp only [ψ]; linarith
  have hφ_diff : DifferentiableAt ℝ (Function.uncurry φ) (t₀, x₀) :=
    hφ.differentiableAt one_ne_zero
  have hφt : DifferentiableAt ℝ (fun t ↦ φ t x₀) t₀ := by
    have h1 : DifferentiableAt ℝ (fun t : ℝ ↦ (t, x₀)) t₀ := by fun_prop
    exact hφ_diff.comp t₀ h1
  have hφx : DifferentiableAt ℝ (fun x ↦ φ t₀ x) x₀ := by
    have h1 : DifferentiableAt ℝ (fun x : E ↦ (t₀, x)) x₀ := by fun_prop
    exact hφ_diff.comp x₀ h1
  have hres := h q t₀ x₀ ψ hψ_cd hψ_st
  rwa [deriv_add_spaceTimeQuad φ t₀ x₀ hφt, gradient_add_spaceTimeQuad φ t₀ x₀ hφx] at hres

/-- **Strict-touching equivalence for evolutionary hybrid QVI supersolutions**. -/
theorem isEvoHybridQVISupersolOn_iff_strict {H : E → Q → E → ℝ} {P : Q → Set Q}
    {C : E → Q → Q → ℝ} {lam : ℝ} {I : Set ℝ} {Ω : Q → Set E} {u : ℝ → E → Q → ℝ} :
    IsEvoHybridQVISupersolOn H P C lam I Ω u ↔
      ∀ (q : Q) (t₀ : ℝ) (x₀ : E) (φ : ℝ → E → ℝ),
        ContDiffAt ℝ 1 (Function.uncurry φ) (t₀, x₀) →
        StrictTouchesEvoFromBelowOn I (Ω q) (fun t x ↦ u t x q) φ t₀ x₀ →
          (∃ q' ∈ P q, u t₀ x₀ q' + C x₀ q q' ≤ u t₀ x₀ q) ∨
            0 ≤ -deriv (fun t ↦ φ t x₀) t₀ + lam * u t₀ x₀ q + H x₀ q (gradient (φ t₀) x₀) := by
  rw [isEvoHybridQVISupersolOn_iff]
  refine ⟨fun h q t₀ x₀ φ hφ ht ↦ h q t₀ x₀ φ hφ ht.touchesEvoFromBelowOn,
    fun h q t₀ x₀ φ hφ ht ↦ ?_⟩
  let ψ : ℝ → E → ℝ := fun t x ↦ φ t x - ((t - t₀) ^ 2 + ‖x - x₀‖ ^ 2)
  have hψ_cd : ContDiffAt ℝ 1 (Function.uncurry ψ) (t₀, x₀) := by
    change ContDiffAt ℝ 1
      (fun p : ℝ × E ↦ Function.uncurry φ p - ((p.1 - t₀) ^ 2 + ‖p.2 - x₀‖ ^ 2)) (t₀, x₀)
    exact hφ.sub ((contDiff_spaceTimeQuad t₀ x₀).contDiffAt.of_le le_top)
  have hψ_st : StrictTouchesEvoFromBelowOn I (Ω q) (fun t x ↦ u t x q) ψ t₀ x₀ := by
    rw [touchesEvoFromBelowOn_iff] at ht
    rw [strictTouchesEvoFromBelowOn_iff]
    refine ⟨ht.1, ht.2.1, by simp [ψ, ht.2.2.1], ht.2.2.2.mono fun p hp hne ↦ ?_⟩
    have hne' : p.1 ≠ t₀ ∨ p.2 ≠ x₀ := by
      by_contra hnot; push Not at hnot; exact hne (Prod.ext hnot.1 hnot.2)
    have hpos : 0 < (p.1 - t₀) ^ 2 + ‖p.2 - x₀‖ ^ 2 := by
      rcases hne' with htne | hxne
      · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (sub_ne_zero.mpr htne)) (sq_nonneg _)
      · exact add_pos_of_nonneg_of_pos (sq_nonneg _)
          (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hxne)))
    dsimp only [ψ]; linarith
  have hφ_diff : DifferentiableAt ℝ (Function.uncurry φ) (t₀, x₀) :=
    hφ.differentiableAt one_ne_zero
  have hφt : DifferentiableAt ℝ (fun t ↦ φ t x₀) t₀ := by
    have h1 : DifferentiableAt ℝ (fun t : ℝ ↦ (t, x₀)) t₀ := by fun_prop
    exact hφ_diff.comp t₀ h1
  have hφx : DifferentiableAt ℝ (fun x ↦ φ t₀ x) x₀ := by
    have h1 : DifferentiableAt ℝ (fun x : E ↦ (t₀, x)) x₀ := by fun_prop
    exact hφ_diff.comp x₀ h1
  have hres := h q t₀ x₀ ψ hψ_cd hψ_st
  rwa [deriv_sub_spaceTimeQuad φ t₀ x₀ hφt, gradient_sub_spaceTimeQuad φ t₀ x₀ hφx] at hres

/-- Time-reversal equivalence for subsolutions: `u` is a backward-in-time subsolution on `I ×ˢ Ω q`
if and only if `(s, x, q) ↦ u (T - s) x q` is a forward-in-time subsolution on
`((fun s ↦ T - s) ⁻¹' I) ×ˢ Ω q`. -/
theorem isEvoHybridQVISubsolOn_iff_isFwdHybridQVISubsolOn_timeRev (T : ℝ)
    {H : E → Q → E → ℝ} {P : Q → Set Q} {C : E → Q → Q → ℝ} {lam : ℝ}
    {I : Set ℝ} {Ω : Q → Set E} {u : ℝ → E → Q → ℝ} :
    IsEvoHybridQVISubsolOn H P C lam I Ω u ↔
      IsFwdHybridQVISubsolOn H P C lam ((fun s ↦ T - s) ⁻¹' I) Ω (fun s x q ↦ u (T - s) x q) := by
  rw [isEvoHybridQVISubsolOn_iff, isFwdHybridQVISubsolOn_iff]
  constructor
  · intro h q s₀ x₀ ψ hψ ht
    rw [touchesEvoFromAboveOn_iff] at ht
    let φ : ℝ → E → ℝ := fun t x ↦ ψ (T - t) x
    have hψ' : ContDiffAt ℝ 1 (Function.uncurry ψ) (T - (T - s₀), x₀) := by
      simpa [sub_sub_cancel] using hψ
    have hφ_cd : ContDiffAt ℝ 1 (Function.uncurry φ) (T - s₀, x₀) :=
      contDiffAt_timeRev T hψ'
    have hφ_t : TouchesEvoFromAboveOn I (Ω q) (fun t x ↦ u t x q) φ (T - s₀) x₀ := by
      rw [touchesEvoFromAboveOn_iff]
      refine ⟨ht.1, ht.2.1, ?_, ?_⟩
      · simpa [φ, sub_sub_cancel] using ht.2.2.1
      · have hev0 : ∀ᶠ p : ℝ × E in 𝓝[((fun s ↦ T - s) ⁻¹' I) ×ˢ Ω q] (T - (T - s₀), x₀),
            u (T - p.1) p.2 q ≤ ψ p.1 p.2 := by
          simpa [sub_sub_cancel] using ht.2.2.2
        have hev := (tendsto_timeRev_nhdsWithin' T I (Ω q) (T - s₀) x₀).eventually hev0
        filter_upwards [hev] with p hp
        simpa [φ, sub_sub_cancel] using hp
    have hres := h q (T - s₀) x₀ φ hφ_cd hφ_t
    have hψ_diff : DifferentiableAt ℝ (Function.uncurry ψ) (s₀, x₀) :=
      hψ.differentiableAt one_ne_zero
    have hψt : DifferentiableAt ℝ (fun s ↦ ψ s x₀) s₀ := by
      have h1 : DifferentiableAt ℝ (fun s : ℝ ↦ (s, x₀)) s₀ := by fun_prop
      simpa [Function.comp_def] using hψ_diff.comp s₀ h1
    have hψt' : DifferentiableAt ℝ (fun s ↦ ψ s x₀) (T - (T - s₀)) := by
      simpa [sub_sub_cancel] using hψt
    have hd : deriv (fun t ↦ φ t x₀) (T - s₀) = -deriv (fun s ↦ ψ s x₀) s₀ := by
      simpa [φ, sub_sub_cancel] using deriv_timeRev T (fun s ↦ ψ s x₀) (T - s₀) hψt'
    have hg : gradient (φ (T - s₀)) x₀ = gradient (ψ s₀) x₀ := by
      simp [φ, sub_sub_cancel]
    rw [hd, neg_neg, hg] at hres
    simpa [sub_sub_cancel] using hres
  · intro h q t₀ x₀ φ hφ ht
    rw [touchesEvoFromAboveOn_iff] at ht
    let ψ : ℝ → E → ℝ := fun s x ↦ φ (T - s) x
    have hφ' : ContDiffAt ℝ 1 (Function.uncurry φ) (T - (T - t₀), x₀) := by
      simpa [sub_sub_cancel] using hφ
    have hψ_cd : ContDiffAt ℝ 1 (Function.uncurry ψ) (T - t₀, x₀) :=
      contDiffAt_timeRev T hφ'
    have hψ_t : TouchesEvoFromAboveOn ((fun s ↦ T - s) ⁻¹' I) (Ω q)
        (fun s x ↦ u (T - s) x q) ψ (T - t₀) x₀ := by
      rw [touchesEvoFromAboveOn_iff]
      refine ⟨by simpa using ht.1, ht.2.1, by simpa [ψ] using ht.2.2.1, ?_⟩
      have hev0 : ∀ᶠ p : ℝ × E in 𝓝[I ×ˢ Ω q] (T - (T - t₀), x₀),
          u p.1 p.2 q ≤ φ p.1 p.2 := by
        simpa [sub_sub_cancel] using ht.2.2.2
      have hev := (tendsto_timeRev_nhdsWithin T I (Ω q) (T - t₀) x₀).eventually hev0
      filter_upwards [hev] with p hp
      simpa [ψ] using hp
    have hres := h q (T - t₀) x₀ ψ hψ_cd hψ_t
    have hφ_diff : DifferentiableAt ℝ (Function.uncurry φ) (t₀, x₀) :=
      hφ.differentiableAt one_ne_zero
    have hφt : DifferentiableAt ℝ (fun t ↦ φ t x₀) t₀ := by
      have h1 : DifferentiableAt ℝ (fun t : ℝ ↦ (t, x₀)) t₀ := by fun_prop
      simpa [Function.comp_def] using hφ_diff.comp t₀ h1
    have hφt' : DifferentiableAt ℝ (fun t ↦ φ t x₀) (T - (T - t₀)) := by
      simpa [sub_sub_cancel] using hφt
    have hd : deriv (fun s ↦ ψ s x₀) (T - t₀) = -deriv (fun t ↦ φ t x₀) t₀ := by
      simpa [sub_sub_cancel] using deriv_timeRev T (fun t ↦ φ t x₀) (T - t₀) hφt'
    have hg : gradient (ψ (T - t₀)) x₀ = gradient (φ t₀) x₀ := by
      simp [ψ, sub_sub_cancel]
    simpa [sub_sub_cancel, hd, hg] using hres

/-- Time-reversal equivalence for supersolutions. -/
theorem isEvoHybridQVISupersolOn_iff_isFwdHybridQVISupersolOn_timeRev (T : ℝ)
    {H : E → Q → E → ℝ} {P : Q → Set Q} {C : E → Q → Q → ℝ} {lam : ℝ}
    {I : Set ℝ} {Ω : Q → Set E} {u : ℝ → E → Q → ℝ} :
    IsEvoHybridQVISupersolOn H P C lam I Ω u ↔
      IsFwdHybridQVISupersolOn H P C lam ((fun s ↦ T - s) ⁻¹' I) Ω (fun s x q ↦ u (T - s) x q) := by
  rw [isEvoHybridQVISupersolOn_iff, isFwdHybridQVISupersolOn_iff]
  constructor
  · intro h q s₀ x₀ ψ hψ ht
    rw [touchesEvoFromBelowOn_iff] at ht
    let φ : ℝ → E → ℝ := fun t x ↦ ψ (T - t) x
    have hψ' : ContDiffAt ℝ 1 (Function.uncurry ψ) (T - (T - s₀), x₀) := by
      simpa [sub_sub_cancel] using hψ
    have hφ_cd : ContDiffAt ℝ 1 (Function.uncurry φ) (T - s₀, x₀) :=
      contDiffAt_timeRev T hψ'
    have hφ_t : TouchesEvoFromBelowOn I (Ω q) (fun t x ↦ u t x q) φ (T - s₀) x₀ := by
      rw [touchesEvoFromBelowOn_iff]
      refine ⟨ht.1, ht.2.1, ?_, ?_⟩
      · simpa [φ, sub_sub_cancel] using ht.2.2.1
      · have hev0 : ∀ᶠ p : ℝ × E in 𝓝[((fun s ↦ T - s) ⁻¹' I) ×ˢ Ω q] (T - (T - s₀), x₀),
            ψ p.1 p.2 ≤ u (T - p.1) p.2 q := by
          simpa [sub_sub_cancel] using ht.2.2.2
        have hev := (tendsto_timeRev_nhdsWithin' T I (Ω q) (T - s₀) x₀).eventually hev0
        filter_upwards [hev] with p hp
        simpa [φ, sub_sub_cancel] using hp
    have hres := h q (T - s₀) x₀ φ hφ_cd hφ_t
    have hψ_diff : DifferentiableAt ℝ (Function.uncurry ψ) (s₀, x₀) :=
      hψ.differentiableAt one_ne_zero
    have hψt : DifferentiableAt ℝ (fun s ↦ ψ s x₀) s₀ := by
      have h1 : DifferentiableAt ℝ (fun s : ℝ ↦ (s, x₀)) s₀ := by fun_prop
      simpa [Function.comp_def] using hψ_diff.comp s₀ h1
    have hψt' : DifferentiableAt ℝ (fun s ↦ ψ s x₀) (T - (T - s₀)) := by
      simpa [sub_sub_cancel] using hψt
    have hd : deriv (fun t ↦ φ t x₀) (T - s₀) = -deriv (fun s ↦ ψ s x₀) s₀ := by
      simpa [φ, sub_sub_cancel] using deriv_timeRev T (fun s ↦ ψ s x₀) (T - s₀) hψt'
    have hg : gradient (φ (T - s₀)) x₀ = gradient (ψ s₀) x₀ := by
      simp [φ, sub_sub_cancel]
    rw [hd, neg_neg, hg] at hres
    simpa [sub_sub_cancel] using hres
  · intro h q t₀ x₀ φ hφ ht
    rw [touchesEvoFromBelowOn_iff] at ht
    let ψ : ℝ → E → ℝ := fun s x ↦ φ (T - s) x
    have hφ' : ContDiffAt ℝ 1 (Function.uncurry φ) (T - (T - t₀), x₀) := by
      simpa [sub_sub_cancel] using hφ
    have hψ_cd : ContDiffAt ℝ 1 (Function.uncurry ψ) (T - t₀, x₀) :=
      contDiffAt_timeRev T hφ'
    have hψ_t : TouchesEvoFromBelowOn ((fun s ↦ T - s) ⁻¹' I) (Ω q)
        (fun s x ↦ u (T - s) x q) ψ (T - t₀) x₀ := by
      rw [touchesEvoFromBelowOn_iff]
      refine ⟨by simpa using ht.1, ht.2.1, by simpa [ψ] using ht.2.2.1, ?_⟩
      have hev0 : ∀ᶠ p : ℝ × E in 𝓝[I ×ˢ Ω q] (T - (T - t₀), x₀),
          φ p.1 p.2 ≤ u p.1 p.2 q := by
        simpa [sub_sub_cancel] using ht.2.2.2
      have hev := (tendsto_timeRev_nhdsWithin T I (Ω q) (T - t₀) x₀).eventually hev0
      filter_upwards [hev] with p hp
      simpa [ψ] using hp
    have hres := h q (T - t₀) x₀ ψ hψ_cd hψ_t
    have hφ_diff : DifferentiableAt ℝ (Function.uncurry φ) (t₀, x₀) :=
      hφ.differentiableAt one_ne_zero
    have hφt : DifferentiableAt ℝ (fun t ↦ φ t x₀) t₀ := by
      have h1 : DifferentiableAt ℝ (fun t : ℝ ↦ (t, x₀)) t₀ := by fun_prop
      simpa [Function.comp_def] using hφ_diff.comp t₀ h1
    have hφt' : DifferentiableAt ℝ (fun t ↦ φ t x₀) (T - (T - t₀)) := by
      simpa [sub_sub_cancel] using hφt
    have hd : deriv (fun s ↦ ψ s x₀) (T - t₀) = -deriv (fun t ↦ φ t x₀) t₀ := by
      simpa [sub_sub_cancel] using deriv_timeRev T (fun t ↦ φ t x₀) (T - t₀) hφt'
    have hg : gradient (ψ (T - t₀)) x₀ = gradient (φ t₀) x₀ := by
      simp [ψ, sub_sub_cancel]
    simpa [sub_sub_cancel, hd, hg] using hres

/-- Time-reversal equivalence for evolutionary hybrid QVI solutions. -/
theorem isEvoHybridQVISolOn_iff_isFwdHybridQVISolOn_timeRev (T : ℝ)
    {H : E → Q → E → ℝ} {P : Q → Set Q} {C : E → Q → Q → ℝ} {lam : ℝ}
    {I : Set ℝ} {Ω : Q → Set E} {u : ℝ → E → Q → ℝ} :
    IsEvoHybridQVISolOn H P C lam I Ω u ↔
      IsFwdHybridQVISolOn H P C lam ((fun s ↦ T - s) ⁻¹' I) Ω (fun s x q ↦ u (T - s) x q) := by
  rw [isEvoHybridQVISolOn_iff, isFwdHybridQVISolOn_iff,
    isEvoHybridQVISubsolOn_iff_isFwdHybridQVISubsolOn_timeRev T,
    isEvoHybridQVISupersolOn_iff_isFwdHybridQVISupersolOn_timeRev T]

private lemma deriv_eq_and_gradient_eq_of_touchesEvoFromAboveOn {I : Set ℝ} {Ω : Set E}
    {u φ : ℝ → E → ℝ} {t₀ : ℝ} {x₀ : E} (hIΩ : IsOpen (I ×ˢ Ω))
    (hu : ContDiffAt ℝ 1 (Function.uncurry u) (t₀, x₀))
    (hφ : ContDiffAt ℝ 1 (Function.uncurry φ) (t₀, x₀))
    (ht : TouchesEvoFromAboveOn I Ω u φ t₀ x₀) :
    deriv (fun t ↦ φ t x₀) t₀ = deriv (fun t ↦ u t x₀) t₀ ∧
      gradient (φ t₀) x₀ = gradient (u t₀) x₀ := by
  rw [touchesEvoFromAboveOn_iff] at ht
  rcases ht with ⟨ht₀, hx₀, _, hle⟩
  rw [nhdsWithin_eq_nhds.mpr (hIΩ.mem_nhds ⟨ht₀, hx₀⟩)] at hle
  have hu_diff := hu.differentiableAt one_ne_zero
  have hφ_diff := hφ.differentiableAt one_ne_zero
  have hline_t : DifferentiableAt ℝ (fun t : ℝ ↦ (t, x₀)) t₀ := by fun_prop
  have hline_x : DifferentiableAt ℝ (fun x : E ↦ (t₀, x)) x₀ := by fun_prop
  have hut : DifferentiableAt ℝ (fun t ↦ u t x₀) t₀ := by
    simpa [Function.comp_def] using hu_diff.comp t₀ hline_t
  have hφt : DifferentiableAt ℝ (fun t ↦ φ t x₀) t₀ := by
    simpa [Function.comp_def] using hφ_diff.comp t₀ hline_t
  have hux : DifferentiableAt ℝ (fun x ↦ u t₀ x) x₀ := by
    simpa [Function.comp_def] using hu_diff.comp x₀ hline_x
  have hφx : DifferentiableAt ℝ (fun x ↦ φ t₀ x) x₀ := by
    simpa [Function.comp_def] using hφ_diff.comp x₀ hline_x
  have hmax_t : IsLocalMax (fun t ↦ u t x₀ - φ t x₀) t₀ := by
    have ht_ev : ∀ᶠ t in 𝓝 t₀, u t x₀ ≤ φ t x₀ :=
      ((continuous_id.prodMk continuous_const).continuousAt.tendsto).eventually hle
    exact ht_ev.mono fun t ht_le ↦ by dsimp; linarith
  have hd_eq : deriv (fun t ↦ φ t x₀) t₀ = deriv (fun t ↦ u t x₀) t₀ := by
    have h0 := hmax_t.deriv_eq_zero
    have hsub : deriv (fun t ↦ u t x₀ - φ t x₀) t₀ =
        deriv (fun t ↦ u t x₀) t₀ - deriv (fun t ↦ φ t x₀) t₀ :=
      (hut.hasDerivAt.sub hφt.hasDerivAt).deriv
    linarith
  have hmax_x : IsLocalMax (fun x ↦ u t₀ x - φ t₀ x) x₀ := by
    have hx_ev : ∀ᶠ x in 𝓝 x₀, u t₀ x ≤ φ t₀ x :=
      ((continuous_const.prodMk continuous_id).continuousAt.tendsto).eventually hle
    exact hx_ev.mono fun x hx_le ↦ by dsimp; linarith
  have hf_eq : fderiv ℝ (fun x ↦ φ t₀ x) x₀ = fderiv ℝ (fun x ↦ u t₀ x) x₀ := by
    have h0 := hmax_x.fderiv_eq_zero
    have hsub := fderiv_sub hux hφx
    exact (sub_eq_zero.mp (hsub.symm.trans h0)).symm
  exact ⟨hd_eq, by simp only [gradient, hf_eq]⟩

/-- **Classical $C^1$ bridge for backward evolutionary hybrid QVI solutions** on open space-time
domains `I ×ˢ Ω q`. -/
theorem isEvoHybridQVISolOn_iff_classical {H : E → Q → E → ℝ} {P : Q → Set Q}
    {C : E → Q → Q → ℝ} {lam : ℝ} {I : Set ℝ} {Ω : Q → Set E}
    (hIΩ : ∀ q, IsOpen (I ×ˢ Ω q)) {u : ℝ → E → Q → ℝ}
    (hu : ∀ q, ContDiffOn ℝ 1 (Function.uncurry (fun t x ↦ u t x q)) (I ×ˢ Ω q)) :
    IsEvoHybridQVISolOn H P C lam I Ω u ↔
      ∀ q, ∀ t₀ ∈ I, ∀ x₀ ∈ Ω q,
        ((∀ q' ∈ P q, u t₀ x₀ q ≤ u t₀ x₀ q' + C x₀ q q') ∧
          -deriv (fun t ↦ u t x₀ q) t₀ + lam * u t₀ x₀ q +
            H x₀ q (gradient (fun x ↦ u t₀ x q) x₀) ≤ 0) ∧
        ((∃ q' ∈ P q, u t₀ x₀ q' + C x₀ q q' ≤ u t₀ x₀ q) ∨
          0 ≤ -deriv (fun t ↦ u t x₀ q) t₀ + lam * u t₀ x₀ q +
            H x₀ q (gradient (fun x ↦ u t₀ x q) x₀)) := by
  rw [isEvoHybridQVISolOn_iff, isEvoHybridQVISubsolOn_iff, isEvoHybridQVISupersolOn_iff]
  constructor
  · rintro ⟨hsub, hsup⟩ q t₀ ht₀ x₀ hx₀
    have hu_at := (hu q).contDiffAt ((hIΩ q).mem_nhds (Set.mk_mem_prod ht₀ hx₀))
    exact ⟨hsub q t₀ x₀ (fun t x ↦ u t x q) hu_at
        (touchesEvoFromAboveOn_iff.mpr ⟨ht₀, hx₀, rfl, .of_forall fun _ ↦ le_rfl⟩),
      hsup q t₀ x₀ (fun t x ↦ u t x q) hu_at
        (touchesEvoFromBelowOn_iff.mpr ⟨ht₀, hx₀, rfl, .of_forall fun _ ↦ le_rfl⟩)⟩
  · intro h
    refine ⟨fun q t₀ x₀ φ hφ ht ↦ ?_, fun q t₀ x₀ φ hφ ht ↦ ?_⟩
    · have ht_mem := touchesEvoFromAboveOn_iff.mp ht
      have hu_at := (hu q).contDiffAt ((hIΩ q).mem_nhds (Set.mk_mem_prod ht_mem.1 ht_mem.2.1))
      obtain ⟨hd, hg⟩ := deriv_eq_and_gradient_eq_of_touchesEvoFromAboveOn (hIΩ q) hu_at hφ ht
      rw [hd, hg]
      exact (h q t₀ ht_mem.1 x₀ ht_mem.2.1).1
    · have ht_mem := touchesEvoFromBelowOn_iff.mp ht
      have hu_neg : ContDiffOn ℝ 1 (Function.uncurry (fun t x ↦ -u t x q)) (I ×ˢ Ω q) := by
        change ContDiffOn ℝ 1 (fun p ↦ -Function.uncurry (fun t x ↦ u t x q) p) (I ×ˢ Ω q)
        exact (hu q).neg
      have hu_at := hu_neg.contDiffAt
        ((hIΩ q).mem_nhds (Set.mk_mem_prod ht_mem.1 ht_mem.2.1))
      have hφ_neg : ContDiffAt ℝ 1 (Function.uncurry (fun t x ↦ -φ t x)) (t₀, x₀) := by
        change ContDiffAt ℝ 1 (fun p ↦ -Function.uncurry φ p) (t₀, x₀)
        exact hφ.neg
      have ht_neg := touchesEvoFromBelowOn_iff_neg.mp ht
      obtain ⟨hd, hg⟩ := deriv_eq_and_gradient_eq_of_touchesEvoFromAboveOn (hIΩ q) hu_at
        hφ_neg ht_neg
      have hd' : deriv (fun t ↦ φ t x₀) t₀ = deriv (fun t ↦ u t x₀ q) t₀ := by
        simpa [deriv.neg] using hd
      have hg' : gradient (φ t₀) x₀ = gradient (fun x ↦ u t₀ x q) x₀ := by
        change gradient (-φ t₀) x₀ = gradient (-(fun x ↦ u t₀ x q)) x₀ at hg
        simpa only [TauCeti.gradient_neg, neg_inj] using hg
      rw [hd', hg']
      exact (h q t₀ ht_mem.1 x₀ ht_mem.2.1).2

end EvolutionaryQVI

/-! ### Section 4: Non-Vacuity and Non-Tautology Witnesses -/

section Witnesses

/-- Positive non-vacuity witness on `EuclideanSpace ℝ (Fin 1)` with two modes (`Fin 2`):
`u(x, 0) = 1`, `u(x, 1) = 0`, `P 0 = {1}`, `P 1 = ∅`, `C = 1`, `lam = 1`,
`H(x, 0, p) = ‖p‖^2 - 2`, `H(x, 1, p) = ‖p‖^2` is a stationary hybrid QVI viscosity solution on
`Set.univ`, where mode `0` realizes active switching (`1 = 0 + 1`). -/
private theorem witness_hybridQVISolOn_fin1 :
    IsHybridQVISolOn
      (fun (_ : EuclideanSpace ℝ (Fin 1)) (q : Fin 2) p ↦ if q = 0 then ‖p‖ ^ 2 - 2 else ‖p‖ ^ 2)
      (fun q : Fin 2 ↦ if q = 0 then {1} else ∅)
      (fun _ _ _ ↦ (1 : ℝ)) 1 (fun _ ↦ Set.univ)
      (fun _ (q : Fin 2) ↦ if q = 0 then (1 : ℝ) else 0) := by
  have hcont : ∀ q : Fin 2,
      ContDiffOn ℝ 1 (fun _ : EuclideanSpace ℝ (Fin 1) ↦ if q = 0 then (1 : ℝ) else 0) Set.univ :=
    fun _ ↦ contDiff_const.contDiffOn
  rw [isHybridQVISolOn_iff_classical (fun _ ↦ isOpen_univ) hcont]
  intro q x₀ _
  fin_cases q
  · refine ⟨⟨fun q' hq' ↦ ?_, ?_⟩, Or.inl ⟨1, ?_, ?_⟩⟩
    · simp only at hq'; rcases hq' with rfl; simp
    · simp
    · simp
    · simp
  · refine ⟨⟨fun q' hq' ↦ ?_, ?_⟩, Or.inr ?_⟩
    · simp at hq'
    · simp
    · simp

/-- Non-tautology negative witness on `EuclideanSpace ℝ (Fin 1)`:
the constant function `u = 1` is not a stationary hybrid QVI subsolution for `H(x, q, p) = ‖p‖^2`,
`lam = 1`. -/
private theorem witness_not_hybridQVISubsolOn_fin1 :
    ¬ IsHybridQVISubsolOn
      (fun (_ : EuclideanSpace ℝ (Fin 1)) (_ : Fin 2) p ↦ ‖p‖ ^ 2)
      (fun q : Fin 2 ↦ if q = 0 then {1} else ∅)
      (fun _ _ _ ↦ (1 : ℝ)) 1 (fun _ ↦ Set.univ)
      (fun _ _ ↦ (1 : ℝ)) := by
  intro h
  have ht : TouchesFromAboveOn (Set.univ : Set (EuclideanSpace ℝ (Fin 1)))
      (fun _ ↦ (1 : ℝ)) (fun _ ↦ (1 : ℝ)) 0 :=
    touchesFromAboveOn_iff.mpr ⟨Set.mem_univ 0, rfl, .of_forall fun _ ↦ le_rfl⟩
  have hres := (h 1 0 (fun _ ↦ (1 : ℝ)) contDiffAt_const ht).2
  norm_num at hres

/-- Positive non-vacuity witness for the backward evolutionary hybrid HJB–QVI on
`Set.Ioo 0 1 ×ˢ Set.univ`. -/
private theorem witness_evoHybridQVISolOn_fin1 :
    IsEvoHybridQVISolOn
      (fun (_ : EuclideanSpace ℝ (Fin 1)) (q : Fin 2) p ↦ if q = 0 then ‖p‖ ^ 2 - 2 else ‖p‖ ^ 2)
      (fun q : Fin 2 ↦ if q = 0 then {1} else ∅)
      (fun _ _ _ ↦ (1 : ℝ)) 1 (Set.Ioo 0 1) (fun _ ↦ Set.univ)
      (fun _ _ (q : Fin 2) ↦ if q = 0 then (1 : ℝ) else 0) := by
  have hcont : ∀ q : Fin 2,
      ContDiffOn ℝ 1 (Function.uncurry fun (_ : ℝ) (_ : EuclideanSpace ℝ (Fin 1)) ↦
        if q = 0 then (1 : ℝ) else 0) (Set.Ioo 0 1 ×ˢ Set.univ) :=
    fun _ ↦ contDiff_const.contDiffOn
  rw [isEvoHybridQVISolOn_iff_classical (fun _ ↦ isOpen_Ioo.prod isOpen_univ) hcont]
  intro q t₀ _ x₀ _
  fin_cases q
  · refine ⟨⟨fun q' hq' ↦ ?_, ?_⟩, Or.inl ⟨1, ?_, ?_⟩⟩
    · simp only at hq'; rcases hq' with rfl; simp
    · simp
    · simp
    · simp
  · refine ⟨⟨fun q' hq' ↦ ?_, ?_⟩, Or.inr ?_⟩
    · simp at hq'
    · simp
    · simp

end Witnesses

end PaperLib.PDE
