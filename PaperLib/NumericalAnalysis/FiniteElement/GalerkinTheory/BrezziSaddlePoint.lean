/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumericalAnalysis.FiniteElement.SaddlePoint.Brezzi

import PaperLib.NumericalAnalysis.FiniteElement.SaddlePoint.PetrovGalerkin

/-!
# Babuška–Brezzi Inf–Sup Theory, Saddle-Point Systems, and Fortin's Criterion

This module develops abstract mixed saddle-point variational theory in the namespace
`PaperLib.NumericalAnalysis.GalerkinFEM`, building on the saddle-point foundations of
`PaperLib.NumericalAnalysis.FiniteElement.SaddlePoint`. All results are proved unconditionally
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

1. **Saddle-point systems, kernel coercivity, and discrete LBB inf–sup stability**:
   `IsSaddlePointSolution`, `KernelCoercive`, and `DiscreteInfSup`, together with the signed
   supremum characterization `opNorm_strongDual_eq_sSup_pos` and `discreteInfSup_iff_sSup` showing
   `β * ‖q_h‖ ≤ sup_{v_h ∈ V_h \ {0}} b(v_h, q_h) / ‖v_h‖`.
2. **Brezzi's splitting theorem (Ladyzhenskaya–Babuška–Brezzi)**: existence and uniqueness
   (`babuska_brezzi_existence_unique`), optimal a priori stability bounds in terms of
   `(α, β, ‖a‖)` (`babuska_brezzi_apriori_stability`, `babuska_brezzi_apriori_stability_of_bounds`),
   and discrete mixed well-posedness (`babuska_brezzi_discrete_wellPosed`).
3. **Brezzi–Falk mixed finite element error estimates**: best-approximation quasi-optimal error
   bounds for both primal and multiplier variables (`babuska_brezzi_mixed_error`,
   `babuska_brezzi_mixed_error_decoupled_rhs`) and kernel-conforming pressure-robust primal
   decoupling (`babuska_brezzi_primal_error_kernel_conforming`).
4. **Fortin's criterion**: a bounded Fortin operator `Π_h : V →L[ℝ] V_h` preserving
   `b(v - Π_h v, q_h) = 0` transfers continuous inf–sup stability `β` to discrete inf–sup stability
   `β / ‖Π_h‖` (`fortin_operator_implies_discreteInfSup`), together with the explicit-bound variant
   (`fortin_operator_implies_discreteInfSup_of_bound`) and Hilbert-space converse
   (`exists_fortin_operator_of_discreteInfSup`).

## Main definitions

* `PaperLib.NumericalAnalysis.GalerkinFEM.IsSaddlePointSolution`: predicate asserting that
  `(u, p) : V × Q` solves the mixed saddle-point system `a u v + b v p = f v` and `b u q = g q`.
* `PaperLib.NumericalAnalysis.GalerkinFEM.KernelCoercive`: `α`-coercivity (`α > 0`) of `a` on
  the constraint kernel `ker B = {v ∈ V | ∀ q, b v q = 0}`.
* `PaperLib.NumericalAnalysis.GalerkinFEM.DiscreteInfSup`: discrete Ladyzhenskaya–Babuška–Brezzi
  inf–sup stability of `b` on subspaces `V_h ≤ V` and `Q_h ≤ Q` with constant `β > 0`.

## Main results

* `PaperLib.NumericalAnalysis.GalerkinFEM.opNorm_strongDual_eq_sSup_pos`,
  `PaperLib.NumericalAnalysis.GalerkinFEM.discreteInfSup_iff_sSup`,
  `PaperLib.NumericalAnalysis.GalerkinFEM.continuous_infSup_iff_sSup`: signed dual-norm and
  textbook supremum characterizations of discrete and continuous LBB inf–sup stability.
* `PaperLib.NumericalAnalysis.GalerkinFEM.babuska_brezzi_existence_unique`,
  `PaperLib.NumericalAnalysis.GalerkinFEM.babuska_brezzi_apriori_stability`,
  `PaperLib.NumericalAnalysis.GalerkinFEM.babuska_brezzi_apriori_stability_of_bounds`,
  `PaperLib.NumericalAnalysis.GalerkinFEM.babuska_brezzi_discrete_wellPosed`: Brezzi's splitting
  theorem, sharp a priori stability estimates, and discrete subspace well-posedness.
* `PaperLib.NumericalAnalysis.GalerkinFEM.babuska_brezzi_mixed_error`,
  `PaperLib.NumericalAnalysis.GalerkinFEM.babuska_brezzi_mixed_error_decoupled_rhs`,
  `PaperLib.NumericalAnalysis.GalerkinFEM.babuska_brezzi_primal_error_kernel_conforming`:
  Brezzi–Falk quasi-optimal mixed FEM error bounds and pressure-robust kernel-conforming primal
  decoupling.
* `PaperLib.NumericalAnalysis.GalerkinFEM.fortin_operator_implies_discreteInfSup`,
  `PaperLib.NumericalAnalysis.GalerkinFEM.fortin_operator_implies_discreteInfSup_of_bound`,
  `PaperLib.NumericalAnalysis.GalerkinFEM.exists_fortin_operator_of_discreteInfSup`: Fortin's
  criterion (operator-norm and general bounded forms) and its Hilbert-space converse.

## References

* I. Babuška, *The finite element method with Lagrangian multipliers*, Numerische Mathematik 20
  (1973), no. 3, 179–192, doi:10.1007/bf01436561.
* F. Brezzi, *On the existence, uniqueness and approximation of saddle-point problems arising
  from Lagrangian multipliers*, RAIRO Analyse Numérique 8 (1974), no. R2, 129–151,
  doi:10.1051/m2an/197408r201291.
* M. Fortin, *An analysis of the convergence of mixed finite element methods*, RAIRO Analyse
  Numérique 11 (1977), no. 4, 341–354, doi:10.1051/m2an/1977110403411.
* R. S. Falk and J. E. Osborn, *Error estimates for mixed methods*, RAIRO Analyse Numérique 14
  (1980), no. 3, 249–277, doi:10.1051/m2an/1980140302491.
* V. Girault and P.-A. Raviart, *Finite Element Methods for Navier–Stokes Equations*, Springer
  Series in Computational Mathematics 5, Springer, 1986, doi:10.1007/978-3-642-61623-5.
* S. C. Brenner and L. R. Scott, *The Mathematical Theory of Finite Element Methods*, 2nd ed.,
  Texts in Applied Mathematics 15, Springer, 2002, doi:10.1007/978-1-4757-3658-8.
* D. Boffi, F. Brezzi, and M. Fortin, *Mixed Finite Element Methods and Applications*, Springer
  Series in Computational Mathematics 44, Springer, 2013, doi:10.1007/978-3-642-36519-5,
  ISBN 978-3-642-36518-8.

## Tags

saddle-point problem, Babuška–Brezzi, LBB condition, Fortin criterion, mixed finite element
-/

public section

noncomputable section

open scoped InnerProductSpace

namespace PaperLib.NumericalAnalysis.GalerkinFEM

/-! ### 1. Saddle-Point Solutions, Kernel Coercivity, and Discrete LBB Inf–Sup Condition -/

section Predicates

variable {V Q : Type*} [SeminormedAddCommGroup V] [NormedSpace ℝ V]
  [SeminormedAddCommGroup Q] [NormedSpace ℝ Q]

/-- `(u, p) : V × Q` solves the mixed saddle-point variational system
`a u v + b v p = f v` (`∀ v : V`) and `b u q = g q` (`∀ q : Q`). -/
def IsSaddlePointSolution (a : V →L[ℝ] V →L[ℝ] ℝ) (b : V →L[ℝ] Q →L[ℝ] ℝ)
    (f : StrongDual ℝ V) (g : StrongDual ℝ Q) (u : V) (p : Q) : Prop :=
  (∀ v : V, a u v + b v p = f v) ∧ (∀ q : Q, b u q = g q)

/-- Equivalence characterization of `IsSaddlePointSolution`. -/
theorem isSaddlePointSolution_iff {a : V →L[ℝ] V →L[ℝ] ℝ} {b : V →L[ℝ] Q →L[ℝ] ℝ}
    {f : StrongDual ℝ V} {g : StrongDual ℝ Q} {u : V} {p : Q} :
    IsSaddlePointSolution a b f g u p ↔
      (∀ v : V, a u v + b v p = f v) ∧ (∀ q : Q, b u q = g q) :=
  Iff.rfl

/-- Primal variational equation satisfied by a saddle-point solution. -/
theorem IsSaddlePointSolution.primal_eq {a : V →L[ℝ] V →L[ℝ] ℝ} {b : V →L[ℝ] Q →L[ℝ] ℝ}
    {f : StrongDual ℝ V} {g : StrongDual ℝ Q} {u : V} {p : Q}
    (h : IsSaddlePointSolution a b f g u p) (v : V) :
    a u v + b v p = f v :=
  h.1 v

/-- Constraint variational equation satisfied by a saddle-point solution. -/
theorem IsSaddlePointSolution.constraint_eq {a : V →L[ℝ] V →L[ℝ] ℝ} {b : V →L[ℝ] Q →L[ℝ] ℝ}
    {f : StrongDual ℝ V} {g : StrongDual ℝ Q} {u : V} {p : Q}
    (h : IsSaddlePointSolution a b f g u p) (q : Q) :
    b u q = g q :=
  h.2 q

/-- **Kernel coercivity**: `a : V →L[ℝ] V →L[ℝ] ℝ` is `α`-coercive (`0 < α`) on the constraint
kernel `ker B = {v ∈ V | ∀ q, b v q = 0}`. -/
def KernelCoercive (a : V →L[ℝ] V →L[ℝ] ℝ) (b : V →L[ℝ] Q →L[ℝ] ℝ) (α : ℝ) : Prop :=
  0 < α ∧ ∀ v : V, (∀ q : Q, b v q = 0) → α * ‖v‖ ^ 2 ≤ a v v

/-- Equivalence characterization of `KernelCoercive`. -/
theorem kernelCoercive_iff {a : V →L[ℝ] V →L[ℝ] ℝ} {b : V →L[ℝ] Q →L[ℝ] ℝ} {α : ℝ} :
    KernelCoercive a b α ↔ 0 < α ∧ ∀ v : V, (∀ q : Q, b v q = 0) → α * ‖v‖ ^ 2 ≤ a v v :=
  Iff.rfl

/-- Characterization of `KernelCoercive` in terms of `b.ker`. -/
theorem kernelCoercive_iff_ker {a : V →L[ℝ] V →L[ℝ] ℝ} {b : V →L[ℝ] Q →L[ℝ] ℝ} {α : ℝ} :
    KernelCoercive a b α ↔ 0 < α ∧ ∀ v ∈ b.ker, α * ‖v‖ ^ 2 ≤ a v v := by
  rw [kernelCoercive_iff]
  refine and_congr_right fun _ ↦ forall_congr' fun v ↦ ?_
  have hker : v ∈ b.ker ↔ ∀ q : Q, b v q = 0 := by
    rw [LinearMap.mem_ker]
    exact ⟨fun h q ↦ congrArg (fun f : Q →L[ℝ] ℝ ↦ f q) h,
      fun h ↦ ContinuousLinearMap.ext h⟩
  rw [hker]

/-- Positivity of the kernel coercivity constant. -/
theorem KernelCoercive.pos {a : V →L[ℝ] V →L[ℝ] ℝ} {b : V →L[ℝ] Q →L[ℝ] ℝ} {α : ℝ}
    (ha : KernelCoercive a b α) : 0 < α :=
  ha.1

/-- Coercivity inequality on `b.ker`. -/
theorem KernelCoercive.coercive_on_ker {a : V →L[ℝ] V →L[ℝ] ℝ} {b : V →L[ℝ] Q →L[ℝ] ℝ} {α : ℝ}
    (ha : KernelCoercive a b α) {v : V} (hv : v ∈ b.ker) : α * ‖v‖ ^ 2 ≤ a v v :=
  (kernelCoercive_iff_ker.mp ha).2 v hv

/-- Monotonicity of `KernelCoercive` in the coercivity constant. -/
theorem KernelCoercive.mono {a : V →L[ℝ] V →L[ℝ] ℝ} {b : V →L[ℝ] Q →L[ℝ] ℝ} {α₁ α₂ : ℝ}
    (ha : KernelCoercive a b α₂) (hα₁ : 0 < α₁) (hle : α₁ ≤ α₂) :
    KernelCoercive a b α₁ :=
  ⟨hα₁, fun v hv ↦
    (mul_le_mul_of_nonneg_right hle (sq_nonneg ‖v‖)).trans (ha.2 v hv)⟩

/-- Global coercivity of `a` implies `KernelCoercive a b α` for every constraint form `b`. -/
theorem KernelCoercive.of_global {a : V →L[ℝ] V →L[ℝ] ℝ} (b : V →L[ℝ] Q →L[ℝ] ℝ) {α : ℝ}
    (hα : 0 < α) (hcoer : ∀ v : V, α * ‖v‖ ^ 2 ≤ a v v) :
    KernelCoercive a b α :=
  ⟨hα, fun v _ ↦ hcoer v⟩

end Predicates

section DiscreteInfSupSection

variable {V Q : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup Q] [NormedSpace ℝ Q]

/-- **Discrete Ladyzhenskaya–Babuška–Brezzi (LBB) inf–sup condition** for a continuous bilinear
constraint form `b : V →L[ℝ] Q →L[ℝ] ℝ` on subspaces `V_h ≤ V` and `Q_h ≤ Q` with constant
`β > 0`: for every `q_h ∈ Q_h`,
`β * ‖q_h‖ ≤ ‖(b.bilinearComp V_h.subtypeL Q_h.subtypeL).flip q_h‖`
(equivalently, `β * ‖q_h‖ ≤ sup_{v_h ∈ V_h \ {0}} b(v_h, q_h) / ‖v_h‖` when `V_h` is nontrivial). -/
def DiscreteInfSup (b : V →L[ℝ] Q →L[ℝ] ℝ) (V_h : Submodule ℝ V) (Q_h : Submodule ℝ Q)
    (β : ℝ) : Prop :=
  (b.bilinearComp V_h.subtypeL Q_h.subtypeL).flip.SatisfiesInfSupWith β

/-- Characterization of `DiscreteInfSup` via `ContinuousLinearMap.SatisfiesInfSupWith`. -/
theorem discreteInfSup_iff_satisfiesInfSupWith {b : V →L[ℝ] Q →L[ℝ] ℝ}
    {V_h : Submodule ℝ V} {Q_h : Submodule ℝ Q} {β : ℝ} :
    DiscreteInfSup b V_h Q_h β ↔
      (b.bilinearComp V_h.subtypeL Q_h.subtypeL).flip.SatisfiesInfSupWith β :=
  Iff.rfl

/-- Explicit operator-norm characterization of `DiscreteInfSup`. -/
theorem discreteInfSup_iff {b : V →L[ℝ] Q →L[ℝ] ℝ} {V_h : Submodule ℝ V} {Q_h : Submodule ℝ Q}
    {β : ℝ} :
    DiscreteInfSup b V_h Q_h β ↔
      0 < β ∧ ∀ q_h : Q_h,
        β * ‖q_h.1‖ ≤ ‖(b.bilinearComp V_h.subtypeL Q_h.subtypeL).flip q_h‖ := by
  rw [discreteInfSup_iff_satisfiesInfSupWith, ContinuousLinearMap.satisfiesInfSupWith_iff]
  rfl

/-- Positivity of the discrete inf–sup constant. -/
theorem DiscreteInfSup.pos {b : V →L[ℝ] Q →L[ℝ] ℝ} {V_h : Submodule ℝ V} {Q_h : Submodule ℝ Q}
    {β : ℝ} (hb : DiscreteInfSup b V_h Q_h β) : 0 < β :=
  ContinuousLinearMap.SatisfiesInfSupWith.pos (discreteInfSup_iff_satisfiesInfSupWith.mp hb)

/-- Monotonicity of `DiscreteInfSup` in the inf–sup constant. -/
theorem DiscreteInfSup.mono {b : V →L[ℝ] Q →L[ℝ] ℝ} {V_h : Submodule ℝ V} {Q_h : Submodule ℝ Q}
    {β₁ β₂ : ℝ} (hb : DiscreteInfSup b V_h Q_h β₂) (hβ₁ : 0 < β₁) (hle : β₁ ≤ β₂) :
    DiscreteInfSup b V_h Q_h β₁ :=
  discreteInfSup_iff_satisfiesInfSupWith.mpr
    (ContinuousLinearMap.SatisfiesInfSupWith.mono
      (discreteInfSup_iff_satisfiesInfSupWith.mp hb) hβ₁ hle)

/-- On the full spaces `⊤ × ⊤`, `DiscreteInfSup b ⊤ ⊤ β` is equivalent to the continuous LBB
condition `b.flip.SatisfiesInfSupWith β`. -/
@[simp]
theorem discreteInfSup_top_iff {b : V →L[ℝ] Q →L[ℝ] ℝ} {β : ℝ} :
    DiscreteInfSup b ⊤ ⊤ β ↔ b.flip.SatisfiesInfSupWith β := by
  have hnorm : ∀ q : Q,
      ‖(b.bilinearComp (⊤ : Submodule ℝ V).subtypeL (⊤ : Submodule ℝ Q).subtypeL).flip
        ⟨q, trivial⟩‖ = ‖b.flip q‖ := by
    intro q
    refine le_antisymm ?_ ?_
    · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦ ?_
      change ‖b v.1 q‖ ≤ ‖b.flip q‖ * ‖v.1‖
      exact (b.flip q).le_opNorm v.1
    · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦ ?_
      have h :=
        ((b.bilinearComp (⊤ : Submodule ℝ V).subtypeL (⊤ : Submodule ℝ Q).subtypeL).flip
          ⟨q, trivial⟩).le_opNorm ⟨v, trivial⟩
      change ‖b v q‖ ≤ _ * ‖v‖
      exact h
  rw [discreteInfSup_iff, ContinuousLinearMap.satisfiesInfSupWith_iff]
  refine and_congr_right fun _ ↦ ⟨fun h q ↦ ?_, fun h q ↦ ?_⟩
  · simpa only [hnorm q] using h ⟨q, trivial⟩
  · simpa only [hnorm q.1] using h q.1

/-- On a nontrivial multiplier space `Q_h`, any discrete inf–sup constant satisfies `β ≤ ‖b‖`. -/
theorem DiscreteInfSup.le_norm {b : V →L[ℝ] Q →L[ℝ] ℝ} {V_h : Submodule ℝ V}
    {Q_h : Submodule ℝ Q} [Nontrivial Q_h] {β : ℝ} (hb : DiscreteInfSup b V_h Q_h β) :
    β ≤ ‖b‖ := by
  obtain ⟨q, hq⟩ := exists_ne (0 : Q_h)
  have hq_pos : 0 < ‖q.1‖ := norm_pos_iff.mpr (Submodule.coe_eq_zero.not.mpr hq)
  have hlow : β * ‖q.1‖ ≤ ‖(b.bilinearComp V_h.subtypeL Q_h.subtypeL).flip q‖ :=
    (discreteInfSup_iff.mp hb).2 q
  have hup : ‖(b.bilinearComp V_h.subtypeL Q_h.subtypeL).flip q‖ ≤ ‖b‖ * ‖q.1‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg b) (norm_nonneg q.1))
      fun v ↦ ?_
    change ‖b v.1 q.1‖ ≤ ‖b‖ * ‖q.1‖ * ‖v.1‖
    calc ‖b v.1 q.1‖ ≤ ‖b‖ * ‖v.1‖ * ‖q.1‖ := b.le_opNorm₂ v.1 q.1
      _ = ‖b‖ * ‖q.1‖ * ‖v.1‖ := by ring
  exact le_of_mul_le_mul_right (hlow.trans hup) hq_pos

/-- Signed supremum characterization of the dual norm on a nontrivial real normed space `W`:
`‖ℓ‖ = sup_{w ≠ 0} (ℓ w / ‖w‖)`. -/
theorem opNorm_strongDual_eq_sSup_pos {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [Nontrivial W] (ℓ : StrongDual ℝ W) :
    ‖ℓ‖ = sSup ((fun w : {w : W // w ≠ 0} ↦ ℓ w.1 / ‖w.1‖) '' Set.univ) := by
  obtain ⟨w₀, hw₀⟩ := exists_ne (0 : W)
  have hne : ((fun w : {w : W // w ≠ 0} ↦ ℓ w.1 / ‖w.1‖) '' Set.univ).Nonempty :=
    ⟨ℓ w₀ / ‖w₀‖, ⟨⟨w₀, hw₀⟩, Set.mem_univ _, rfl⟩⟩
  have hquot_le : ∀ w : {w : W // w ≠ 0}, ℓ w.1 / ‖w.1‖ ≤ ‖ℓ‖ := fun w ↦ by
    rw [div_le_iff₀ (norm_pos_iff.mpr w.2)]
    exact (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using ℓ.le_opNorm w.1)
  have hbdd : BddAbove ((fun w : {w : W // w ≠ 0} ↦ ℓ w.1 / ‖w.1‖) '' Set.univ) := by
    refine ⟨‖ℓ‖, ?_⟩
    rintro _ ⟨w, -, rfl⟩
    exact hquot_le w
  have hnonneg : 0 ≤ sSup ((fun w : {w : W // w ≠ 0} ↦ ℓ w.1 / ‖w.1‖) '' Set.univ) := by
    by_cases hsign : 0 ≤ ℓ w₀
    · exact le_trans (div_nonneg hsign (norm_nonneg _))
        (le_csSup hbdd ⟨⟨w₀, hw₀⟩, Set.mem_univ _, rfl⟩)
    · have hpos : 0 ≤ ℓ (-w₀) / ‖-w₀‖ := by
        rw [map_neg, norm_neg]
        exact div_nonneg (by linarith) (norm_nonneg _)
      exact le_trans hpos (le_csSup hbdd ⟨⟨-w₀, neg_ne_zero.mpr hw₀⟩, Set.mem_univ _, rfl⟩)
  refine le_antisymm ?_ ?_
  · refine ℓ.opNorm_le_bound hnonneg fun w ↦ ?_
    by_cases hw : w = 0
    · simp [hw]
    · rw [Real.norm_eq_abs, abs_le]
      constructor
      · have hmem := le_csSup hbdd ⟨⟨-w, neg_ne_zero.mpr hw⟩, Set.mem_univ _, rfl⟩
        dsimp only at hmem
        rw [map_neg, norm_neg, div_le_iff₀ (norm_pos_iff.mpr hw)] at hmem
        linarith
      · have hmem := le_csSup hbdd ⟨⟨w, hw⟩, Set.mem_univ _, rfl⟩
        dsimp only at hmem
        rw [div_le_iff₀ (norm_pos_iff.mpr hw)] at hmem
        linarith
  · refine csSup_le hne ?_
    rintro _ ⟨w, -, rfl⟩
    exact hquot_le w

/-- Textbook supremum form of `DiscreteInfSup`: on a nontrivial trial space `V_h`,
`DiscreteInfSup b V_h Q_h β` holds iff `0 < β` and
`β * ‖q_h‖ ≤ sup_{v_h ∈ V_h \ {0}} b(v_h, q_h) / ‖v_h‖` for all `q_h ∈ Q_h`. -/
theorem discreteInfSup_iff_sSup {b : V →L[ℝ] Q →L[ℝ] ℝ} {V_h : Submodule ℝ V} [Nontrivial V_h]
    {Q_h : Submodule ℝ Q} {β : ℝ} :
    DiscreteInfSup b V_h Q_h β ↔
      0 < β ∧ ∀ q_h ∈ Q_h,
        β * ‖q_h‖ ≤
          sSup ((fun v : {v : V_h // v ≠ 0} ↦ b v.1.1 q_h / ‖(v.1 : V)‖) '' Set.univ) := by
  rw [discreteInfSup_iff]
  refine and_congr_right fun _ ↦ ⟨fun h q_h hq_h ↦ ?_, fun h q_h ↦ ?_⟩
  · have hq := h ⟨q_h, hq_h⟩
    rw [opNorm_strongDual_eq_sSup_pos] at hq
    exact hq
  · have hq := h q_h.1 q_h.2
    rw [opNorm_strongDual_eq_sSup_pos]
    exact hq

/-- Textbook supremum form of the continuous LBB inf–sup condition on a nontrivial space `V`:
`DiscreteInfSup b ⊤ ⊤ β` holds iff `0 < β` and
`β * ‖q‖ ≤ sup_{v ∈ V \ {0}} b(v, q) / ‖v‖` for all `q : Q`. -/
theorem continuous_infSup_iff_sSup [Nontrivial V] {b : V →L[ℝ] Q →L[ℝ] ℝ} {β : ℝ} :
    DiscreteInfSup b ⊤ ⊤ β ↔
      0 < β ∧ ∀ q : Q,
        β * ‖q‖ ≤ sSup ((fun v : {v : V // v ≠ 0} ↦ b v.1 q / ‖v.1‖) '' Set.univ) := by
  rw [discreteInfSup_top_iff, ContinuousLinearMap.satisfiesInfSupWith_iff]
  refine and_congr_right fun _ ↦ forall_congr' fun q ↦ ?_
  rw [opNorm_strongDual_eq_sSup_pos (b.flip q)]
  rfl

end DiscreteInfSupSection

/-! ### 2. Brezzi's Splitting Theorem: Existence, Uniqueness, and A Priori Stability -/

section BrezziTheorem

variable {V Q : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup Q] [InnerProductSpace ℝ Q] [CompleteSpace Q]

/-- **Brezzi's Saddle-Point Existence and Uniqueness Theorem (LBB)**: on real Hilbert spaces
`V × Q`, if `a` is `α`-coercive on `ker B` (`KernelCoercive a b α`) and `b` satisfies the
continuous LBB inf–sup condition (`DiscreteInfSup b ⊤ ⊤ β`), then for every
`(f, g) : StrongDual ℝ V × StrongDual ℝ Q` there exists a unique `(u, p) : V × Q` solving
`a u v + b v p = f v` (`∀ v : V`) and `b u q = g q` (`∀ q : Q`). -/
theorem babuska_brezzi_existence_unique {a : V →L[ℝ] V →L[ℝ] ℝ} {b : V →L[ℝ] Q →L[ℝ] ℝ}
    {α β : ℝ} (ha : KernelCoercive a b α) (hb : DiscreteInfSup b ⊤ ⊤ β)
    (f : StrongDual ℝ V) (g : StrongDual ℝ Q) :
    ∃! up : V × Q, IsSaddlePointSolution a b f g up.1 up.2 :=
  ContinuousLinearMap.existsUnique_saddlePoint ha.pos
    (fun _ hv ↦ ha.coercive_on_ker hv) (discreteInfSup_top_iff.mp hb) f g

/-- **Brezzi's Optimal A Priori Stability Estimates**: any solution `(u, p)` of the saddle-point
system satisfies
`‖u‖ ≤ (1 / α) * ‖f‖ + (1 / β) * (1 + ‖a‖ / α) * ‖g‖` and
`‖p‖ ≤ (1 / β) * (1 + ‖a‖ / α) * ‖f‖ + (‖a‖ / β ^ 2) * (1 + ‖a‖ / α) * ‖g‖`. -/
theorem babuska_brezzi_apriori_stability {a : V →L[ℝ] V →L[ℝ] ℝ} {b : V →L[ℝ] Q →L[ℝ] ℝ}
    {α β : ℝ} (ha : KernelCoercive a b α) (hb : DiscreteInfSup b ⊤ ⊤ β)
    {f : StrongDual ℝ V} {g : StrongDual ℝ Q} {u : V} {p : Q}
    (hsol : IsSaddlePointSolution a b f g u p) :
    ‖u‖ ≤ (1 / α) * ‖f‖ + (1 / β) * (1 + ‖a‖ / α) * ‖g‖ ∧
      ‖p‖ ≤ (1 / β) * (1 + ‖a‖ / α) * ‖f‖ + (‖a‖ / β ^ 2) * (1 + ‖a‖ / α) * ‖g‖ := by
  have ha_ker : ∀ v ∈ b.ker, α * ‖v‖ ^ 2 ≤ a v v := fun _ hv ↦ ha.coercive_on_ker hv
  have hb_sup : b.flip.SatisfiesInfSupWith β := discreteInfSup_top_iff.mp hb
  have heq : (u, p) = ContinuousLinearMap.brezziSolution a b ha.pos ha_ker hb_sup f g :=
    ContinuousLinearMap.eq_brezziSolution ha.pos ha_ker hb_sup hsol.primal_eq hsol.constraint_eq
  have hu_eq : u = ContinuousLinearMap.brezziPrimal a b ha.pos ha_ker hb_sup f g := by
    rw [ContinuousLinearMap.brezziPrimal_def]
    exact congrArg Prod.fst heq
  have hp_eq : p = ContinuousLinearMap.brezziMultiplier a b ha.pos ha_ker hb_sup f g := by
    rw [ContinuousLinearMap.brezziMultiplier_def]
    exact congrArg Prod.snd heq
  rw [hu_eq, hp_eq]
  exact ⟨ContinuousLinearMap.norm_brezziPrimal_le a b ha.pos ha_ker hb_sup f g,
    ContinuousLinearMap.norm_brezziMultiplier_le a b ha.pos ha_ker hb_sup f g⟩

/-- Explicit continuity-bound form of `babuska_brezzi_apriori_stability` with
`|a x y| ≤ M_a * ‖x‖ * ‖y‖`. -/
theorem babuska_brezzi_apriori_stability_of_bounds {a : V →L[ℝ] V →L[ℝ] ℝ}
    {b : V →L[ℝ] Q →L[ℝ] ℝ} {α β M_a : ℝ}
    (ha : KernelCoercive a b α) (hb : DiscreteInfSup b ⊤ ⊤ β)
    (hMa : 0 ≤ M_a) (ha_bdd : ∀ x y : V, |a x y| ≤ M_a * ‖x‖ * ‖y‖)
    {f : StrongDual ℝ V} {g : StrongDual ℝ Q} {u : V} {p : Q}
    (hsol : IsSaddlePointSolution a b f g u p) :
    ‖u‖ ≤ (1 / α) * ‖f‖ + (1 / β) * (1 + M_a / α) * ‖g‖ ∧
      ‖p‖ ≤ (1 / β) * (1 + M_a / α) * ‖f‖ + (M_a / β ^ 2) * (1 + M_a / α) * ‖g‖ := by
  have hnorm_a : ‖a‖ ≤ M_a :=
    ContinuousLinearMap.opNorm_le_bound₂ a hMa fun x y ↦ by
      simpa only [Real.norm_eq_abs] using ha_bdd x y
  obtain ⟨hu, hp⟩ := babuska_brezzi_apriori_stability ha hb hsol
  have hα : 0 < α := ha.pos
  have hβ : 0 < β := hb.pos
  exact ⟨hu.trans (by gcongr), hp.trans (by gcongr)⟩

end BrezziTheorem

section DiscreteBrezziWellPosed

variable {V Q : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup Q] [InnerProductSpace ℝ Q]

/-- **Discrete mixed saddle-point well-posedness**: on complete (closed) subspaces `V_h ≤ V` and
`Q_h ≤ Q`, discrete kernel coercivity and `DiscreteInfSup b V_h Q_h β_h` yield a unique discrete
solution `(u_h, p_h) ∈ V_h × Q_h` together with the explicit discrete a priori stability bounds
`‖u_h‖ ≤ (1 / α_h) * ‖f‖ + (1 / β_h) * (1 + ‖a‖ / α_h) * ‖g‖` and
`‖p_h‖ ≤ (1 / β_h) * (1 + ‖a‖ / α_h) * ‖f‖ + (‖a‖ / β_h ^ 2) * (1 + ‖a‖ / α_h) * ‖g‖`. -/
theorem babuska_brezzi_discrete_wellPosed {a : V →L[ℝ] V →L[ℝ] ℝ} {b : V →L[ℝ] Q →L[ℝ] ℝ}
    (V_h : Submodule ℝ V) [CompleteSpace V_h] (Q_h : Submodule ℝ Q) [CompleteSpace Q_h]
    {α_h β_h : ℝ}
    (ha_h : KernelCoercive (a.bilinearComp V_h.subtypeL V_h.subtypeL)
      (b.bilinearComp V_h.subtypeL Q_h.subtypeL) α_h)
    (hb_h : DiscreteInfSup b V_h Q_h β_h)
    (f : StrongDual ℝ V) (g : StrongDual ℝ Q) :
    (∃! up : V_h × Q_h,
      (∀ v_h ∈ V_h, a up.1.1 v_h + b v_h up.2.1 = f v_h) ∧
      (∀ q_h ∈ Q_h, b up.1.1 q_h = g q_h)) ∧
    ∀ up : V_h × Q_h,
      (∀ v_h ∈ V_h, a up.1.1 v_h + b v_h up.2.1 = f v_h) →
      (∀ q_h ∈ Q_h, b up.1.1 q_h = g q_h) →
      ‖up.1.1‖ ≤ (1 / α_h) * ‖f‖ + (1 / β_h) * (1 + ‖a‖ / α_h) * ‖g‖ ∧
        ‖up.2.1‖ ≤ (1 / β_h) * (1 + ‖a‖ / α_h) * ‖f‖ +
          (‖a‖ / β_h ^ 2) * (1 + ‖a‖ / α_h) * ‖g‖ := by
  let a_h := a.bilinearComp V_h.subtypeL V_h.subtypeL
  let b_h := b.bilinearComp V_h.subtypeL Q_h.subtypeL
  let f_h : StrongDual ℝ V_h := f.comp V_h.subtypeL
  let g_h : StrongDual ℝ Q_h := g.comp Q_h.subtypeL
  have hb_h' : b_h.flip.SatisfiesInfSupWith β_h := discreteInfSup_iff_satisfiesInfSupWith.mp hb_h
  have hb_top : DiscreteInfSup b_h ⊤ ⊤ β_h := discreteInfSup_top_iff.mpr hb_h'
  constructor
  · -- Step 1: Existence and uniqueness on the restricted Hilbert spaces `V_h × Q_h`.
    obtain ⟨up, hup, huniq⟩ :=
      ContinuousLinearMap.existsUnique_saddlePoint (a := a_h) (b := b_h)
        ha_h.pos (fun _ hv ↦ ha_h.coercive_on_ker hv) hb_h' f_h g_h
    refine ⟨up, ⟨fun v_h hv_h ↦ hup.1 ⟨v_h, hv_h⟩, fun q_h hq_h ↦ hup.2 ⟨q_h, hq_h⟩⟩, ?_⟩
    rintro up' ⟨hprimal, hconstr⟩
    exact huniq up' ⟨fun v_h ↦ hprimal v_h.1 v_h.2, fun q_h ↦ hconstr q_h.1 q_h.2⟩
  · -- Step 2: Transfer stability bounds using restriction-norm inequalities.
    intro up hprimal hconstr
    have hsol_h : IsSaddlePointSolution a_h b_h f_h g_h up.1 up.2 :=
      ⟨fun v_h ↦ hprimal v_h.1 v_h.2, fun q_h ↦ hconstr q_h.1 q_h.2⟩
    obtain ⟨hu_h, hp_h⟩ := babuska_brezzi_apriori_stability ha_h hb_top hsol_h
    have hnorm_a : ‖a_h‖ ≤ ‖a‖ :=
      ContinuousLinearMap.opNorm_le_bound₂ a_h (norm_nonneg a) fun x y ↦ by
        change ‖a x.1 y.1‖ ≤ ‖a‖ * ‖x.1‖ * ‖y.1‖
        exact a.le_opNorm₂ x.1 y.1
    have hnorm_f : ‖f_h‖ ≤ ‖f‖ :=
      f_h.opNorm_le_bound (norm_nonneg f) fun x ↦ by
        change ‖f x.1‖ ≤ ‖f‖ * ‖x.1‖
        exact f.le_opNorm x.1
    have hnorm_g : ‖g_h‖ ≤ ‖g‖ :=
      g_h.opNorm_le_bound (norm_nonneg g) fun q ↦ by
        change ‖g q.1‖ ≤ ‖g‖ * ‖q.1‖
        exact g.le_opNorm q.1
    have hα : 0 < α_h := ha_h.pos
    have hβ : 0 < β_h := hb_h.pos
    exact ⟨hu_h.trans (by gcongr), hp_h.trans (by gcongr)⟩

end DiscreteBrezziWellPosed

/-! ### 3. Discrete Mixed-FEM Brezzi Quasi-Optimal Error Estimates -/

section MixedError

variable {V Q : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup Q] [InnerProductSpace ℝ Q]

private lemma le_mul_infDist_add {d C₁ C₂ : ℝ} (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    (x₁ : E₁) (W₁ : Submodule ℝ E₁) (x₂ : E₂) (W₂ : Submodule ℝ E₂)
    (h : ∀ w₁ ∈ W₁, ∀ w₂ ∈ W₂, d ≤ C₁ * ‖x₁ - w₁‖ + C₂ * ‖x₂ - w₂‖) :
    d ≤ C₁ * Metric.infDist x₁ (W₁ : Set E₁) + C₂ * Metric.infDist x₂ (W₂ : Set E₂) := by
  have hstep1 : ∀ w₂ ∈ W₂, d - C₂ * ‖x₂ - w₂‖ ≤ C₁ * Metric.infDist x₁ (W₁ : Set E₁) := by
    intro w₂ hw₂
    rcases eq_or_lt_of_le hC₁ with rfl | hC₁pos
    · simpa using h 0 W₁.zero_mem w₂ hw₂
    · rw [← div_le_iff₀' hC₁pos, Metric.le_infDist ⟨0, W₁.zero_mem⟩]
      intro w₁ hw₁
      rw [div_le_iff₀' hC₁pos, dist_eq_norm]
      linarith [h w₁ hw₁ w₂ hw₂]
  have hstep2 :
      d - C₁ * Metric.infDist x₁ (W₁ : Set E₁) ≤ C₂ * Metric.infDist x₂ (W₂ : Set E₂) := by
    rcases eq_or_lt_of_le hC₂ with rfl | hC₂pos
    · have h0 := hstep1 0 W₂.zero_mem
      linarith
    · rw [← div_le_iff₀' hC₂pos, Metric.le_infDist ⟨0, W₂.zero_mem⟩]
      intro w₂ hw₂
      rw [div_le_iff₀' hC₂pos, dist_eq_norm]
      linarith [hstep1 w₂ hw₂]
  linarith

/-- **Brezzi Quasi-Optimal Mixed Finite Element Error Estimate**: for a continuous saddle-point
solution `(u, p)` and a discrete mixed Galerkin solution `(u_h, p_h) ∈ V_h × Q_h` under discrete
kernel coercivity `α_h > 0` and discrete LBB stability `DiscreteInfSup b V_h Q_h β_h`,
`‖u - u_h‖ ≤ (1 + ‖a‖ / α_h) * (1 + ‖b‖ / β_h) * infDist u V_h + (‖b‖ / α_h) * infDist p Q_h` and
`‖p - p_h‖ ≤ (‖a‖ / β_h) * ‖u - u_h‖ + (1 + ‖b‖ / β_h) * infDist p Q_h`. -/
theorem babuska_brezzi_mixed_error {a : V →L[ℝ] V →L[ℝ] ℝ} {b : V →L[ℝ] Q →L[ℝ] ℝ}
    {V_h : Submodule ℝ V} [CompleteSpace V_h] {Q_h : Submodule ℝ Q} [CompleteSpace Q_h]
    {f : StrongDual ℝ V} {g : StrongDual ℝ Q} {u u_h : V} {p p_h : Q} {α_h β_h : ℝ}
    (hsol : IsSaddlePointSolution a b f g u p)
    (hu_h_mem : u_h ∈ V_h) (hp_h_mem : p_h ∈ Q_h)
    (hu_h_eq : ∀ v_h ∈ V_h, a u_h v_h + b v_h p_h = f v_h)
    (hb_h_eq : ∀ q_h ∈ Q_h, b u_h q_h = g q_h)
    (ha_h : KernelCoercive (a.bilinearComp V_h.subtypeL V_h.subtypeL)
      (b.bilinearComp V_h.subtypeL Q_h.subtypeL) α_h)
    (hb_h : DiscreteInfSup b V_h Q_h β_h) :
    ‖u - u_h‖ ≤
        (1 + ‖a‖ / α_h) * (1 + ‖b‖ / β_h) * Metric.infDist u (V_h : Set V) +
          (‖b‖ / α_h) * Metric.infDist p (Q_h : Set Q) ∧
      ‖p - p_h‖ ≤
        (‖a‖ / β_h) * ‖u - u_h‖ +
          (1 + ‖b‖ / β_h) * Metric.infDist p (Q_h : Set Q) := by
  have hα : 0 < α_h := ha_h.pos
  have hβ : 0 < β_h := hb_h.pos
  have ha_ker : ∀ z_h ∈ b.discreteConstraintKer V_h Q_h, α_h * ‖(z_h : V)‖ ^ 2 ≤ a z_h z_h := by
    intro z_h hz_h
    rw [ContinuousLinearMap.discreteConstraintKer_def] at hz_h
    exact ha_h.coercive_on_ker hz_h
  constructor
  · refine le_mul_infDist_add (by positivity) (by positivity) u V_h p Q_h fun v_h hv_h q_h hq_h ↦ ?_
    exact ContinuousLinearMap.mixed_primal_error_le
      hsol.primal_eq hsol.constraint_eq hu_h_mem hp_h_mem hu_h_eq hb_h_eq hα ha_ker
      (discreteInfSup_iff_satisfiesInfSupWith.mp hb_h) hv_h hq_h
  · have hsub : ‖p - p_h‖ - (‖a‖ / β_h) * ‖u - u_h‖ ≤
        (1 + ‖b‖ / β_h) * Metric.infDist p (Q_h : Set Q) := by
      have hC : 0 < 1 + ‖b‖ / β_h := by positivity
      rw [← div_le_iff₀' hC, Metric.le_infDist ⟨0, Q_h.zero_mem⟩]
      intro q_h hq_h
      rw [div_le_iff₀' hC, dist_eq_norm]
      linarith [ContinuousLinearMap.mixed_multiplier_error_le
        hsol.primal_eq hp_h_mem hu_h_eq (discreteInfSup_iff_satisfiesInfSupWith.mp hb_h) hq_h]
    linarith

/-- Pure best-approximation right-hand side for the multiplier error `‖p - p_h‖`, obtained by
substituting the primal error bound into the multiplier bound of `babuska_brezzi_mixed_error`. -/
theorem babuska_brezzi_mixed_error_decoupled_rhs {a : V →L[ℝ] V →L[ℝ] ℝ} {b : V →L[ℝ] Q →L[ℝ] ℝ}
    {V_h : Submodule ℝ V} [CompleteSpace V_h] {Q_h : Submodule ℝ Q} [CompleteSpace Q_h]
    {f : StrongDual ℝ V} {g : StrongDual ℝ Q} {u u_h : V} {p p_h : Q} {α_h β_h : ℝ}
    (hsol : IsSaddlePointSolution a b f g u p)
    (hu_h_mem : u_h ∈ V_h) (hp_h_mem : p_h ∈ Q_h)
    (hu_h_eq : ∀ v_h ∈ V_h, a u_h v_h + b v_h p_h = f v_h)
    (hb_h_eq : ∀ q_h ∈ Q_h, b u_h q_h = g q_h)
    (ha_h : KernelCoercive (a.bilinearComp V_h.subtypeL V_h.subtypeL)
      (b.bilinearComp V_h.subtypeL Q_h.subtypeL) α_h)
    (hb_h : DiscreteInfSup b V_h Q_h β_h) :
    ‖p - p_h‖ ≤
      (‖a‖ / β_h) * (1 + ‖a‖ / α_h) * (1 + ‖b‖ / β_h) * Metric.infDist u (V_h : Set V) +
        (1 + ‖b‖ / β_h + (‖a‖ * ‖b‖) / (α_h * β_h)) * Metric.infDist p (Q_h : Set Q) := by
  obtain ⟨hu_err, hp_err⟩ :=
    babuska_brezzi_mixed_error hsol hu_h_mem hp_h_mem hu_h_eq hb_h_eq ha_h hb_h
  have hβ : 0 < β_h := hb_h.pos
  calc ‖p - p_h‖
      ≤ (‖a‖ / β_h) * ‖u - u_h‖ + (1 + ‖b‖ / β_h) * Metric.infDist p (Q_h : Set Q) := hp_err
    _ ≤ (‖a‖ / β_h) *
          ((1 + ‖a‖ / α_h) * (1 + ‖b‖ / β_h) * Metric.infDist u (V_h : Set V) +
            (‖b‖ / α_h) * Metric.infDist p (Q_h : Set Q)) +
          (1 + ‖b‖ / β_h) * Metric.infDist p (Q_h : Set Q) := by
        gcongr
    _ = (‖a‖ / β_h) * (1 + ‖a‖ / α_h) * (1 + ‖b‖ / β_h) * Metric.infDist u (V_h : Set V) +
          (1 + ‖b‖ / β_h + (‖a‖ * ‖b‖) / (α_h * β_h)) * Metric.infDist p (Q_h : Set Q) := by
        ring

/-- **Kernel-conforming pressure-robust primal error bound**: when the discrete constraint kernel
is contained in the continuous constraint kernel (`Z_h ⊆ b.ker`), the primal error decouples from
the multiplier approximation error:
`‖u - u_h‖ ≤ (1 + ‖a‖ / α_h) * (1 + ‖b‖ / β_h) * Metric.infDist u V_h`. -/
theorem babuska_brezzi_primal_error_kernel_conforming {a : V →L[ℝ] V →L[ℝ] ℝ}
    {b : V →L[ℝ] Q →L[ℝ] ℝ}
    {V_h : Submodule ℝ V} [CompleteSpace V_h] {Q_h : Submodule ℝ Q} [CompleteSpace Q_h]
    {f : StrongDual ℝ V} {g : StrongDual ℝ Q} {u u_h : V} {p p_h : Q} {α_h β_h : ℝ}
    (hsol : IsSaddlePointSolution a b f g u p)
    (hu_h_mem : u_h ∈ V_h) (hp_h_mem : p_h ∈ Q_h)
    (hu_h_eq : ∀ v_h ∈ V_h, a u_h v_h + b v_h p_h = f v_h)
    (hb_h_eq : ∀ q_h ∈ Q_h, b u_h q_h = g q_h)
    (ha_h : KernelCoercive (a.bilinearComp V_h.subtypeL V_h.subtypeL)
      (b.bilinearComp V_h.subtypeL Q_h.subtypeL) α_h)
    (hb_h : DiscreteInfSup b V_h Q_h β_h)
    (hconf : ∀ z_h ∈ b.discreteConstraintKer V_h Q_h, (z_h : V) ∈ b.ker) :
    ‖u - u_h‖ ≤
      (1 + ‖a‖ / α_h) * (1 + ‖b‖ / β_h) * Metric.infDist u (V_h : Set V) := by
  have hα : 0 < α_h := ha_h.pos
  have hβ : 0 < β_h := hb_h.pos
  have hC : 0 < (1 + ‖a‖ / α_h) * (1 + ‖b‖ / β_h) := by positivity
  rw [← div_le_iff₀' hC, Metric.le_infDist ⟨0, V_h.zero_mem⟩]
  intro v_h hv_h
  rw [div_le_iff₀' hC, dist_eq_norm]
  refine ContinuousLinearMap.mixed_primal_error_le_of_kernel_conforming
    hsol.primal_eq hsol.constraint_eq hu_h_mem hp_h_mem hu_h_eq hb_h_eq hα
    (fun z_h hz_h ↦ ?_) (discreteInfSup_iff_satisfiesInfSupWith.mp hb_h) hconf hv_h
  rw [ContinuousLinearMap.discreteConstraintKer_def] at hz_h
  exact ha_h.coercive_on_ker hz_h

end MixedError

/-! ### 4. Fortin's Criterion for Discrete Inf–Sup Stability -/

section FortinCriterion

variable {V Q : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup Q] [NormedSpace ℝ Q]

/-- **Fortin's Criterion (explicit continuity-bound form)**: works for any (not necessarily linear)
Fortin map `Pi_h : V → V_h` satisfying `‖(Pi_h v : V)‖ ≤ C_F * ‖v‖` (`C_F > 0`) and
`b (v - Pi_h v) q_h = 0`, yielding `DiscreteInfSup b V_h Q_h (β / C_F)`. -/
theorem fortin_operator_implies_discreteInfSup_of_bound {b : V →L[ℝ] Q →L[ℝ] ℝ}
    {V_h : Submodule ℝ V} {Q_h : Submodule ℝ Q} {β C_F : ℝ}
    (hb : DiscreteInfSup b ⊤ ⊤ β) (Pi_h : V → V_h) (hC_F : 0 < C_F)
    (hPi_bound : ∀ v : V, ‖(Pi_h v : V)‖ ≤ C_F * ‖v‖)
    (hPi_orth : ∀ v : V, ∀ q_h ∈ Q_h, b (v - (Pi_h v : V)) q_h = 0) :
    DiscreteInfSup b V_h Q_h (β / C_F) := by
  have hfort := ContinuousLinearMap.satisfiesInfSupWith_bilinearComp_of_fortin
    (B := b.flip) (discreteInfSup_top_iff.mp hb) Q_h V_h (fun v ↦ (Pi_h v : V))
    (fun v ↦ (Pi_h v).2) hC_F
    (fun q_h hq_h v ↦ by
      have h0 := hPi_orth v q_h hq_h
      rw [map_sub, sub_apply, sub_eq_zero] at h0
      exact h0.symm)
    hPi_bound
  have hflip_eq :
      (b.bilinearComp V_h.subtypeL Q_h.subtypeL).flip =
        b.flip.bilinearComp Q_h.subtypeL V_h.subtypeL := by
    ext q_h v_h
    rfl
  rw [discreteInfSup_iff_satisfiesInfSupWith, hflip_eq]
  exact hfort

/-- **Fortin's Criterion (explicit operator-norm form)**: if `b : V →L[ℝ] Q →L[ℝ] ℝ` satisfies the
continuous LBB inf–sup condition with constant `β > 0` and `Pi_h : V →L[ℝ] V_h` is a nonzero
continuous linear Fortin operator satisfying `b (v - Pi_h v) q_h = 0` for all `v : V` and
`q_h ∈ Q_h`, then `(V_h, Q_h)` satisfies the discrete inf–sup condition with constant
`β_h = β / ‖Pi_h‖`. -/
theorem fortin_operator_implies_discreteInfSup {b : V →L[ℝ] Q →L[ℝ] ℝ}
    {V_h : Submodule ℝ V} {Q_h : Submodule ℝ Q} {β : ℝ}
    (hb : DiscreteInfSup b ⊤ ⊤ β) (Pi_h : V →L[ℝ] V_h) (hPi_ne : Pi_h ≠ 0)
    (hPi_orth : ∀ v : V, ∀ q_h ∈ Q_h, b (v - (Pi_h v : V)) q_h = 0) :
    DiscreteInfSup b V_h Q_h (β / ‖Pi_h‖) :=
  fortin_operator_implies_discreteInfSup_of_bound hb (fun v ↦ Pi_h v) (norm_pos_iff.mpr hPi_ne)
    (fun v ↦ Pi_h.le_opNorm v) hPi_orth

end FortinCriterion

section FortinConverse

/-- **Hilbert-space converse of Fortin's criterion**: if `(V_h, Q_h)` are complete subspaces of
real inner product spaces `(V, Q)` satisfying `DiscreteInfSup b V_h Q_h β_h`, then there exists a
bounded linear Fortin operator `Pi_h : V →L[ℝ] V_h` with `‖Pi_h‖ ≤ ‖b‖ / β_h` and
`b (v - Pi_h v) q_h = 0` for all `v : V` and `q_h ∈ Q_h`. -/
theorem exists_fortin_operator_of_discreteInfSup
    {V Q : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup Q] [InnerProductSpace ℝ Q]
    {b : V →L[ℝ] Q →L[ℝ] ℝ}
    (V_h : Submodule ℝ V) [CompleteSpace V_h]
    (Q_h : Submodule ℝ Q) [CompleteSpace Q_h]
    {β_h : ℝ} (hb_h : DiscreteInfSup b V_h Q_h β_h) :
    ∃ Pi_h : V →L[ℝ] V_h,
      ‖Pi_h‖ ≤ ‖b‖ / β_h ∧
      ∀ v : V, ∀ q_h ∈ Q_h, b (v - (Pi_h v : V)) q_h = 0 := by
  -- Step 1: Build the inner-product saddle-point right inverse `solv : Q_h' → V_h`.
  let b_h : V_h →L[ℝ] Q_h →L[ℝ] ℝ := b.bilinearComp V_h.subtypeL Q_h.subtypeL
  have hb_h' : b_h.flip.SatisfiesInfSupWith β_h := discreteInfSup_iff_satisfiesInfSupWith.mp hb_h
  let a_id : V_h →L[ℝ] V_h →L[ℝ] ℝ :=
    (InnerProductSpace.toDual ℝ V_h).toContinuousLinearEquiv.toContinuousLinearMap
  have ha_id_apply : ∀ u v : V_h, a_id u v = ⟪u, v⟫_ℝ := fun _ _ ↦ rfl
  have ha_id : ∀ v ∈ b_h.ker, 1 * ‖v‖ ^ 2 ≤ a_id v v := fun v _ ↦ by
    rw [ha_id_apply, real_inner_self_eq_norm_sq, one_mul]
  let restrictB : V →L[ℝ] StrongDual ℝ Q_h :=
    b.bilinearComp (ContinuousLinearMap.id ℝ V) Q_h.subtypeL
  let solv : StrongDual ℝ Q_h → V_h := fun g ↦
    ContinuousLinearMap.brezziPrimal a_id b_h one_pos ha_id hb_h' 0 g
  have hsolv_eq : ∀ g : StrongDual ℝ Q_h, ∀ q_h : Q_h, b_h (solv g) q_h = g q_h :=
    fun g q_h ↦ ContinuousLinearMap.brezziConstraint_eq a_id b_h one_pos ha_id hb_h' 0 g q_h
  -- Step 2: Linearity of `solv` follows from uniqueness of the saddle-point solution.
  have hsolv_add : ∀ g₁ g₂ : StrongDual ℝ Q_h, solv (g₁ + g₂) = solv g₁ + solv g₂ := by
    intro g₁ g₂
    have hp₁ := ContinuousLinearMap.brezziPrimal_eq a_id b_h one_pos ha_id hb_h' 0 g₁
    have hp₂ := ContinuousLinearMap.brezziPrimal_eq a_id b_h one_pos ha_id hb_h' 0 g₂
    let p₁ := ContinuousLinearMap.brezziMultiplier a_id b_h one_pos ha_id hb_h' 0 g₁
    let p₂ := ContinuousLinearMap.brezziMultiplier a_id b_h one_pos ha_id hb_h' 0 g₂
    have heq := ContinuousLinearMap.eq_brezziSolution (a := a_id) (b := b_h)
      one_pos ha_id hb_h' (f := 0) (g := g₁ + g₂) (up := (solv g₁ + solv g₂, p₁ + p₂))
      (fun v ↦ by
        simp only [map_add, add_apply]
        have hprimal₁ := hp₁ v
        have hprimal₂ := hp₂ v
        simp only [zero_apply] at hprimal₁ hprimal₂ ⊢
        linarith)
      (fun q ↦ by
        simp only [map_add, add_apply, hsolv_eq g₁ q, hsolv_eq g₂ q])
    have hfst := (congrArg Prod.fst heq).symm
    change ContinuousLinearMap.brezziPrimal a_id b_h one_pos ha_id hb_h' 0 (g₁ + g₂) = _
    rw [ContinuousLinearMap.brezziPrimal_def]
    exact hfst
  have hsolv_smul : ∀ (c : ℝ) (g : StrongDual ℝ Q_h), solv (c • g) = c • solv g := by
    intro c g
    have hp := ContinuousLinearMap.brezziPrimal_eq a_id b_h one_pos ha_id hb_h' 0 g
    let p := ContinuousLinearMap.brezziMultiplier a_id b_h one_pos ha_id hb_h' 0 g
    have heq := ContinuousLinearMap.eq_brezziSolution (a := a_id) (b := b_h)
      one_pos ha_id hb_h' (f := 0) (g := c • g) (up := (c • solv g, c • p))
      (fun v ↦ by
        simp only [map_smul, smul_apply, smul_eq_mul]
        have hprimal := hp v
        simp only [zero_apply] at hprimal ⊢
        change c * a_id (solv g) v + c * b_h v p = 0
        have hprimal' : a_id (solv g) v + b_h v p = 0 := hprimal
        calc c * a_id (solv g) v + c * b_h v p
            = c * (a_id (solv g) v + b_h v p) := by ring
          _ = 0 := by rw [hprimal', mul_zero])
      (fun q ↦ by
        simp only [map_smul, smul_apply, smul_eq_mul, hsolv_eq g q])
    have hfst := (congrArg Prod.fst heq).symm
    change ContinuousLinearMap.brezziPrimal a_id b_h one_pos ha_id hb_h' 0 (c • g) = _
    rw [ContinuousLinearMap.brezziPrimal_def]
    exact hfst
  -- Step 3: Sharp `β_h⁻¹` norm bound for `solv` via testing with `solv g` and LBB on `p`.
  have hsolv_norm : ∀ g : StrongDual ℝ Q_h, ‖solv g‖ ≤ β_h⁻¹ * ‖g‖ := by
    intro g
    have hp := ContinuousLinearMap.brezziPrimal_eq a_id b_h one_pos ha_id hb_h' 0 g
    let p := ContinuousLinearMap.brezziMultiplier a_id b_h one_pos ha_id hb_h' 0 g
    have hnorm_eq : ‖solv g‖ ^ 2 = -(b_h (solv g) p) := by
      have htest := hp (solv g)
      simp only [zero_apply] at htest
      have ha_self : a_id (solv g) (solv g) = ‖solv g‖ ^ 2 := by
        rw [ha_id_apply, real_inner_self_eq_norm_sq]
      linarith
    have hp_bound : β_h * ‖p‖ ≤ ‖solv g‖ := by
      have hbf : ‖b_h.flip p‖ ≤ ‖solv g‖ := by
        refine (b_h.flip p).opNorm_le_bound (norm_nonneg _) fun w ↦ ?_
        have htest := hp w
        simp only [zero_apply] at htest
        have hbw : b_h.flip p w = -(a_id (solv g) w) := by
          change b_h w p = -(a_id (solv g) w)
          linarith
        rw [hbw, norm_neg, ha_id_apply, Real.norm_eq_abs]
        exact abs_real_inner_le_norm (solv g) w
      exact (hb_h'.mul_norm_le p).trans hbf
    rcases eq_or_lt_of_le (norm_nonneg (solv g)) with h0 | hpos
    · rw [← h0]
      exact mul_nonneg (inv_nonneg.mpr hb_h.pos.le) (norm_nonneg g)
    · have hsq : ‖solv g‖ ^ 2 ≤ ‖g‖ * ‖p‖ := by
        calc ‖solv g‖ ^ 2 = -(b_h (solv g) p) := hnorm_eq
          _ = -(g p) := by rw [hsolv_eq g p]
          _ ≤ |g p| := neg_le_abs _
          _ ≤ ‖g‖ * ‖p‖ := by simpa only [Real.norm_eq_abs] using g.le_opNorm p
      have hmul : β_h * ‖solv g‖ ^ 2 ≤ ‖g‖ * ‖solv g‖ := by
        calc β_h * ‖solv g‖ ^ 2 ≤ β_h * (‖g‖ * ‖p‖) :=
              mul_le_mul_of_nonneg_left hsq hb_h.pos.le
          _ = ‖g‖ * (β_h * ‖p‖) := by ring
          _ ≤ ‖g‖ * ‖solv g‖ := mul_le_mul_of_nonneg_left hp_bound (norm_nonneg g)
      have hlin : β_h * ‖solv g‖ ≤ ‖g‖ := by
        refine le_of_mul_le_mul_right ?_ hpos
        simpa [sq, mul_assoc] using hmul
      rw [inv_mul_eq_div, le_div_iff₀' hb_h.pos]
      exact hlin
  -- Step 4: Compose the continuous right inverse `R` with `restrictB` to obtain `Pi_h`.
  let R_lin : StrongDual ℝ Q_h →ₗ[ℝ] V_h :=
    { toFun := solv, map_add' := hsolv_add, map_smul' := hsolv_smul }
  let R : StrongDual ℝ Q_h →L[ℝ] V_h :=
    R_lin.mkContinuous β_h⁻¹ hsolv_norm
  let Pi_h : V →L[ℝ] V_h := R.comp restrictB
  refine ⟨Pi_h, ?_, ?_⟩
  · refine Pi_h.opNorm_le_bound (div_nonneg (norm_nonneg b) hb_h.pos.le) fun v ↦ ?_
    have hrestrict : ‖restrictB v‖ ≤ ‖b‖ * ‖v‖ := by
      refine (restrictB v).opNorm_le_bound (mul_nonneg (norm_nonneg b) (norm_nonneg v))
        fun q_h ↦ ?_
      change ‖b v q_h.1‖ ≤ ‖b‖ * ‖v‖ * ‖q_h‖
      rw [← Submodule.norm_coe]
      exact b.le_opNorm₂ v q_h.1
    calc ‖Pi_h v‖ = ‖solv (restrictB v)‖ := rfl
      _ ≤ β_h⁻¹ * ‖restrictB v‖ := hsolv_norm (restrictB v)
      _ ≤ β_h⁻¹ * (‖b‖ * ‖v‖) :=
          mul_le_mul_of_nonneg_left hrestrict (inv_nonneg.mpr hb_h.pos.le)
      _ = ‖b‖ / β_h * ‖v‖ := by rw [div_eq_mul_inv]; ring
  · intro v q_h hq_h
    have heq : b (Pi_h v : V) q_h = b v q_h := hsolv_eq (restrictB v) ⟨q_h, hq_h⟩
    rw [map_sub, sub_apply, heq, sub_self]

end FortinConverse

/-! ### 5. Private Stokes-Type Non-Vacuity and Hypothesis-Sharpness Witnesses -/

section StokesWitness

private def stokesVelocityForm :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ :=
  (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 3))).toContinuousLinearMap

private lemma stokesVelocityForm_apply (u v : EuclideanSpace ℝ (Fin 3)) :
    stokesVelocityForm u v = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
  change ⟪u, v⟫_ℝ = _
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
  simp only [star_trivial]
  ring

private def stokesDivForm :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ →L[ℝ] ℝ :=
  (-(EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3) +
    EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3))).smulRight (ContinuousLinearMap.id ℝ ℝ)

private lemma stokesDivForm_apply (v : EuclideanSpace ℝ (Fin 3)) (q : ℝ) :
    stokesDivForm v q = -(v 0 + v 1) * q := by
  simp [stokesDivForm, mul_comm]

private def stokesDiscreteVelocity : Submodule ℝ (EuclideanSpace ℝ (Fin 3)) :=
  LinearMap.ker (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).toLinearMap

private lemma mem_stokesDiscreteVelocity_iff {v : EuclideanSpace ℝ (Fin 3)} :
    v ∈ stokesDiscreteVelocity ↔ v 1 = 0 :=
  Iff.rfl

private def stokesFortinProjector :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] stokesDiscreteVelocity :=
  ContinuousLinearMap.codRestrict
    (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3) +
      EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).smulRight
        (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))) +
      (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).smulRight
        (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)))
    stokesDiscreteVelocity
    (fun v ↦ by
      rw [mem_stokesDiscreteVelocity_iff]
      simp)

private lemma stokesFortinProjector_apply (v : EuclideanSpace ℝ (Fin 3)) :
    (stokesFortinProjector v : EuclideanSpace ℝ (Fin 3)) =
      (v 0 + v 1) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
        v 2 • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) := by
  simp [stokesFortinProjector]

private theorem stokes_witness_continuous_and_fortin :
    KernelCoercive stokesVelocityForm stokesDivForm 1 ∧
      DiscreteInfSup stokesDivForm ⊤ ⊤ (Real.sqrt 2) ∧
      (∀ v_h : stokesDiscreteVelocity, stokesFortinProjector v_h.1 = v_h) ∧
      (∀ v : EuclideanSpace ℝ (Fin 3), ∀ q : ℝ,
        stokesDivForm (v - (stokesFortinProjector v : EuclideanSpace ℝ (Fin 3))) q = 0) ∧
      ‖stokesFortinProjector‖ = Real.sqrt 2 ∧
      DiscreteInfSup stokesDivForm stokesDiscreteVelocity ⊤ 1 := by
  have hker : KernelCoercive stokesVelocityForm stokesDivForm 1 :=
    KernelCoercive.of_global stokesDivForm one_pos fun v ↦ by
      change 1 * ‖v‖ ^ 2 ≤ ⟪v, v⟫_ℝ
      rw [real_inner_self_eq_norm_sq, one_mul]
  have hcont_lbb : DiscreteInfSup stokesDivForm ⊤ ⊤ (Real.sqrt 2) := by
    rw [discreteInfSup_top_iff, ContinuousLinearMap.satisfiesInfSupWith_iff]
    refine ⟨Real.sqrt_pos.mpr two_pos, fun q ↦ ?_⟩
    let w : EuclideanSpace ℝ (Fin 3) :=
      -(EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) - EuclideanSpace.single (1 : Fin 3) (1 : ℝ)
    have hw_sq : ‖w‖ ^ 2 = 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
      simp [w]
      norm_num
    have hw_norm : ‖w‖ = Real.sqrt 2 := by
      rw [← Real.sqrt_sq (norm_nonneg w), hw_sq]
    have hval : stokesDivForm w q = 2 * q := by
      have hw0 : w 0 = -1 := by simp [w]
      have hw1 : w 1 = -1 := by simp [w]
      rw [stokesDivForm_apply, hw0, hw1]
      ring
    have hle := (stokesDivForm.flip q).le_opNorm w
    change ‖stokesDivForm w q‖ ≤ ‖stokesDivForm.flip q‖ * ‖w‖ at hle
    rw [hval, hw_norm, norm_mul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at hle
    have hsqrt_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
    have h2eq : (2 : ℝ) = Real.sqrt 2 * Real.sqrt 2 := (Real.mul_self_sqrt two_pos.le).symm
    have hmul : (Real.sqrt 2 * ‖q‖) * Real.sqrt 2 ≤ ‖stokesDivForm.flip q‖ * Real.sqrt 2 := by
      calc (Real.sqrt 2 * ‖q‖) * Real.sqrt 2 = (Real.sqrt 2 * Real.sqrt 2) * ‖q‖ := by ring
        _ = 2 * ‖q‖ := by rw [← h2eq]
        _ ≤ ‖stokesDivForm.flip q‖ * Real.sqrt 2 := hle
    exact le_of_mul_le_mul_right hmul hsqrt_pos
  have hproj : ∀ v_h : stokesDiscreteVelocity, stokesFortinProjector v_h.1 = v_h := by
    intro v_h
    apply Subtype.ext
    ext i
    rw [stokesFortinProjector_apply]
    have hv1 : v_h.1 1 = 0 := mem_stokesDiscreteVelocity_iff.mp v_h.2
    fin_cases i <;> simp [hv1]
  have horth : ∀ v : EuclideanSpace ℝ (Fin 3), ∀ q : ℝ,
      stokesDivForm (v - (stokesFortinProjector v : EuclideanSpace ℝ (Fin 3))) q = 0 := by
    intro v q
    rw [stokesDivForm_apply]
    simp [stokesFortinProjector_apply]
  have hnorm_Pi : ‖stokesFortinProjector‖ = Real.sqrt 2 := by
    refine le_antisymm ?_ ?_
    · refine stokesFortinProjector.opNorm_le_bound (Real.sqrt_nonneg 2) fun v ↦ ?_
      have hsq : ‖stokesFortinProjector v‖ ^ 2 ≤ (Real.sqrt 2 * ‖v‖) ^ 2 := by
        change ‖(stokesFortinProjector v : EuclideanSpace ℝ (Fin 3))‖ ^ 2 ≤ (Real.sqrt 2 * ‖v‖) ^ 2
        rw [stokesFortinProjector_apply, mul_pow, Real.sq_sqrt two_pos.le,
          EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
          Fin.sum_univ_three, Fin.sum_univ_three]
        simp
        nlinarith [sq_nonneg (v 0 - v 1), sq_nonneg (v 2)]
      exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp hsq
    · let w : EuclideanSpace ℝ (Fin 3) :=
        EuclideanSpace.single (0 : Fin 3) (1 : ℝ) + EuclideanSpace.single (1 : Fin 3) (1 : ℝ)
      have hw_sq : ‖w‖ ^ 2 = 2 := by
        rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
        simp [w]
        norm_num
      have hw_norm : ‖w‖ = Real.sqrt 2 := by
        rw [← Real.sqrt_sq (norm_nonneg w), hw_sq]
      have hPiw_sq : ‖stokesFortinProjector w‖ ^ 2 = 4 := by
        change ‖(stokesFortinProjector w : EuclideanSpace ℝ (Fin 3))‖ ^ 2 = 4
        rw [stokesFortinProjector_apply, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
        simp [w]
        norm_num
      have hPiw_norm : ‖stokesFortinProjector w‖ = 2 := by
        rw [← Real.sqrt_sq (norm_nonneg _), hPiw_sq,
          show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      have hle := stokesFortinProjector.le_opNorm w
      rw [hPiw_norm, hw_norm] at hle
      have hsqrt_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
      have h2eq : (2 : ℝ) = Real.sqrt 2 * Real.sqrt 2 := (Real.mul_self_sqrt two_pos.le).symm
      exact le_of_mul_le_mul_right (by linarith) hsqrt_pos
  have hPi_ne : stokesFortinProjector ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hnorm_Pi
    linarith [Real.sqrt_pos.mpr two_pos]
  have hdisc_raw := fortin_operator_implies_discreteInfSup
    (Q_h := ⊤) hcont_lbb stokesFortinProjector hPi_ne (fun v q _ ↦ horth v q)
  rw [hnorm_Pi, div_self (Real.sqrt_pos.mpr two_pos).ne'] at hdisc_raw
  exact ⟨hker, hcont_lbb, hproj, horth, hnorm_Pi, hdisc_raw⟩

private theorem stokes_witness_exact_and_discrete_solutions :
    let f : StrongDual ℝ (EuclideanSpace ℝ (Fin 3)) :=
      EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3) +
        (2 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)
    let g : StrongDual ℝ ℝ := 0
    ∃ (u u_h : EuclideanSpace ℝ (Fin 3)) (p p_h : ℝ),
      IsSaddlePointSolution stokesVelocityForm stokesDivForm f g u p ∧
      u_h ∈ stokesDiscreteVelocity ∧
      (∀ v_h ∈ stokesDiscreteVelocity,
        stokesVelocityForm u_h v_h + stokesDivForm v_h p_h = f v_h) ∧
      (∀ q : ℝ, stokesDivForm u_h q = g q) ∧
      0 < ‖u - u_h‖ ∧ 0 < ‖p - p_h‖ := by
  intro f g
  let u : EuclideanSpace ℝ (Fin 3) :=
    (1 / 2 : ℝ) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) -
      (1 / 2 : ℝ) • EuclideanSpace.single (1 : Fin 3) (1 : ℝ) +
      (2 : ℝ) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)
  let u_h : EuclideanSpace ℝ (Fin 3) :=
    (2 : ℝ) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)
  let p : ℝ := -(1 / 2 : ℝ)
  let p_h : ℝ := -1
  have hu0 : u 0 = 1 / 2 := by simp [u]
  have hu1 : u 1 = -(1 / 2) := by simp [u]
  have hu2 : u 2 = 2 := by simp [u]
  have huh0 : u_h 0 = 0 := by simp [u_h]
  have huh1 : u_h 1 = 0 := by simp [u_h]
  have huh2 : u_h 2 = 2 := by simp [u_h]
  refine ⟨u, u_h, p, p_h, ⟨?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro v
    rw [stokesVelocityForm_apply, stokesDivForm_apply, hu0, hu1, hu2]
    change (1 / 2 : ℝ) * v 0 + -(1 / 2 : ℝ) * v 1 + 2 * v 2 + -(v 0 + v 1) * (-(1 / 2 : ℝ)) =
      v 0 + 2 * v 2
    ring
  · intro q
    rw [stokesDivForm_apply, hu0, hu1]
    simp [g]
  · rw [mem_stokesDiscreteVelocity_iff]
    exact huh1
  · intro v_h hv_h
    have hv1 : v_h 1 = 0 := mem_stokesDiscreteVelocity_iff.mp hv_h
    rw [stokesVelocityForm_apply, stokesDivForm_apply, huh0, huh1, huh2, hv1]
    change 0 * v_h 0 + 0 * 0 + 2 * v_h 2 + -(v_h 0 + 0) * (-1 : ℝ) = v_h 0 + 2 * v_h 2
    ring
  · intro q
    rw [stokesDivForm_apply, huh0, huh1]
    simp [g]
  · have hne : u - u_h ≠ 0 := by
      intro h0
      have hcoord := congrFun (congrArg WithLp.ofLp h0) (0 : Fin 3)
      simp [u, u_h] at hcoord
    exact norm_pos_iff.mpr hne
  · rw [Real.norm_eq_abs]
    simp only [p, p_h]
    norm_num

private theorem exists_not_discreteInfSup_locking_witness :
    ∀ β : ℝ,
      ¬ DiscreteInfSup stokesDivForm
        (ℝ ∙ EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) ⊤ β := by
  intro β hβ
  have hlow := (discreteInfSup_iff.mp hβ).2 ⟨(1 : ℝ), trivial⟩
  have hzero :
      (stokesDivForm.bilinearComp
        (ℝ ∙ EuclideanSpace.single (2 : Fin 3) (1 : ℝ)).subtypeL
        (⊤ : Submodule ℝ ℝ).subtypeL).flip ⟨(1 : ℝ), trivial⟩ = 0 := by
    ext v_h
    rcases Submodule.mem_span_singleton.mp v_h.2 with ⟨c, hc⟩
    change stokesDivForm v_h.1 1 = 0
    rw [← hc, stokesDivForm_apply]
    simp
  rw [hzero, norm_zero] at hlow
  have hpos : 0 < β * ‖(1 : ℝ)‖ := by
    rw [norm_one, mul_one]
    exact hβ.pos
  linarith

private theorem exists_not_kernelCoercive_witness :
    ∀ α : ℝ,
      ¬ KernelCoercive
        (0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)
        stokesDivForm α := by
  intro α hα
  let e2 : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single (2 : Fin 3) (1 : ℝ)
  have hker : ∀ q : ℝ, stokesDivForm e2 q = 0 := fun q ↦ by
    rw [stokesDivForm_apply]
    simp [e2]
  have hle := hα.2 e2 hker
  have he2_sq : ‖e2‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    simp [e2]
  rw [he2_sq, mul_one] at hle
  simp only [zero_apply] at hle
  linarith [hα.pos]

end StokesWitness

end PaperLib.NumericalAnalysis.GalerkinFEM

end
