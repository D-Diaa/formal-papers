/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.Nonconvex.DCProgramming.Basic
public import PaperLib.Optimization.VariationalAnalysis.StrongConvexityDuality

import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.LocallyConvex.Bounded
import TauCeti.Analysis.Convex.Strong
import TauCeti.Analysis.Convex.SubgradientImage
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Difference-of-Convex Algorithm (DCA): Descent, Subsequential Convergence, and Inexact Steps

Foundational convergence theory for the Difference-of-Convex Algorithm (DCA) and its approximate
subproblem variant (Le Thi & Pham Dinh 2018; Tao & An 1997; Aragón Artacho–Fleming–Vuong 2018)
for DC programs $\inf_{x \in H} (g(x) \mathbin{\dot{-}} h(x))$ on real Hilbert and
finite-dimensional Euclidean spaces:

1. **DCA iterates and finite runs (`IsDCAStep`, `IsPrimalDualDCASequence`, `IsFiniteDCARun`,
   `dcaIter`)**:
   one-step primal-dual relation `y ∈ ∂h(x) ∧ x' ∈ ∂g⋆(y)`, infinite sequences, finite prefixes,
   and constructive selection via `dcaIter` / `dcaDualIter` under nonempty subdifferentials or
   strong convexity of `g`.
2. **Monotone and quantitative strongly-convex descent (Le Thi & Pham Dinh 2018)**:
   assuming `g` is lower semicontinuous, convex, and never `⊥`, conjugate-subgradient reciprocity
   yields `y ∈ ∂g(x')`; combining the paraboloid subgradient inequalities for `g` and `h` yields
   the quantitative decrease
   `((γ₁ + γ₂) / 2) * ‖x' - x‖ ^ 2 ≤ (erealDcObj g h x).toReal - (erealDcObj g h x').toReal`
   and the `EReal` bound
   `erealDcObj g h x' + (((γ₁ + γ₂) / 2) * ‖x' - x‖ ^ 2 : ℝ) ≤ erealDcObj g h x`,
   together with unconditional objective antitonicity (`erealDcObj_le_of_isDCAStep`,
   `antitone_erealDcObj_of_isPrimalDualDCASequence`), finite-step objective finiteness for all
   `k ≥ 1`, and convergence of the objective sequence
   (`tendsto_erealDcObj_of_isPrimalDualDCASequence`) when bounded below.
3. **Subsequential convergence to DC critical points (Le Thi & Pham Dinh 2018)**:
   in any complete Hilbert space, strong convergence along a subsequence of both primal and dual
   iterates (`x (φ n) → x*`, `y (φ n) → y*`) with `0 < γ₁ + γ₂` yields `y* ∈ ∂g(x*) ∩ ∂h(x*)`
   and hence `IsDCCritical g h x*` via maximal monotonicity of `∂g` and `∂h`
   (`isDCCritical_of_tendsto_isPrimalDualDCASequence`). In finite dimensions with `h : H → ℝ`
   convex, local boundedness of `∂h` (`isBounded_subdifferential_image_of_convexOn`) extracts
   convergent dual subsequences from bounded primal trajectories
   (`isDCCritical_of_bounded_isPrimalDualDCASequence`,
   `tendsto_erealDcObj_eq_of_bounded_isPrimalDualDCASequence`).
4. **Approximate DCA subproblem steps (`IsDCA2Step`)**:
   `ε`-approximate subproblem minimization `g x' - ⟨y, x'⟩ ≤ inf_z (g z - ⟨y, z⟩) + ε`, exact
   equivalence with `IsDCAStep` at `ε = 0` when `g ∈ Γ₀(H)` (`isDCA2Step_zero_iff_isDCAStep`),
   `ε`-Fenchel–Young subgradient bounds (`IsDCA2Step.add_fenchelConjugate_le`), and `ε`-descent
   bounds (`erealDcObj_le_add_of_isDCA2Step`).
5. **Sharpness and internal trajectory witnesses**:
   a 1D convex non-lsc counterexample (`exists_erealDcObj_lt_of_not_lsc_isDCAStep`) demonstrating
   strict objective increase when lower semicontinuity of `g` is omitted, together with an internal
   2D nonsmooth strongly convex trajectory witness exhibiting strict geometric descent to `(1, 0)`.

In `namespace PaperLib.Optimization`:

## Main definitions

- **Primal–dual DCA steps and sequences**: `PaperLib.Optimization.IsDCAStep`,
  `PaperLib.Optimization.IsPrimalDualDCASequence`, `PaperLib.Optimization.IsFiniteDCARun`,
  `PaperLib.Optimization.dcaStepY`, `PaperLib.Optimization.dcaStepX`,
  `PaperLib.Optimization.dcaIter`, `PaperLib.Optimization.dcaDualIter`.
- **Inexact $\varepsilon$-approximate subproblem steps**: `PaperLib.Optimization.IsDCA2Step`.

## Main results

- **Primal–dual DCA steps and sequences**: `PaperLib.Optimization.isDCAStep_def`,
  `PaperLib.Optimization.isDCAStep_iff`, `PaperLib.Optimization.isPrimalDualDCASequence_def`,
  `PaperLib.Optimization.isPrimalDualDCASequence_iff`, `PaperLib.Optimization.isFiniteDCARun_def`,
  `PaperLib.Optimization.isFiniteDCARun_iff`,
  `PaperLib.Optimization.isPrimalDualDCASequence_iff_forall_isFiniteDCARun`,
  `PaperLib.Optimization.isPrimalDualDCASequence_dcaIter`,
  `PaperLib.Optimization.exists_isPrimalDualDCASequence`,
  `PaperLib.Optimization.exists_isPrimalDualDCASequence_of_isStronglyConvexWith`,
  `PaperLib.Optimization.exists_isPrimalDualDCASequence_of_finiteDimensional`.
- **Descent & quantitative decrease**:
  `PaperLib.Optimization.IsStronglyConvexWith.mem_subdifferential_fenchelConjugate_toReal`,
  `PaperLib.Optimization.strongly_convex_dca_descent_step`,
  `PaperLib.Optimization.strongly_convex_dca_descent_step_toReal`,
  `PaperLib.Optimization.erealDcObj_le_of_isDCAStep`,
  `PaperLib.Optimization.antitone_erealDcObj_of_isPrimalDualDCASequence`,
  `PaperLib.Optimization.erealDcObj_succ_ne_top_and_ne_bot_of_isPrimalDualDCASequence`,
  `PaperLib.Optimization.tendsto_erealDcObj_of_isPrimalDualDCASequence`,
  `PaperLib.Optimization.summable_norm_sq_diff_of_isPrimalDualDCASequence`,
  `PaperLib.Optimization.tendsto_norm_succ_sub_zero_of_isPrimalDualDCASequence`.
- **Subsequential convergence**:
  `PaperLib.Optimization.mem_subdifferential_inter_of_tendsto_isPrimalDualDCASequence`,
  `PaperLib.Optimization.isDCCritical_of_tendsto_isPrimalDualDCASequence`,
  `PaperLib.Optimization.isBounded_subdifferential_image_of_convexOn`,
  `PaperLib.Optimization.isDCCritical_of_bounded_isPrimalDualDCASequence`,
  `PaperLib.Optimization.isDCCritical_of_bounded_isPrimalDualDCASequence_of_nonneg`,
  `PaperLib.Optimization.exists_tendsto_and_isDCCritical_of_bounded_isPrimalDualDCASequence`,
  `PaperLib.Optimization.tendsto_erealDcObj_eq_of_bounded_isPrimalDualDCASequence`.
- **Inexact $\varepsilon$-approximate subproblem steps**: `PaperLib.Optimization.isDCA2Step_def`,
  `PaperLib.Optimization.isDCA2Step_iff`, `PaperLib.Optimization.isDCA2Step_zero_iff_isDCAStep`,
  `PaperLib.Optimization.IsDCA2Step.add_fenchelConjugate_le`,
  `PaperLib.Optimization.erealDcObj_le_add_of_isDCA2Step`.
- **Sharpness witness**: `PaperLib.Optimization.exists_erealDcObj_lt_of_not_lsc_isDCAStep`.

## References

- H. A. Le Thi and T. Pham Dinh, *DC programming and DCA: thirty years of developments*,
  Mathematical Programming, 2018, DOI `10.1007/s10107-018-1235-y`.
- F. J. Aragón Artacho, R. M. T. Fleming, and P. T. Vuong, *Accelerating the DC algorithm for
  smooth functions*, Mathematical Programming, 2018 (online 2017),
  DOI `10.1007/s10107-017-1180-1`.
- H. H. Bauschke and P. L. Combettes, *Convex Analysis and Monotone Operator Theory in Hilbert
  Spaces*, Springer, Cham, 2017, DOI `10.1007/978-3-319-48311-5`.
- R. T. Rockafellar and R. J.-B. Wets, *Variational Analysis*, Springer-Verlag, Berlin, 1998,
  DOI `10.1007/978-3-642-02431-3`.
-/

public section

open Bornology Filter Metric Set Topology
open TauCeti (fenchelConjugate subdifferential)
open VariationalAnalysis (InGamma0 IsProperPotential IsStronglyConvexWith
  isStronglyConvexWith_coe_iff)
open scoped InnerProductSpace

namespace PaperLib.Optimization

/-! ### Private `EReal` Helpers -/

private lemma coe_sub_coe_eq_sub {u v : EReal} (hub : u ≠ ⊥) (hut : u ≠ ⊤)
    (hvb : v ≠ ⊥) (hvt : v ≠ ⊤) : (((u.toReal - v.toReal : ℝ) : EReal)) = u - v := by
  conv_rhs => rw [← EReal.coe_toReal hut hub, ← EReal.coe_toReal hvt hvb]
  rw [← EReal.coe_sub]

private lemma iInf_erealDcObj_ne_bot_implies_bddBelow {H : Type*} {g h : H → EReal}
    (hinf : (⨅ z : H, erealDcObj g h z) ≠ ⊥) :
    ∃ m : ℝ, ∀ z : H, (m : EReal) ≤ erealDcObj g h z := by
  induction hi : ⨅ z : H, erealDcObj g h z with
  | bot => exact absurd hi hinf
  | top => exact ⟨0, fun z ↦ le_trans le_top (hi ▸ iInf_le (erealDcObj g h) z)⟩
  | coe m => exact ⟨m, fun z ↦ hi ▸ iInf_le (erealDcObj g h) z⟩

/-! ### 1. DCA Steps, Sequences, Finite Runs, and Constructive Iteration -/

section PrimalDualDCA

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- One step of the Difference-of-Convex Algorithm (DCA):
$y \in \partial h(x)$ and $x' \in \partial g^\star(y)$. -/
@[expose] def IsDCAStep (g h : H → EReal) (x y x' : H) : Prop :=
  y ∈ subdifferential (innerₗ H) h x ∧
    x' ∈ subdifferential (innerₗ H) (fenchelConjugate (innerₗ H) g) y

/-- Definitional unfolding of `IsDCAStep`. -/
theorem isDCAStep_def (g h : H → EReal) (x y x' : H) :
    IsDCAStep g h x y x' =
      (y ∈ subdifferential (innerₗ H) h x ∧
        x' ∈ subdifferential (innerₗ H) (fenchelConjugate (innerₗ H) g) y) := rfl

/-- Logical equivalence characterizing `IsDCAStep`. -/
@[grind =] theorem isDCAStep_iff {g h : H → EReal} {x y x' : H} :
    IsDCAStep g h x y x' ↔
      y ∈ subdifferential (innerₗ H) h x ∧
        x' ∈ subdifferential (innerₗ H) (fenchelConjugate (innerₗ H) g) y := Iff.rfl

/-- Projection onto the dual step $y \in \partial h(x)$ of `IsDCAStep`. -/
theorem IsDCAStep.mem_subdifferential_h {g h : H → EReal} {x y x' : H}
    (step : IsDCAStep g h x y x') : y ∈ subdifferential (innerₗ H) h x := step.1

/-- Projection onto the primal conjugate step $x' \in \partial g^\star(y)$ of `IsDCAStep`. -/
theorem IsDCAStep.mem_subdifferential_conj_g {g h : H → EReal} {x y x' : H}
    (step : IsDCAStep g h x y x') :
    x' ∈ subdifferential (innerₗ H) (fenchelConjugate (innerₗ H) g) y := step.2

/-- A DCA step implies $h$ never takes $-\infty$. -/
theorem IsDCAStep.h_ne_bot {g h : H → EReal} {x y x' : H}
    (step : IsDCAStep g h x y x') (z : H) : h z ≠ ⊥ :=
  TauCeti.apply_ne_bot_of_mem_subdifferential (innerₗ H) step.1 z

/-- A DCA step implies $h(x) \neq +\infty$. -/
theorem IsDCAStep.h_ne_top {g h : H → EReal} {x y x' : H}
    (step : IsDCAStep g h x y x') : h x ≠ ⊤ :=
  TauCeti.ne_top_of_mem_subdifferential (innerₗ H) step.1

/-- A DCA step implies $g^\star(y) \neq -\infty$. -/
theorem IsDCAStep.fenchelConjugate_g_ne_bot {g h : H → EReal} {x y x' : H}
    (step : IsDCAStep g h x y x') : fenchelConjugate (innerₗ H) g y ≠ ⊥ :=
  TauCeti.ne_bot_of_mem_subdifferential (innerₗ H) step.2

/-- A DCA step implies $g^\star(y) \neq +\infty$. -/
theorem IsDCAStep.fenchelConjugate_g_ne_top {g h : H → EReal} {x y x' : H}
    (step : IsDCAStep g h x y x') : fenchelConjugate (innerₗ H) g y ≠ ⊤ :=
  TauCeti.ne_top_of_mem_subdifferential (innerₗ H) step.2

/-- A DCA step implies $\mathrm{dom}\,g$ is nonempty (since $g^\star(y) \neq -\infty$). -/
theorem IsDCAStep.exists_g_ne_top {g h : H → EReal} {x y x' : H}
    (step : IsDCAStep g h x y x') : ∃ z : H, g z ≠ ⊤ := by
  by_contra hnone
  push Not at hnone
  exact step.fenchelConjugate_g_ne_bot ((TauCeti.fenchelConjugate_eq_bot_iff (innerₗ H)).mpr hnone)

/-- A DCA step with $g$ convex, lower semicontinuous, and never $-\infty$ places $g$ in
$\Gamma_0(H)$. -/
theorem IsDCAStep.inGamma0_g {g h : H → EReal} {x y x' : H} (step : IsDCAStep g h x y x')
    (hg_bot : ∀ z, g z ≠ ⊥) (hg_lsc : LowerSemicontinuous g)
    (hg_conv : Convex ℝ {p : H × ℝ | g p.1 ≤ p.2}) : InGamma0 g :=
  ⟨⟨hg_bot, step.exists_g_ne_top⟩, hg_lsc, hg_conv⟩

/-- A DCA step with $g \in \Gamma_0(H)$ on a complete Hilbert space gives $y \in \partial g(x')$. -/
theorem IsDCAStep.mem_subdifferential_g [CompleteSpace H] {g h : H → EReal} {x y x' : H}
    (step : IsDCAStep g h x y x') (hg : InGamma0 g) : y ∈ subdifferential (innerₗ H) g x' :=
  hg.mem_subdifferential_fenchelConjugate_iff.mp step.2

/-- A DCA step with $g \in \Gamma_0(H)$ on a complete Hilbert space implies $g(x') \neq +\infty$. -/
theorem IsDCAStep.g_ne_top [CompleteSpace H] {g h : H → EReal} {x y x' : H}
    (step : IsDCAStep g h x y x') (hg : InGamma0 g) : g x' ≠ ⊤ :=
  TauCeti.ne_top_of_mem_subdifferential (innerₗ H) (step.mem_subdifferential_g hg)

/-- A DCA step implies $g$ never takes $-\infty$. -/
theorem IsDCAStep.g_ne_bot {g h : H → EReal} {x y x' : H}
    (step : IsDCAStep g h x y x') (z : H) : g z ≠ ⊥ := by
  intro hz
  have hle : (((innerₗ H) z y : ℝ) : EReal) - g z ≤ fenchelConjugate (innerₗ H) g y := by
    rw [TauCeti.fenchelConjugate_apply]
    exact le_sSup ⟨z, rfl⟩
  rw [hz, sub_eq_add_neg, EReal.neg_bot, EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)] at hle
  exact step.fenchelConjugate_g_ne_top (top_le_iff.mp hle)

/-- An infinite DCA sequence $(x_k, y_k)_{k \in \mathbb{N}}$ satisfies `IsDCAStep` at every index
$k \in \mathbb{N}$. -/
@[expose] def IsPrimalDualDCASequence (g h : H → EReal) (x y : ℕ → H) : Prop :=
  ∀ k : ℕ, IsDCAStep g h (x k) (y k) (x (k + 1))

/-- Definitional unfolding of `IsPrimalDualDCASequence`. -/
theorem isPrimalDualDCASequence_def (g h : H → EReal) (x y : ℕ → H) :
    IsPrimalDualDCASequence g h x y = (∀ k : ℕ, IsDCAStep g h (x k) (y k) (x (k + 1))) := rfl

/-- Logical equivalence characterizing `IsPrimalDualDCASequence`. -/
@[grind =] theorem isPrimalDualDCASequence_iff {g h : H → EReal} {x y : ℕ → H} :
    IsPrimalDualDCASequence g h x y ↔ ∀ k : ℕ, IsDCAStep g h (x k) (y k) (x (k + 1)) := Iff.rfl

/-- Extraction of step $k$ from an infinite DCA sequence. -/
theorem IsPrimalDualDCASequence.step {g h : H → EReal} {x y : ℕ → H}
    (seq : IsPrimalDualDCASequence g h x y) (k : ℕ) : IsDCAStep g h (x k) (y k) (x (k + 1)) := seq k

/-- Every DCA sequence satisfies $y_k \in \partial h(x_k)$ for all $k$. -/
theorem IsPrimalDualDCASequence.mem_subdifferential_h {g h : H → EReal} {x y : ℕ → H}
    (seq : IsPrimalDualDCASequence g h x y) (k : ℕ) : y k ∈ subdifferential (innerₗ H) h (x k) :=
  (seq k).1

/-- Every DCA sequence satisfies $x_{k+1} \in \partial g^\star(y_k)$ for all $k$. -/
theorem IsPrimalDualDCASequence.mem_subdifferential_conj_g {g h : H → EReal} {x y : ℕ → H}
    (seq : IsPrimalDualDCASequence g h x y) (k : ℕ) :
    x (k + 1) ∈ subdifferential (innerₗ H) (fenchelConjugate (innerₗ H) g) (y k) :=
  (seq k).2

/-- A finite DCA run of length $N$ satisfies `IsDCAStep` for every $p < N$. -/
@[expose] def IsFiniteDCARun (g h : H → EReal) (N : ℕ) (x y : ℕ → H) : Prop :=
  ∀ p < N, IsDCAStep g h (x p) (y p) (x (p + 1))

/-- Definitional unfolding of `IsFiniteDCARun`. -/
theorem isFiniteDCARun_def (g h : H → EReal) (N : ℕ) (x y : ℕ → H) :
    IsFiniteDCARun g h N x y = (∀ p < N, IsDCAStep g h (x p) (y p) (x (p + 1))) := rfl

/-- Logical equivalence characterizing `IsFiniteDCARun`. -/
@[grind =] theorem isFiniteDCARun_iff {g h : H → EReal} {N : ℕ} {x y : ℕ → H} :
    IsFiniteDCARun g h N x y ↔ ∀ p < N, IsDCAStep g h (x p) (y p) (x (p + 1)) := Iff.rfl

/-- Every pair of sequences forms a finite DCA run of length $0$. -/
@[simp] theorem isFiniteDCARun_zero (g h : H → EReal) (x y : ℕ → H) :
    IsFiniteDCARun g h 0 x y := fun _ hp ↦ absurd hp (Nat.not_lt_zero _)

/-- Truncation monotonicity for finite DCA runs. -/
theorem IsFiniteDCARun.mono {g h : H → EReal} {M N : ℕ} {x y : ℕ → H}
    (hMN : M ≤ N) (hrun : IsFiniteDCARun g h N x y) : IsFiniteDCARun g h M x y :=
  fun p hp ↦ hrun p (hp.trans_le hMN)

/-- An infinite sequence is a DCA sequence iff all of its finite prefixes are finite DCA runs. -/
theorem isPrimalDualDCASequence_iff_forall_isFiniteDCARun {g h : H → EReal} {x y : ℕ → H} :
    IsPrimalDualDCASequence g h x y ↔ ∀ N : ℕ, IsFiniteDCARun g h N x y :=
  ⟨fun hseq _ p _ ↦ hseq p, fun hrun k ↦ hrun (k + 1) k (Nat.lt_succ_self k)⟩

/-- Choice-based dual selection $y \in \partial h(x)$ (defaulting to $0$ if empty). -/
@[expose] noncomputable def dcaStepY (h : H → EReal) (x : H) : H := by
  classical exact if hy : (subdifferential (innerₗ H) h x).Nonempty then hy.some else 0

/-- Choice-based primal selection $x' \in \partial g^\star(y)$ (defaulting to $0$ if empty). -/
@[expose] noncomputable def dcaStepX (g : H → EReal) (y : H) : H := by
  classical exact if hx : (subdifferential (innerₗ H) (fenchelConjugate (innerₗ H) g) y).Nonempty
    then hx.some else 0

/-- Definitional unfolding of `dcaStepY`. -/
theorem dcaStepY_def (h : H → EReal) (x : H) :
    dcaStepY h x = (by
      classical exact if hy : (subdifferential (innerₗ H) h x).Nonempty then hy.some else 0) :=
  rfl

/-- Definitional unfolding of `dcaStepX`. -/
theorem dcaStepX_def (g : H → EReal) (y : H) :
    dcaStepX g y = (by
      classical exact if hx :
          (subdifferential (innerₗ H) (fenchelConjugate (innerₗ H) g) y).Nonempty
        then hx.some else 0) := rfl

/-- When $\partial h(x)$ is nonempty, `dcaStepY h x` belongs to $\partial h(x)$. -/
theorem dcaStepY_mem {h : H → EReal} {x : H} (hy : (subdifferential (innerₗ H) h x).Nonempty) :
    dcaStepY h x ∈ subdifferential (innerₗ H) h x := by
  rw [dcaStepY_def]; classical simp only [hy, ↓reduceDIte]; exact hy.some_mem

/-- When $\partial g^\star(y)$ is nonempty, `dcaStepX g y` belongs to $\partial g^\star(y)$. -/
theorem dcaStepX_mem {g : H → EReal} {y : H}
    (hx : (subdifferential (innerₗ H) (fenchelConjugate (innerₗ H) g) y).Nonempty) :
    dcaStepX g y ∈ subdifferential (innerₗ H) (fenchelConjugate (innerₗ H) g) y := by
  rw [dcaStepX_def]; classical simp only [hx, ↓reduceDIte]; exact hx.some_mem

/-- Choice-based primal DCA iterate sequence starting from $x_0$. -/
@[expose] noncomputable def dcaIter (g h : H → EReal) (x₀ : H) : ℕ → H
  | 0 => x₀
  | k + 1 => dcaStepX g (dcaStepY h (dcaIter g h x₀ k))

/-- Choice-based dual DCA iterate sequence associated with `dcaIter`. -/
@[expose] noncomputable def dcaDualIter (g h : H → EReal) (x₀ : H) (k : ℕ) : H :=
  dcaStepY h (dcaIter g h x₀ k)

/-- Initial value of `dcaIter`. -/
@[simp] theorem dcaIter_zero (g h : H → EReal) (x₀ : H) : dcaIter g h x₀ 0 = x₀ := rfl

/-- Recursive step of `dcaIter`. -/
@[simp] theorem dcaIter_succ (g h : H → EReal) (x₀ : H) (k : ℕ) :
    dcaIter g h x₀ (k + 1) = dcaStepX g (dcaDualIter g h x₀ k) := rfl

/-- Evaluation formula for `dcaDualIter`. -/
@[grind =] theorem dcaDualIter_apply (g h : H → EReal) (x₀ : H) (k : ℕ) :
    dcaDualIter g h x₀ k = dcaStepY h (dcaIter g h x₀ k) := rfl

/-- Under nonempty subdifferentials $\partial h(z)$ and $\partial g^\star(y)$,
`(dcaIter, dcaDualIter)` is a valid DCA sequence. -/
theorem isPrimalDualDCASequence_dcaIter {g h : H → EReal} (x₀ : H)
    (hh_ne : ∀ z : H, (subdifferential (innerₗ H) h z).Nonempty)
    (hg_ne : ∀ y : H, (subdifferential (innerₗ H) (fenchelConjugate (innerₗ H) g) y).Nonempty) :
    IsPrimalDualDCASequence g h (dcaIter g h x₀) (dcaDualIter g h x₀) := fun k ↦
  ⟨dcaStepY_mem (hh_ne (dcaIter g h x₀ k)), dcaStepX_mem (hg_ne (dcaDualIter g h x₀ k))⟩

/-- Domain-restricted DCA sequence construction: when $g \in \Gamma_0(H)$,
$x_0 \in \mathrm{dom}\,g$, $\partial h(z) \neq \varnothing$ on $\mathrm{dom}\,g$, and
$\partial g^\star(y) \neq \varnothing$ everywhere, `(dcaIter, dcaDualIter)` stays inside
$\mathrm{dom}\,g$ and is a DCA sequence. -/
theorem isPrimalDualDCASequence_dcaIter_of_dom [CompleteSpace H] {g h : H → EReal}
    (hg : InGamma0 g) {x₀ : H} (hx₀ : g x₀ ≠ ⊤)
    (hh_ne : ∀ z : H, g z ≠ ⊤ → (subdifferential (innerₗ H) h z).Nonempty)
    (hg_ne : ∀ y : H, (subdifferential (innerₗ H) (fenchelConjugate (innerₗ H) g) y).Nonempty) :
    IsPrimalDualDCASequence g h (dcaIter g h x₀) (dcaDualIter g h x₀) := by
  have hdom : ∀ k : ℕ, g (dcaIter g h x₀ k) ≠ ⊤ := by
    intro k
    induction k with
    | zero => simpa using hx₀
    | succ k _ =>
      have hx' := dcaStepX_mem (hg_ne (dcaDualIter g h x₀ k))
      exact TauCeti.ne_top_of_mem_subdifferential (innerₗ H)
        (hg.mem_subdifferential_fenchelConjugate_iff.mp hx')
  exact fun k ↦ ⟨dcaStepY_mem (hh_ne _ (hdom k)), dcaStepX_mem (hg_ne _)⟩

/-- Existence of a DCA sequence starting at $x_0$ when $\partial h$ and $\partial g^\star$ are
everywhere nonempty. -/
theorem exists_isPrimalDualDCASequence {g h : H → EReal} (x₀ : H)
    (hh_ne : ∀ z : H, (subdifferential (innerₗ H) h z).Nonempty)
    (hg_ne : ∀ y : H, (subdifferential (innerₗ H) (fenchelConjugate (innerₗ H) g) y).Nonempty) :
    ∃ x y : ℕ → H, x 0 = x₀ ∧ IsPrimalDualDCASequence g h x y :=
  ⟨dcaIter g h x₀, dcaDualIter g h x₀, rfl, isPrimalDualDCASequence_dcaIter x₀ hh_ne hg_ne⟩

/-- Existence of a DCA sequence starting at $x_0 \in \mathrm{dom}\,g$ when $g \in \Gamma_0(H)$ is
$\gamma_1$-strongly convex ($\gamma_1 > 0$) and $\partial h(z) \neq \varnothing$ on
$\mathrm{dom}\,g$. -/
theorem exists_isPrimalDualDCASequence_of_isStronglyConvexWith [CompleteSpace H] {g h : H → EReal}
    {γ₁ : ℝ} (hg : InGamma0 g) (hγ₁ : 0 < γ₁) (hg_sc : IsStronglyConvexWith γ₁ g)
    {x₀ : H} (hx₀ : g x₀ ≠ ⊤)
    (hh_ne : ∀ z : H, g z ≠ ⊤ → (subdifferential (innerₗ H) h z).Nonempty) :
    ∃ x y : ℕ → H, x 0 = x₀ ∧ IsPrimalDualDCASequence g h x y := by
  have hspec := VariationalAnalysis.isStronglyConvexWith_fenchelConjugate_gradient_spec
    hg.isProperPotential hg.convex_epigraph hg.lowerSemicontinuous hγ₁ hg_sc
  have hg_ne : ∀ y : H, (subdifferential (innerₗ H) (fenchelConjugate (innerₗ H) g) y).Nonempty :=
    fun y ↦ by rw [hspec.2.2.2.1 y]; exact singleton_nonempty _
  exact ⟨dcaIter g h x₀, dcaDualIter g h x₀, rfl,
    isPrimalDualDCASequence_dcaIter_of_dom hg hx₀ hh_ne hg_ne⟩

/-- In finite dimensions, if $g \in \Gamma_0(H)$ is $\gamma_1$-strongly convex ($\gamma_1 > 0$)
and $h : H \to \mathbb{R}$ is globally convex, then a DCA sequence exists starting from any
$x_0 \in \mathrm{dom}\,g$. -/
theorem exists_isPrimalDualDCASequence_of_finiteDimensional [FiniteDimensional ℝ H] {g : H → EReal}
    {h : H → ℝ} {γ₁ : ℝ} (hg : InGamma0 g) (hγ₁ : 0 < γ₁) (hg_sc : IsStronglyConvexWith γ₁ g)
    (hh : ConvexOn ℝ Set.univ h) {x₀ : H} (hx₀ : g x₀ ≠ ⊤) :
    ∃ x y : ℕ → H, x 0 = x₀ ∧ IsPrimalDualDCASequence g (fun z ↦ (h z : EReal)) x y := by
  have hh_conv : Convex ℝ {p : H × ℝ | (h p.1 : EReal) ≤ p.2} := by
    convert hh.convex_epigraph using 1; ext ⟨_, _⟩; simp
  have hh_ne : ∀ z : H, g z ≠ ⊤ → (subdifferential (innerₗ H) (fun w ↦ (h w : EReal)) z).Nonempty :=
    fun z _ ↦ TauCeti.nonempty_subdifferential_of_mem_interior hh_conv
      (fun _ ↦ EReal.coe_ne_bot _) (by simp)
  exact exists_isPrimalDualDCASequence_of_isStronglyConvexWith hg hγ₁ hg_sc hx₀ hh_ne

end PrimalDualDCA

/-! ### 2. Descent & Quantitative Strongly-Convex Decrease -/

section Descent

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Real-valued one-step quantitative decrease of DCA when $g \in \Gamma_0(H)$ is
$\gamma_1$-strongly convex, $h$ is $\gamma_2$-strongly convex, $g(x) < +\infty$, and
$h(x') < +\infty$. -/
theorem IsStronglyConvexWith.mem_subdifferential_fenchelConjugate_toReal
    {g h : H → EReal} {γ₁ γ₂ : ℝ} (hg : InGamma0 g)
    (hg_sc : IsStronglyConvexWith γ₁ g) (hh_sc : IsStronglyConvexWith γ₂ h)
    {x y x' : H} (step : IsDCAStep g h x y x') (hgx : g x ≠ ⊤) (hhx' : h x' ≠ ⊤) :
    ((γ₁ + γ₂) / 2) * ‖x' - x‖ ^ 2 ≤ (erealDcObj g h x).toReal - (erealDcObj g h x').toReal := by
  have hy_g : y ∈ subdifferential (innerₗ H) g x' := step.mem_subdifferential_g hg
  have hx_h : h x ≠ ⊥ := step.h_ne_bot x
  have hxt : h x ≠ ⊤ := step.h_ne_top
  have hx'_g_top : g x' ≠ ⊤ := step.g_ne_top hg
  have hx'_g_bot : g x' ≠ ⊥ := hg.ne_bot x'
  have hx'_h_bot : h x' ≠ ⊥ := step.h_ne_bot x'
  have hgx_bot : g x ≠ ⊥ := hg.ne_bot x
  have hineq_g := hg_sc.toReal_add_inner_add_sq_le hy_g hgx
  have hineq_h := hh_sc.toReal_add_inner_add_sq_le step.1 hhx'
  rw [norm_sub_rev x x', show x - x' = -(x' - x) by abel, inner_neg_left] at hineq_g
  have hobj_x : erealDcObj g h x = (((g x).toReal - (h x).toReal : ℝ) : EReal) := by
    rw [erealDcObj_of_ne_top hgx, coe_sub_coe_eq_sub hgx_bot hgx hx_h hxt]
  have hobj_x' : erealDcObj g h x' = (((g x').toReal - (h x').toReal : ℝ) : EReal) := by
    rw [erealDcObj_of_ne_top hx'_g_top, coe_sub_coe_eq_sub hx'_g_bot hx'_g_top hx'_h_bot hhx']
  rw [hobj_x, hobj_x', EReal.toReal_coe, EReal.toReal_coe]
  linarith

/-- Extended-real one-step quantitative decrease of DCA (Le Thi & Pham Dinh 2018): assuming $g$ is
convex, lower semicontinuous, and never $-\infty$, with `IsStronglyConvexWith γ₁ g` and
`IsStronglyConvexWith γ₂ h`, every DCA step satisfies
$(g \mathbin{\dot{-}} h)(x') + \frac{\gamma_1 + \gamma_2}{2}\|x' - x\|^2 \le
(g \mathbin{\dot{-}} h)(x)$. -/
theorem strongly_convex_dca_descent_step {g h : H → EReal} {γ₁ γ₂ : ℝ}
    (hg_bot : ∀ z, g z ≠ ⊥) (hg_lsc : LowerSemicontinuous g)
    (hg_conv : Convex ℝ {p : H × ℝ | g p.1 ≤ p.2})
    (hg_sc : IsStronglyConvexWith γ₁ g) (hh_sc : IsStronglyConvexWith γ₂ h)
    {x y x' : H} (step : IsDCAStep g h x y x') :
    erealDcObj g h x' + ((((γ₁ + γ₂) / 2) * ‖x' - x‖ ^ 2 : ℝ) : EReal) ≤ erealDcObj g h x := by
  have hg : InGamma0 g := step.inGamma0_g hg_bot hg_lsc hg_conv
  rcases eq_or_ne (g x) ⊤ with hgx | hgx
  · rw [erealDcObj_eq_top_of_eq_top hgx]; exact le_top
  · rcases eq_or_ne (h x') ⊤ with hhx' | hhx'
    · have hbot : erealDcObj g h x' = ⊥ := by
        rw [erealDcObj_of_ne_top (step.g_ne_top hg), hhx', sub_eq_add_neg, EReal.neg_top]
        exact EReal.add_bot _
      rw [hbot, EReal.bot_add]
      exact bot_le
    · have hreal := IsStronglyConvexWith.mem_subdifferential_fenchelConjugate_toReal
        hg hg_sc hh_sc step hgx hhx'
      have hobj_x : erealDcObj g h x = (((g x).toReal - (h x).toReal : ℝ) : EReal) := by
        rw [erealDcObj_of_ne_top hgx,
          coe_sub_coe_eq_sub (hg.ne_bot x) hgx (step.h_ne_bot x) step.h_ne_top]
      have hobj_x' : erealDcObj g h x' = (((g x').toReal - (h x').toReal : ℝ) : EReal) := by
        rw [erealDcObj_of_ne_top (step.g_ne_top hg),
          coe_sub_coe_eq_sub (hg.ne_bot x') (step.g_ne_top hg) (step.h_ne_bot x') hhx']
      rw [hobj_x, hobj_x', EReal.toReal_coe, EReal.toReal_coe] at hreal
      rw [hobj_x, hobj_x', ← EReal.coe_add, EReal.coe_le_coe_iff]
      linarith

/-- Real-valued one-step quantitative decrease of DCA when $\inf_z (g \mathbin{\dot{-}} h)(z) >
-\infty$ and $g(x) < +\infty$ (automatically forcing $h(x') < +\infty$). -/
theorem strongly_convex_dca_descent_step_toReal {g h : H → EReal} {γ₁ γ₂ : ℝ}
    (hg_bot : ∀ z, g z ≠ ⊥) (hg_lsc : LowerSemicontinuous g)
    (hg_conv : Convex ℝ {p : H × ℝ | g p.1 ≤ p.2})
    (hg_sc : IsStronglyConvexWith γ₁ g) (hh_sc : IsStronglyConvexWith γ₂ h)
    (hinf : (⨅ z : H, erealDcObj g h z) ≠ ⊥)
    {x y x' : H} (step : IsDCAStep g h x y x') (hgx : g x ≠ ⊤) :
    ((γ₁ + γ₂) / 2) * ‖x' - x‖ ^ 2 ≤ (erealDcObj g h x).toReal - (erealDcObj g h x').toReal := by
  have hg : InGamma0 g := step.inGamma0_g hg_bot hg_lsc hg_conv
  have hobj_bot : erealDcObj g h x' ≠ ⊥ := fun hb ↦
    hinf (le_bot_iff.mp ((iInf_le (erealDcObj g h) x').trans hb.le))
  have hhx' : h x' ≠ ⊤ :=
    (ne_bot_and_ne_top_of_erealDcObj_ne_bot hobj_bot (step.g_ne_top hg)).2
  exact IsStronglyConvexWith.mem_subdifferential_fenchelConjugate_toReal
    hg hg_sc hh_sc step hgx hhx'

/-- Unconditional monotone objective decrease along a single DCA step (no strong convexity moduli
required; only lower semicontinuity, convexity, and `g ≠ ⊥`). -/
theorem erealDcObj_le_of_isDCAStep {g h : H → EReal}
    (hg_bot : ∀ z, g z ≠ ⊥) (hg_lsc : LowerSemicontinuous g)
    (hg_conv : Convex ℝ {p : H × ℝ | g p.1 ≤ p.2})
    {x y x' : H} (step : IsDCAStep g h x y x') :
    erealDcObj g h x' ≤ erealDcObj g h x := by
  have hg : InGamma0 g := step.inGamma0_g hg_bot hg_lsc hg_conv
  rcases eq_or_ne (g x) ⊤ with hgx | hgx
  · rw [erealDcObj_eq_top_of_eq_top hgx]; exact le_top
  · rcases eq_or_ne (h x') ⊤ with hhx' | hhx'
    · have hbot : erealDcObj g h x' = ⊥ := by
        rw [erealDcObj_of_ne_top (step.g_ne_top hg), hhx', sub_eq_add_neg, EReal.neg_top]
        exact EReal.add_bot _
      rw [hbot]; exact bot_le
    · have hy_g : y ∈ subdifferential (innerₗ H) g x' := step.mem_subdifferential_g hg
      have hg_ineq := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ H) hy_g hgx
      have hh_ineq := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ H) step.1 hhx'
      simp only [innerₗ_apply_apply] at hg_ineq hh_ineq
      rw [show x - x' = -(x' - x) by abel, inner_neg_left] at hg_ineq
      rw [erealDcObj_of_ne_top (step.g_ne_top hg), erealDcObj_of_ne_top hgx,
        ← coe_sub_coe_eq_sub (hg.ne_bot x') (step.g_ne_top hg) (step.h_ne_bot x') hhx',
        ← coe_sub_coe_eq_sub (hg.ne_bot x) hgx (step.h_ne_bot x) step.h_ne_top,
        EReal.coe_le_coe_iff]
      linarith

/-- Monotone antitonicity of $(g \mathbin{\dot{-}} h)(x_k)$ along any DCA sequence. -/
theorem antitone_erealDcObj_of_isPrimalDualDCASequence {g h : H → EReal}
    (hg_bot : ∀ z, g z ≠ ⊥) (hg_lsc : LowerSemicontinuous g)
    (hg_conv : Convex ℝ {p : H × ℝ | g p.1 ≤ p.2})
    {x y : ℕ → H} (seq : IsPrimalDualDCASequence g h x y) :
    Antitone (fun k ↦ erealDcObj g h (x k)) :=
  antitone_nat_of_succ_le fun k ↦ erealDcObj_le_of_isDCAStep hg_bot hg_lsc hg_conv (seq k)

/-- Along any DCA sequence with $g$ convex, lower semicontinuous, and never $-\infty$, every
iterate from index $1$ onward has finite objective value (even if $g(x_0) = +\infty$). -/
theorem erealDcObj_succ_ne_top_and_ne_bot_of_isPrimalDualDCASequence {g h : H → EReal}
    (hg_bot : ∀ z, g z ≠ ⊥) (hg_lsc : LowerSemicontinuous g)
    (hg_conv : Convex ℝ {p : H × ℝ | g p.1 ≤ p.2})
    {x y : ℕ → H} (seq : IsPrimalDualDCASequence g h x y) (k : ℕ) :
    erealDcObj g h (x (k + 1)) ≠ ⊤ ∧ erealDcObj g h (x (k + 1)) ≠ ⊥ := by
  have hg : InGamma0 g := (seq k).inGamma0_g hg_bot hg_lsc hg_conv
  have hg_top : g (x (k + 1)) ≠ ⊤ := (seq k).g_ne_top hg
  have hh_top : h (x (k + 1)) ≠ ⊤ := (seq (k + 1)).h_ne_top
  have hh_bot : h (x (k + 1)) ≠ ⊥ := (seq (k + 1)).h_ne_bot (x (k + 1))
  have hobj_eq : erealDcObj g h (x (k + 1)) =
      (((g (x (k + 1))).toReal - (h (x (k + 1))).toReal : ℝ) : EReal) := by
    rw [erealDcObj_of_ne_top hg_top, coe_sub_coe_eq_sub (hg.ne_bot _) hg_top hh_bot hh_top]
  rw [hobj_eq]
  exact ⟨EReal.coe_ne_top _, EReal.coe_ne_bot _⟩

/-- Convergence of $(g \mathbin{\dot{-}} h)(x_k)$ to a finite real limit $L$ when
$\inf_z (g \mathbin{\dot{-}} h)(z) > -\infty$. -/
theorem tendsto_erealDcObj_of_isPrimalDualDCASequence {g h : H → EReal}
    (hg_bot : ∀ z, g z ≠ ⊥) (hg_lsc : LowerSemicontinuous g)
    (hg_conv : Convex ℝ {p : H × ℝ | g p.1 ≤ p.2})
    (hinf : (⨅ z : H, erealDcObj g h z) ≠ ⊥)
    {x y : ℕ → H} (seq : IsPrimalDualDCASequence g h x y) :
    ∃ L : ℝ, Tendsto (fun k ↦ erealDcObj g h (x k)) atTop (𝓝 (L : EReal)) ∧
      Tendsto (fun k ↦ (erealDcObj g h (x k)).toReal) atTop (𝓝 L) := by
  obtain ⟨m, hm⟩ := iInf_erealDcObj_ne_bot_implies_bddBelow hinf
  let a : ℕ → ℝ := fun k ↦ (erealDcObj g h (x (k + 1))).toReal
  have hfin (k : ℕ) : (a k : EReal) = erealDcObj g h (x (k + 1)) :=
    have h :=
      erealDcObj_succ_ne_top_and_ne_bot_of_isPrimalDualDCASequence hg_bot hg_lsc hg_conv seq k
    EReal.coe_toReal h.1 h.2
  have ha_anti : Antitone a := fun i j hij ↦ by
    rw [← EReal.coe_le_coe_iff, hfin i, hfin j]
    exact antitone_erealDcObj_of_isPrimalDualDCASequence hg_bot hg_lsc hg_conv seq
      (Nat.add_le_add_right hij 1)
  have ha_bdd : BddBelow (Set.range a) := ⟨m, fun _ ⟨k, hk⟩ ↦ by
    rw [← hk, ← EReal.coe_le_coe_iff, hfin k]; exact hm (x (k + 1))⟩
  have hlim_a : Tendsto a atTop (𝓝 (⨅ k, a k)) := tendsto_atTop_ciInf ha_anti ha_bdd
  refine ⟨⨅ k, a k, ?_, ?_⟩
  · rw [← tendsto_add_atTop_iff_nat 1]
    have heq : (fun k ↦ erealDcObj g h (x (k + 1))) = fun k ↦ (a k : EReal) :=
      funext fun k ↦ (hfin k).symm
    rw [heq]
    exact continuous_coe_real_ereal.continuousAt.tendsto.comp hlim_a
  · rwa [← tendsto_add_atTop_iff_nat 1]

/-- Under $\gamma_1 + \gamma_2 > 0$ and $\inf_z (g \mathbin{\dot{-}} h)(z) > -\infty$, the squared
step increments $\sum_{k=0}^\infty \|x_{k+1} - x_k\|^2$ converge. -/
theorem summable_norm_sq_diff_of_isPrimalDualDCASequence {g h : H → EReal} {γ₁ γ₂ : ℝ}
    (hg_bot : ∀ z, g z ≠ ⊥) (hg_lsc : LowerSemicontinuous g)
    (hg_conv : Convex ℝ {p : H × ℝ | g p.1 ≤ p.2})
    (hg_sc : IsStronglyConvexWith γ₁ g) (hh_sc : IsStronglyConvexWith γ₂ h)
    (hγ : 0 < γ₁ + γ₂) (hinf : (⨅ z : H, erealDcObj g h z) ≠ ⊥)
    {x y : ℕ → H} (seq : IsPrimalDualDCASequence g h x y) :
    Summable (fun k ↦ ‖x (k + 1) - x k‖ ^ 2) := by
  have hg : InGamma0 g := (seq 0).inGamma0_g hg_bot hg_lsc hg_conv
  obtain ⟨m, hm⟩ := iInf_erealDcObj_ne_bot_implies_bddBelow hinf
  have hstep (k : ℕ) : ((γ₁ + γ₂) / 2) * ‖x (k + 2) - x (k + 1)‖ ^ 2 ≤
      (erealDcObj g h (x (k + 1))).toReal - (erealDcObj g h (x (k + 2))).toReal :=
    strongly_convex_dca_descent_step_toReal hg_bot hg_lsc hg_conv hg_sc hh_sc hinf
      (seq (k + 1)) ((seq k).g_ne_top hg)
  have htele (N : ℕ) : ∑ k ∈ Finset.range N,
      ((erealDcObj g h (x (k + 1))).toReal - (erealDcObj g h (x (k + 2))).toReal) =
      (erealDcObj g h (x 1)).toReal - (erealDcObj g h (x (N + 1))).toReal := by
    induction N with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, ih]; ring
  have hsum_bd : ∀ N : ℕ,
      ∑ k ∈ Finset.range N, ((γ₁ + γ₂) / 2) * ‖x (k + 2) - x (k + 1)‖ ^ 2 ≤
        (erealDcObj g h (x 1)).toReal - m := fun N ↦ by
    have h1 : ∑ k ∈ Finset.range N, ((γ₁ + γ₂) / 2) * ‖x (k + 2) - x (k + 1)‖ ^ 2 ≤
        ∑ k ∈ Finset.range N,
          ((erealDcObj g h (x (k + 1))).toReal - (erealDcObj g h (x (k + 2))).toReal) :=
      Finset.sum_le_sum fun k _ ↦ hstep k
    have hfin :=
      erealDcObj_succ_ne_top_and_ne_bot_of_isPrimalDualDCASequence hg_bot hg_lsc hg_conv seq N
    have hm_real : m ≤ (erealDcObj g h (x (N + 1))).toReal := by
      rw [← EReal.coe_le_coe_iff, EReal.coe_toReal hfin.1 hfin.2]
      exact hm (x (N + 1))
    linarith [htele N]
  have hsum_scaled : Summable (fun k ↦ ((γ₁ + γ₂) / 2) * ‖x (k + 2) - x (k + 1)‖ ^ 2) :=
    summable_of_sum_range_le (fun k ↦ by positivity) hsum_bd
  have hsum_shift : Summable (fun k ↦ ‖x (k + 2) - x (k + 1)‖ ^ 2) := by
    have hpos : (γ₁ + γ₂) / 2 ≠ 0 := by positivity
    exact (hsum_scaled.mul_left (((γ₁ + γ₂) / 2)⁻¹)).congr fun k ↦ by
      simp only [← mul_assoc, inv_mul_cancel₀ hpos, one_mul]
  exact (summable_nat_add_iff 1).mp hsum_shift

/-- Under $\gamma_1 + \gamma_2 > 0$ and $\inf_z (g \mathbin{\dot{-}} h)(z) > -\infty$, the DCA
step norms $\|x_{k+1} - x_k\|$ tend to $0$. -/
theorem tendsto_norm_succ_sub_zero_of_isPrimalDualDCASequence {g h : H → EReal} {γ₁ γ₂ : ℝ}
    (hg_bot : ∀ z, g z ≠ ⊥) (hg_lsc : LowerSemicontinuous g)
    (hg_conv : Convex ℝ {p : H × ℝ | g p.1 ≤ p.2})
    (hg_sc : IsStronglyConvexWith γ₁ g) (hh_sc : IsStronglyConvexWith γ₂ h)
    (hγ : 0 < γ₁ + γ₂) (hinf : (⨅ z : H, erealDcObj g h z) ≠ ⊥)
    {x y : ℕ → H} (seq : IsPrimalDualDCASequence g h x y) :
    Tendsto (fun k ↦ ‖x (k + 1) - x k‖) atTop (𝓝 0) := by
  have hsq : Tendsto (fun k ↦ ‖x (k + 1) - x k‖ ^ 2) atTop (𝓝 0) :=
    (summable_norm_sq_diff_of_isPrimalDualDCASequence hg_bot hg_lsc hg_conv hg_sc hh_sc
      hγ hinf seq).tendsto_atTop_zero
  simpa [Real.sqrt_sq (norm_nonneg _)] using hsq.sqrt

end Descent

/-! ### 3. Subsequential Convergence to DC Critical Points -/

section SubsequentialConvergence

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- If $x_k, y_k$ is a DCA sequence for $g, h \in \Gamma_0(H)$ with $x_{k+1} - x_k \to 0$ and
a subsequence $(x_{\varphi(n)}, y_{\varphi(n)}) \to (x^*, y^*)$, then
$y^* \in \partial g(x^*) \cap \partial h(x^*)$. -/
theorem mem_subdifferential_inter_of_tendsto_isPrimalDualDCASequence [CompleteSpace H]
    {g h : H → EReal}
    (hg : InGamma0 g) (hh : InGamma0 h) {x y : ℕ → H} (seq : IsPrimalDualDCASequence g h x y)
    (hdiff : Tendsto (fun k ↦ x (k + 1) - x k) atTop (𝓝 0))
    {φ : ℕ → ℕ} (hφ : StrictMono φ) {xstar ystar : H}
    (hx : Tendsto (x ∘ φ) atTop (𝓝 xstar)) (hy : Tendsto (y ∘ φ) atTop (𝓝 ystar)) :
    ystar ∈ subdifferential (innerₗ H) g xstar ∩ subdifferential (innerₗ H) h xstar := by
  have hmax_g : MonotoneOperator.IsMaximalMonotone (subdifferential (innerₗ H) g) :=
    MonotoneOperator.isMaximalMonotone_subdifferential hg.isProperPotential
      hg.convex_epigraph hg.lowerSemicontinuous
  have hmax_h : MonotoneOperator.IsMaximalMonotone (subdifferential (innerₗ H) h) :=
    MonotoneOperator.isMaximalMonotone_subdifferential hh.isProperPotential
      hh.convex_epigraph hh.lowerSemicontinuous
  have hsucc : Tendsto (fun n ↦ x (φ n + 1)) atTop (𝓝 xstar) := by
    have h0 := hdiff.comp hφ.tendsto_atTop
    have hadd := hx.add h0
    simpa [Function.comp_def] using hadd
  have hweak_x : Tendsto (fun n ↦ toWeakSpace ℝ H (x (φ n))) atTop (𝓝 (toWeakSpace ℝ H xstar)) :=
    ((toWeakSpaceCLM ℝ H).continuous.tendsto xstar).comp hx
  have hweak_succ : Tendsto (fun n ↦ toWeakSpace ℝ H (x (φ n + 1))) atTop
      (𝓝 (toWeakSpace ℝ H xstar)) :=
    ((toWeakSpaceCLM ℝ H).continuous.tendsto xstar).comp hsucc
  refine ⟨?_, ?_⟩
  · exact hmax_g.mem_of_tendsto_toWeakSpace_of_tendsto hweak_succ hy fun n ↦
      (seq (φ n)).mem_subdifferential_g hg
  · exact hmax_h.mem_of_tendsto_toWeakSpace_of_tendsto hweak_x hy fun n ↦
      (seq (φ n)).1

/-- **Hilbert-space cluster-point theorem (general Hilbert case; Le Thi & Pham Dinh 2018)**: along
a DCA sequence with $\gamma_1 + \gamma_2 > 0$ and $\inf_z (g \mathbin{\dot{-}} h)(z) > -\infty$,
any cluster pair $(x^*, y^*)$ of $(x_{\varphi(n)}, y_{\varphi(n)})$ satisfies
$y^* \in \partial g(x^*) \cap \partial h(x^*)$ and hence `IsDCCritical g h x*`. -/
theorem isDCCritical_of_tendsto_isPrimalDualDCASequence [CompleteSpace H] {g h : H → EReal}
    {γ₁ γ₂ : ℝ}
    (hg_bot : ∀ z, g z ≠ ⊥) (hg_lsc : LowerSemicontinuous g)
    (hg_conv : Convex ℝ {p : H × ℝ | g p.1 ≤ p.2})
    (hh_lsc : LowerSemicontinuous h) (hh_conv : Convex ℝ {p : H × ℝ | h p.1 ≤ p.2})
    (hg_sc : IsStronglyConvexWith γ₁ g) (hh_sc : IsStronglyConvexWith γ₂ h)
    (hγ : 0 < γ₁ + γ₂) (hinf : (⨅ z : H, erealDcObj g h z) ≠ ⊥)
    {x y : ℕ → H} (seq : IsPrimalDualDCASequence g h x y)
    {φ : ℕ → ℕ} (hφ : StrictMono φ) {xstar ystar : H}
    (hx : Tendsto (x ∘ φ) atTop (𝓝 xstar)) (hy : Tendsto (y ∘ φ) atTop (𝓝 ystar)) :
    ystar ∈ subdifferential (innerₗ H) g xstar ∩ subdifferential (innerₗ H) h xstar ∧
      IsDCCritical g h xstar := by
  have hg : InGamma0 g := (seq 0).inGamma0_g hg_bot hg_lsc hg_conv
  have hh : InGamma0 h := ⟨⟨(seq 0).h_ne_bot, x 0, (seq 0).h_ne_top⟩, hh_lsc, hh_conv⟩
  have hnorm_zero := tendsto_norm_succ_sub_zero_of_isPrimalDualDCASequence hg_bot hg_lsc hg_conv
    hg_sc hh_sc hγ hinf seq
  have hdiff : Tendsto (fun k ↦ x (k + 1) - x k) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr hnorm_zero
  have hmem := mem_subdifferential_inter_of_tendsto_isPrimalDualDCASequence hg hh seq hdiff hφ hx hy
  exact ⟨hmem, ⟨ystar, hmem⟩⟩

/-- In finite dimensions, the subdifferential image $\partial h(s)$ of a bounded set $s$ under a
globally convex real-valued function $h : H \to \mathbb{R}$ is bounded. -/
theorem isBounded_subdifferential_image_of_convexOn [FiniteDimensional ℝ H]
    {h : H → ℝ} (hh : ConvexOn ℝ Set.univ h) {s : Set H} (hs : Bornology.IsBounded s) :
    Bornology.IsBounded (TauCeti.subgradientImage (innerₗ H) (fun z ↦ (h z : EReal)) s) := by
  obtain ⟨R, hR⟩ := hs.subset_closedBall (0 : H)
  let R' : ℝ := max R 0
  have hsub : s ⊆ closedBall (0 : H) R' := hR.trans (closedBall_subset_closedBall (le_max_left R 0))
  have hh_conv : Convex ℝ {p : H × ℝ | (h p.1 : EReal) ≤ p.2} := by
    convert hh.convex_epigraph using 1; ext ⟨_, _⟩; simp
  have hdom : closedBall (0 : H) R' ⊆ interior {z : H | (h z : EReal) ≠ ⊤} := by
    simp only [ne_eq, EReal.coe_ne_top, not_false_eq_true, Set.ofPred_true, interior_univ,
      subset_univ]
  obtain ⟨C, hC⟩ := TauCeti.exists_norm_le_of_mem_subdifferential hh_conv
    (fun _ ↦ EReal.coe_ne_bot _) (isCompact_closedBall (0 : H) R') hdom
  rw [isBounded_iff_forall_norm_le]
  refine ⟨max C 0, fun y hy ↦ ?_⟩
  rw [TauCeti.mem_subgradientImage_iff] at hy
  obtain ⟨x, hx, hyx⟩ := hy
  exact (hC x (hsub hx) y hyx).trans (le_max_left C 0)

/-- **Finite-dimensional DCA cluster-point theorem (Le Thi & Pham Dinh 2018)**: if $H$ is
finite-dimensional, $g : H \to \overline{\mathbb{R}}$ is convex, lower semicontinuous,
$\gamma_1$-strongly convex, and never $-\infty$, $h : H \to \mathbb{R}$ is convex and
$\gamma_2$-strongly convex on $H$, $\gamma_1 + \gamma_2 > 0$,
$\inf_z (g \mathbin{\dot{-}} h)(z) > -\infty$, and `(x, y)` is a DCA sequence with bounded
primal iterates and $x_{\varphi(n)} \to x^*$, then `IsDCCritical g (fun z ↦ (h z : EReal)) x*`. -/
theorem isDCCritical_of_bounded_isPrimalDualDCASequence [FiniteDimensional ℝ H]
    {g : H → EReal} {h : H → ℝ} {γ₁ γ₂ : ℝ}
    (hg_bot : ∀ z, g z ≠ ⊥) (hg_lsc : LowerSemicontinuous g)
    (hg_conv : Convex ℝ {p : H × ℝ | g p.1 ≤ p.2})
    (hh_conv : ConvexOn ℝ Set.univ h)
    (hg_sc : IsStronglyConvexWith γ₁ g) (hh_sc : StrongConvexOn Set.univ γ₂ h)
    (hγ : 0 < γ₁ + γ₂) (hinf : (⨅ z : H, erealDcObj g (fun z ↦ (h z : EReal)) z) ≠ ⊥)
    {x y : ℕ → H} (seq : IsPrimalDualDCASequence g (fun z ↦ (h z : EReal)) x y)
    (hx_bdd : Bornology.IsBounded (Set.range x))
    {φ : ℕ → ℕ} (hφ : StrictMono φ) {xstar : H} (hx : Tendsto (x ∘ φ) atTop (𝓝 xstar)) :
    IsDCCritical g (fun z ↦ (h z : EReal)) xstar := by
  have hy_bdd := isBounded_subdifferential_image_of_convexOn hh_conv hx_bdd
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hy_bdd
  have hy_in_ball : ∀ n : ℕ, y (φ n) ∈ closedBall (0 : H) (max C 0) := fun n ↦
    mem_closedBall_zero_iff.mpr <|
      (hC (y (φ n)) ((TauCeti.mem_subgradientImage_iff (innerₗ H)).mpr
        ⟨x (φ n), mem_range_self (φ n), (seq (φ n)).1⟩)).trans (le_max_left C 0)
  obtain ⟨ystar, _, ψ, hψ_mono, hy_lim⟩ :=
    (isCompact_closedBall (0 : H) (max C 0)).tendsto_subseq hy_in_ball
  have hh_cont : Continuous h := continuousOn_univ.mp (hh_conv.continuousOn isOpen_univ)
  have hh_lsc : LowerSemicontinuous (fun z ↦ (h z : EReal)) :=
    (continuous_coe_real_ereal.comp hh_cont).lowerSemicontinuous
  have hh_epiconv : Convex ℝ {p : H × ℝ | (h p.1 : EReal) ≤ p.2} := by
    convert hh_conv.convex_epigraph using 1; ext ⟨_, _⟩; simp
  have hh_sc' : IsStronglyConvexWith γ₂ (fun z ↦ (h z : EReal)) :=
    isStronglyConvexWith_coe_iff.mpr hh_sc
  exact (isDCCritical_of_tendsto_isPrimalDualDCASequence hg_bot hg_lsc hg_conv hh_lsc hh_epiconv
    hg_sc hh_sc' hγ hinf seq (hφ.comp hψ_mono) (hx.comp hψ_mono.tendsto_atTop) hy_lim).2

/-- Convenience form of `isDCCritical_of_bounded_isPrimalDualDCASequence` when $0 \le \gamma_1$ and
$0 \le \gamma_2$ (deriving epigraph convexity automatically). -/
theorem isDCCritical_of_bounded_isPrimalDualDCASequence_of_nonneg [FiniteDimensional ℝ H]
    {g : H → EReal} {h : H → ℝ} {γ₁ γ₂ : ℝ}
    (hγ₁ : 0 ≤ γ₁) (hγ₂ : 0 ≤ γ₂) (hγ : 0 < γ₁ + γ₂)
    (hg_bot : ∀ z, g z ≠ ⊥) (hg_lsc : LowerSemicontinuous g)
    (hg_sc : IsStronglyConvexWith γ₁ g) (hh_sc : StrongConvexOn Set.univ γ₂ h)
    (hinf : (⨅ z : H, erealDcObj g (fun z ↦ (h z : EReal)) z) ≠ ⊥)
    {x y : ℕ → H} (seq : IsPrimalDualDCASequence g (fun z ↦ (h z : EReal)) x y)
    (hx_bdd : Bornology.IsBounded (Set.range x))
    {φ : ℕ → ℕ} (hφ : StrictMono φ) {xstar : H} (hx : Tendsto (x ∘ φ) atTop (𝓝 xstar)) :
    IsDCCritical g (fun z ↦ (h z : EReal)) xstar :=
  isDCCritical_of_bounded_isPrimalDualDCASequence hg_bot hg_lsc (hg_sc.convex_epigraph hγ₁)
    (strongConvexOn_zero.mp (hh_sc.mono hγ₂)) hg_sc hh_sc hγ hinf seq hx_bdd hφ hx

/-- Existence of a convergent subsequence to a DC critical point for any bounded finite-dimensional
DCA sequence. -/
theorem exists_tendsto_and_isDCCritical_of_bounded_isPrimalDualDCASequence [FiniteDimensional ℝ H]
    {g : H → EReal} {h : H → ℝ} {γ₁ γ₂ : ℝ}
    (hg_bot : ∀ z, g z ≠ ⊥) (hg_lsc : LowerSemicontinuous g)
    (hg_conv : Convex ℝ {p : H × ℝ | g p.1 ≤ p.2})
    (hh_conv : ConvexOn ℝ Set.univ h)
    (hg_sc : IsStronglyConvexWith γ₁ g) (hh_sc : StrongConvexOn Set.univ γ₂ h)
    (hγ : 0 < γ₁ + γ₂) (hinf : (⨅ z : H, erealDcObj g (fun z ↦ (h z : EReal)) z) ≠ ⊥)
    {x y : ℕ → H} (seq : IsPrimalDualDCASequence g (fun z ↦ (h z : EReal)) x y)
    (hx_bdd : Bornology.IsBounded (Set.range x)) :
    ∃ (xstar : H) (φ : ℕ → ℕ), StrictMono φ ∧ Tendsto (x ∘ φ) atTop (𝓝 xstar) ∧
      IsDCCritical g (fun z ↦ (h z : EReal)) xstar := by
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp hx_bdd
  obtain ⟨xstar, _, φ, hφ, hx⟩ := (isCompact_closedBall (0 : H) (max R 0)).tendsto_subseq
    (fun k ↦ mem_closedBall_zero_iff.mpr ((hR (x k) (mem_range_self k)).trans (le_max_left R 0)))
  exact ⟨xstar, φ, hφ, hx,
    isDCCritical_of_bounded_isPrimalDualDCASequence hg_bot hg_lsc hg_conv hh_conv
    hg_sc hh_sc hγ hinf seq hx_bdd hφ hx⟩

/-- Along a bounded finite-dimensional DCA sequence with $h : H \to \mathbb{R}$ convex, if
$x_{\varphi(n)} \to x^*$, then the entire objective sequence converges to
$(g \mathbin{\dot{-}} h)(x^*)$. -/
theorem tendsto_erealDcObj_eq_of_bounded_isPrimalDualDCASequence [FiniteDimensional ℝ H]
    {g : H → EReal} {h : H → ℝ} {γ₁ γ₂ : ℝ}
    (hg_bot : ∀ z, g z ≠ ⊥) (hg_lsc : LowerSemicontinuous g)
    (hg_conv : Convex ℝ {p : H × ℝ | g p.1 ≤ p.2})
    (hh_conv : ConvexOn ℝ Set.univ h)
    (hg_sc : IsStronglyConvexWith γ₁ g) (hh_sc : StrongConvexOn Set.univ γ₂ h)
    (hγ : 0 < γ₁ + γ₂) (hinf : (⨅ z : H, erealDcObj g (fun z ↦ (h z : EReal)) z) ≠ ⊥)
    {x y : ℕ → H} (seq : IsPrimalDualDCASequence g (fun z ↦ (h z : EReal)) x y)
    (hx_bdd : Bornology.IsBounded (Set.range x))
    {φ : ℕ → ℕ} (hφ : StrictMono φ) {xstar : H} (hx : Tendsto (x ∘ φ) atTop (𝓝 xstar)) :
    Tendsto (fun k ↦ erealDcObj g (fun z ↦ (h z : EReal)) (x k)) atTop
      (𝓝 (erealDcObj g (fun z ↦ (h z : EReal)) xstar)) := by
  have hy_bdd := isBounded_subdifferential_image_of_convexOn hh_conv hx_bdd
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hy_bdd
  have hy_in_ball : ∀ n : ℕ, y (φ n) ∈ closedBall (0 : H) (max C 0) := fun n ↦
    mem_closedBall_zero_iff.mpr <|
      (hC (y (φ n)) ((TauCeti.mem_subgradientImage_iff (innerₗ H)).mpr
        ⟨x (φ n), mem_range_self (φ n), (seq (φ n)).1⟩)).trans (le_max_left C 0)
  obtain ⟨ystar, _, ψ, hψ_mono, hy_lim⟩ :=
    (isCompact_closedBall (0 : H) (max C 0)).tendsto_subseq hy_in_ball
  let ρ : ℕ → ℕ := φ ∘ ψ
  have hρ : StrictMono ρ := hφ.comp hψ_mono
  have hxρ : Tendsto (x ∘ ρ) atTop (𝓝 xstar) := hx.comp hψ_mono.tendsto_atTop
  have hh_cont : Continuous h := continuousOn_univ.mp (hh_conv.continuousOn isOpen_univ)
  have hh_lsc : LowerSemicontinuous (fun z ↦ (h z : EReal)) :=
    (continuous_coe_real_ereal.comp hh_cont).lowerSemicontinuous
  have hh_epiconv : Convex ℝ {p : H × ℝ | (h p.1 : EReal) ≤ p.2} := by
    convert hh_conv.convex_epigraph using 1; ext ⟨_, _⟩; simp
  have hh_sc' : IsStronglyConvexWith γ₂ (fun z ↦ (h z : EReal)) :=
    isStronglyConvexWith_coe_iff.mpr hh_sc
  obtain ⟨hmem, _⟩ := isDCCritical_of_tendsto_isPrimalDualDCASequence hg_bot hg_lsc hg_conv hh_lsc
    hh_epiconv hg_sc hh_sc' hγ hinf seq hρ hxρ hy_lim
  have hgxstar_top : g xstar ≠ ⊤ := TauCeti.ne_top_of_mem_subdifferential (innerₗ H) hmem.1
  have hg : InGamma0 g := (seq 0).inGamma0_g hg_bot hg_lsc hg_conv
  have hnorm_zero := tendsto_norm_succ_sub_zero_of_isPrimalDualDCASequence hg_bot hg_lsc hg_conv
    hg_sc hh_sc' hγ hinf seq
  have hdiff : Tendsto (fun k ↦ x (k + 1) - x k) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr hnorm_zero
  have hx_succ : Tendsto (fun n ↦ x (ρ n + 1)) atTop (𝓝 xstar) := by
    simpa [Function.comp_def] using hxρ.add (hdiff.comp hρ.tendsto_atTop)
  have hg_succ_lim : Tendsto (fun n ↦ (g (x (ρ n + 1))).toReal) atTop (𝓝 (g xstar).toReal) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    have hgt : (((g xstar).toReal - ε : ℝ) : EReal) < g xstar := by
      have hlt : (g xstar).toReal - ε < (g xstar).toReal := by linarith
      calc (((g xstar).toReal - ε : ℝ) : EReal)
          < (((g xstar).toReal : ℝ) : EReal) := EReal.coe_lt_coe_iff.2 hlt
        _ = g xstar := EReal.coe_toReal hgxstar_top (hg.ne_bot xstar)
    have hev_lsc : ∀ᶠ n in atTop, ((g xstar).toReal - ε : ℝ) < (g (x (ρ n + 1))).toReal := by
      filter_upwards [hx_succ.eventually (hg_lsc xstar _ hgt)] with n hn
      have hnt : g (x (ρ n + 1)) ≠ ⊤ := (seq (ρ n)).g_ne_top hg
      rw [← EReal.coe_toReal hnt (hg.ne_bot _)] at hn
      exact EReal.coe_lt_coe_iff.1 hn
    have hev_upp : ∀ᶠ n in atTop,
        |⟪xstar - x (ρ n + 1), y (ρ n)⟫_ℝ| < ε := by
      have hinner : Tendsto (fun n ↦ ⟪xstar - x (ρ n + 1), y (ρ n)⟫_ℝ) atTop (𝓝 0) := by
        simpa [ρ] using ((tendsto_const_nhds (x := xstar)).sub hx_succ).inner hy_lim
      filter_upwards [hinner.eventually (Metric.ball_mem_nhds 0 hε)] with n hn
      simpa [Real.dist_eq] using hn
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hev_lsc.and hev_upp)
    refine ⟨N, fun n hn ↦ ?_⟩
    obtain ⟨hn_low, hn_upp⟩ := hN n hn
    have hsub := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ H)
      ((seq (ρ n)).mem_subdifferential_g hg) hgxstar_top
    rw [innerₗ_apply_apply] at hsub
    rw [Real.dist_eq, abs_lt]
    have h1 : (g (x (ρ n + 1))).toReal - (g xstar).toReal < ε := by
      linarith [(abs_lt.mp hn_upp).1]
    exact ⟨by linarith, h1⟩
  have hobj_sub : Tendsto (fun n ↦ erealDcObj g (fun z ↦ (h z : EReal)) (x (ρ n + 1))) atTop
      (𝓝 (erealDcObj g (fun z ↦ (h z : EReal)) xstar)) := by
    have hsub_real : Tendsto
        (fun n ↦ (g (x (ρ n + 1))).toReal - h (x (ρ n + 1))) atTop
        (𝓝 ((g xstar).toReal - h xstar)) :=
      hg_succ_lim.sub (hh_cont.continuousAt.tendsto.comp hx_succ)
    have heq1 : (fun n ↦ erealDcObj g (fun z ↦ (h z : EReal)) (x (ρ n + 1))) =
        fun n ↦ (((g (x (ρ n + 1))).toReal - h (x (ρ n + 1)) : ℝ) : EReal) :=
      funext fun n ↦ by
        rw [erealDcObj_of_ne_top ((seq (ρ n)).g_ne_top hg),
          ← coe_sub_coe_eq_sub (hg.ne_bot _) ((seq (ρ n)).g_ne_top hg)
            (EReal.coe_ne_bot _) (EReal.coe_ne_top _), EReal.toReal_coe]
    have heq2 : erealDcObj g (fun z ↦ (h z : EReal)) xstar =
        (((g xstar).toReal - h xstar : ℝ) : EReal) := by
      rw [erealDcObj_of_ne_top hgxstar_top,
        ← coe_sub_coe_eq_sub (hg.ne_bot _) hgxstar_top
          (EReal.coe_ne_bot _) (EReal.coe_ne_top _), EReal.toReal_coe]
    rw [heq1, heq2]
    exact continuous_coe_real_ereal.continuousAt.tendsto.comp hsub_real
  obtain ⟨L, hL, _⟩ := tendsto_erealDcObj_of_isPrimalDualDCASequence hg_bot hg_lsc hg_conv hinf seq
  have hL_sub := hL.comp (tendsto_add_atTop_nat 1 |>.comp hρ.tendsto_atTop)
  have hLeq : (L : EReal) = erealDcObj g (fun z ↦ (h z : EReal)) xstar :=
    tendsto_nhds_unique hL_sub hobj_sub
  rwa [← hLeq]

end SubsequentialConvergence

/-! ### 4. Approximate DCA Subproblem Steps (`IsDCA2Step`) -/

section ApproximateDCA

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Approximate DCA subproblem step (inexact $\varepsilon$-approximate primal step; Le Thi &
Pham Dinh 2018): $y \in \partial h(x)$ and $x'$ is an $\varepsilon$-minimizer of the convexified
primal subproblem $z \mapsto g(z) - \langle y, z \rangle$, i.e.,
$g(x') - \langle y, x' \rangle \le \inf_z (g(z) - \langle y, z \rangle) + \varepsilon$. -/
@[expose] def IsDCA2Step (g h : H → EReal) (ε : ℝ) (x y x' : H) : Prop :=
  y ∈ subdifferential (innerₗ H) h x ∧
    g x' - (⟪y, x'⟫_ℝ : EReal) ≤ (⨅ z : H, (g z - (⟪y, z⟫_ℝ : EReal))) + (ε : EReal)

/-- Definitional unfolding of `IsDCA2Step`. -/
theorem isDCA2Step_def (g h : H → EReal) (ε : ℝ) (x y x' : H) :
    IsDCA2Step g h ε x y x' =
      (y ∈ subdifferential (innerₗ H) h x ∧
        g x' - (⟪y, x'⟫_ℝ : EReal) ≤
          (⨅ z : H, (g z - (⟪y, z⟫_ℝ : EReal))) + (ε : EReal)) := rfl

/-- Logical equivalence characterizing `IsDCA2Step`. -/
@[grind =] theorem isDCA2Step_iff {g h : H → EReal} {ε : ℝ} {x y x' : H} :
    IsDCA2Step g h ε x y x' ↔
      y ∈ subdifferential (innerₗ H) h x ∧
        g x' - (⟪y, x'⟫_ℝ : EReal) ≤
          (⨅ z : H, (g z - (⟪y, z⟫_ℝ : EReal))) + (ε : EReal) := Iff.rfl

/-- Projection onto the dual subgradient condition $y \in \partial h(x)$ of `IsDCA2Step`. -/
theorem IsDCA2Step.mem_subdifferential_h {g h : H → EReal} {ε : ℝ} {x y x' : H}
    (step : IsDCA2Step g h ε x y x') : y ∈ subdifferential (innerₗ H) h x := step.1

/-- Projection onto the $\varepsilon$-minimizer condition of `IsDCA2Step`. -/
theorem IsDCA2Step.subproblem_le {g h : H → EReal} {ε : ℝ} {x y x' : H}
    (step : IsDCA2Step g h ε x y x') :
    g x' - (⟪y, x'⟫_ℝ : EReal) ≤ (⨅ z : H, (g z - (⟪y, z⟫_ℝ : EReal))) + (ε : EReal) :=
  step.2

/-- Exact equivalence between an $\varepsilon = 0$ approximate DCA step (`IsDCA2Step`) and an
exact DCA step (`IsDCAStep`) when $g \in \Gamma_0(H)$ on a complete Hilbert space. -/
theorem isDCA2Step_zero_iff_isDCAStep [CompleteSpace H] {g h : H → EReal} (hg : InGamma0 g)
    {x y x' : H} : IsDCA2Step g h 0 x y x' ↔ IsDCAStep g h x y x' := by
  rw [isDCA2Step_iff, isDCAStep_iff,
    InGamma0.mem_subdifferential_fenchelConjugate_innerₗ_iff_isMinOn hg, isMinOn_univ_iff]
  simp only [EReal.coe_zero, add_zero]
  exact and_congr_right fun _ ↦ ⟨fun hle z ↦ hle.trans (iInf_le _ z), fun hle ↦ le_iInf hle⟩

/-- $\varepsilon$-Fenchel–Young characterization of an approximate DCA step (`IsDCA2Step`):
$g(x') + g^\star(y) \le \langle y, x' \rangle + \varepsilon$ whenever
$g^\star(y) \neq \pm\infty$. -/
theorem IsDCA2Step.add_fenchelConjugate_le {g h : H → EReal} {ε : ℝ} {x y x' : H}
    (hg_bot : ∀ z, g z ≠ ⊥) (hg_ne : ∃ z₀, g z₀ ≠ ⊤)
    (step : IsDCA2Step g h ε x y x') :
    fenchelConjugate (innerₗ H) g y ≠ ⊤ ∧
      g x' + fenchelConjugate (innerₗ H) g y ≤ (⟪y, x'⟫_ℝ : EReal) + (ε : EReal) := by
  have hiInf_eq : (⨅ z : H, (g z - (⟪y, z⟫_ℝ : EReal))) = -fenchelConjugate (innerₗ H) g y := by
    have hneg : ∀ z : H, -(((innerₗ H) z y : EReal) - g z) = g z - (⟪y, z⟫_ℝ : EReal) := fun z ↦ by
      rw [innerₗ_apply_apply, real_inner_comm z y]
      cases g z with
      | bot => rfl
      | top => rfl
      | coe r => simp [← EReal.coe_sub, ← EReal.coe_neg]
    refine le_antisymm ?_ (le_iInf fun z ↦ ?_)
    · rw [← neg_neg (⨅ z : H, (g z - (⟪y, z⟫_ℝ : EReal))), EReal.neg_le_neg_iff,
        TauCeti.fenchelConjugate_apply]
      refine iSup_le fun z ↦ ?_
      rw [← EReal.neg_le_neg_iff, hneg z, neg_neg]
      exact iInf_le (fun w : H ↦ g w - (⟪y, w⟫_ℝ : EReal)) z
    · rw [← EReal.neg_le_neg_iff, neg_neg, TauCeti.fenchelConjugate_apply]
      have hterm : ((innerₗ H) z y : EReal) - g z = -(g z - (⟪y, z⟫_ℝ : EReal)) := by
        rw [← hneg z, neg_neg]
      rw [← hterm]
      exact le_iSup (fun w : H ↦ ((innerₗ H) w y : EReal) - g w) z
  have hle := step.2
  rw [hiInf_eq] at hle
  obtain ⟨z₀, hz₀⟩ := hg_ne
  have hconj_bot : fenchelConjugate (innerₗ H) g y ≠ ⊥ :=
    TauCeti.fenchelConjugate_ne_bot (innerₗ H) hz₀ y
  have hconj_top : fenchelConjugate (innerₗ H) g y ≠ ⊤ := fun ht ↦ by
    rw [ht, EReal.neg_top, EReal.bot_add] at hle
    have hx'_bot : g x' - (⟪y, x'⟫_ℝ : EReal) ≠ ⊥ := by
      rw [sub_eq_add_neg, ← EReal.coe_neg]
      exact EReal.add_ne_bot_iff.mpr ⟨hg_bot x', EReal.coe_ne_bot _⟩
    exact hx'_bot (le_bot_iff.mp hle)
  refine ⟨hconj_top, ?_⟩
  have hgx'_top : g x' ≠ ⊤ := fun ht ↦ by
    rw [ht, EReal.top_sub_coe] at hle
    have hrhs : -fenchelConjugate (innerₗ H) g y + (ε : EReal) ≠ ⊤ := by
      rw [← EReal.coe_toReal hconj_top hconj_bot, ← EReal.coe_neg, ← EReal.coe_add]
      exact EReal.coe_ne_top _
    exact hrhs (top_le_iff.mp hle)
  rw [← EReal.coe_toReal hgx'_top (hg_bot x'), ← EReal.coe_toReal hconj_top hconj_bot] at hle ⊢
  rw [← EReal.coe_sub, ← EReal.coe_neg, ← EReal.coe_add, EReal.coe_le_coe_iff] at hle
  rw [← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff]
  linarith

/-- Descent bound for an $\varepsilon$-approximate DCA step (`IsDCA2Step`) when $h$ is
$\gamma_2$-strongly convex. -/
theorem erealDcObj_le_add_of_isDCA2Step {g h : H → EReal} {γ₂ ε : ℝ}
    (hg_bot : ∀ z, g z ≠ ⊥) (hh_sc : IsStronglyConvexWith γ₂ h)
    {x y x' : H} (step : IsDCA2Step g h ε x y x') :
    erealDcObj g h x' + ((((γ₂ / 2) * ‖x' - x‖ ^ 2 : ℝ) : EReal)) ≤
      erealDcObj g h x + (ε : EReal) := by
  rcases eq_or_ne (g x) ⊤ with hgx | hgx
  · rw [erealDcObj_eq_top_of_eq_top hgx, EReal.top_add_coe]; exact le_top
  · have hsub : g x' - (⟪y, x'⟫_ℝ : EReal) ≤ (g x - (⟪y, x⟫_ℝ : EReal)) + (ε : EReal) :=
      step.2.trans (add_le_add (iInf_le _ x) le_rfl)
    have hgx'_top : g x' ≠ ⊤ := fun ht ↦ by
      have hx_bot : g x - (⟪y, x⟫_ℝ : EReal) ≠ ⊤ := by
        rw [← EReal.coe_toReal hgx (hg_bot x), ← EReal.coe_sub]; exact EReal.coe_ne_top _
      rw [ht, EReal.top_sub_coe] at hsub
      exact EReal.add_ne_top hx_bot (EReal.coe_ne_top ε) (top_le_iff.mp hsub)
    rcases eq_or_ne (h x') ⊤ with hhx' | hhx'
    · have hbot : erealDcObj g h x' = ⊥ := by
        rw [erealDcObj_of_ne_top hgx'_top, hhx', sub_eq_add_neg, EReal.neg_top]
        exact EReal.add_bot _
      rw [hbot, EReal.bot_add]; exact bot_le
    · have hh_ineq := hh_sc.toReal_add_inner_add_sq_le step.1 hhx'
      have hx_h_bot := TauCeti.ne_bot_of_mem_subdifferential (innerₗ H) step.1
      have hx_h_top := TauCeti.ne_top_of_mem_subdifferential (innerₗ H) step.1
      have hx'_h_bot := TauCeti.apply_ne_bot_of_mem_subdifferential (innerₗ H) step.1 x'
      rw [← EReal.coe_toReal hgx'_top (hg_bot x'), ← EReal.coe_toReal hgx (hg_bot x),
        ← EReal.coe_sub, ← EReal.coe_sub, ← EReal.coe_add, EReal.coe_le_coe_iff] at hsub
      have hobj_x : erealDcObj g h x = (((g x).toReal - (h x).toReal : ℝ) : EReal) := by
        rw [erealDcObj_of_ne_top hgx, coe_sub_coe_eq_sub (hg_bot x) hgx hx_h_bot hx_h_top]
      have hobj_x' : erealDcObj g h x' = (((g x').toReal - (h x').toReal : ℝ) : EReal) := by
        rw [erealDcObj_of_ne_top hgx'_top, coe_sub_coe_eq_sub (hg_bot x') hgx'_top hx'_h_bot hhx']
      rw [hobj_x, hobj_x', ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff]
      have hin : ⟪x' - x, y⟫_ℝ = ⟪y, x'⟫_ℝ - ⟪y, x⟫_ℝ := by
        rw [inner_sub_left, real_inner_comm x' y, real_inner_comm x y]
      linarith

end ApproximateDCA

/-! ### 5. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

private lemma convexOn_norm_sq_eucl2 :
    ConvexOn ℝ Set.univ (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ 2) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  have h1 : ‖a • x + b • y‖ ^ 2 =
      a ^ 2 * ‖x‖ ^ 2 + 2 * a * b * ⟪x, y⟫_ℝ + b ^ 2 * ‖y‖ ^ 2 := by
    rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg ha,
      Real.norm_of_nonneg hb, real_inner_smul_left, real_inner_smul_right]
    ring
  have h2 : a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 - ‖a • x + b • y‖ ^ 2 = a * b * ‖x - y‖ ^ 2 := by
    rw [h1, norm_sub_sq_real]
    linear_combination (a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2) * hab.symm
  have hnn : 0 ≤ a * b * ‖x - y‖ ^ 2 := by positivity
  linarith

private lemma convexOn_abs_coord0_eucl2 :
    ConvexOn ℝ Set.univ (fun x : EuclideanSpace ℝ (Fin 2) ↦ |x 0|) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb _ ↦ ?_⟩
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  calc |a * x 0 + b * y 0| ≤ |a * x 0| + |b * y 0| := abs_add_le _ _
    _ = a * |x 0| + b * |y 0| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]

/-- Private 2D nonsmooth strongly convex DC program on `EuclideanSpace ℝ (Fin 2)` with
$g(x) = \|x\|^2$ and $h(x) = \frac{1}{2}\|x\|^2 + |x_0|$. -/
private noncomputable def dcaWitnessProgram : DCProgram (EuclideanSpace ℝ (Fin 2)) :=
  DCProgram.ofReal
    (fun x ↦ ‖x‖ ^ 2)
    (fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2 + |x 0|)
    convexOn_norm_sq_eucl2
    ((convexOn_norm_sq_eucl2.smul (by norm_num : (0 : ℝ) ≤ 1 / 2)).add convexOn_abs_coord0_eucl2)

private lemma dcaWitnessProgram_g :
    dcaWitnessProgram.g = fun x : EuclideanSpace ℝ (Fin 2) ↦ ((‖x‖ ^ 2 : ℝ) : EReal) := rfl

private lemma dcaWitnessProgram_h :
    dcaWitnessProgram.h =
      fun x : EuclideanSpace ℝ (Fin 2) ↦ (((1 / 2 : ℝ) * ‖x‖ ^ 2 + |x 0| : ℝ) : EReal) := rfl

private def eucl2Unit0 : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then (1 : ℝ) else 0)

private lemma eucl2Unit0_coord : eucl2Unit0 0 = 1 ∧ eucl2Unit0 1 = 0 := by
  simp [eucl2Unit0]

private lemma eucl2_inner_apply (x y : EuclideanSpace ℝ (Fin 2)) :
    ⟪x, y⟫_ℝ = x 0 * y 0 + x 1 * y 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp only [Real.inner_apply]

private lemma eucl2_norm_sq (x : EuclideanSpace ℝ (Fin 2)) :
    ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
  simp [Real.norm_eq_abs, sq_abs]

/-- Concrete 2D primal DCA trajectory on `dcaWitnessProgram` starting at `(3, 2)`:
$x_k = (1 + 2^{1-k}, 2^{1-k})$. -/
private noncomputable def dcaWitnessPrimal (k : ℕ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then 1 + 2 * ((1 / 2 : ℝ) ^ k) else 2 * ((1 / 2 : ℝ) ^ k))

/-- Concrete 2D dual DCA trajectory on `dcaWitnessProgram`:
$y_k = (2 + 2^{1-k}, 2^{1-k})$. -/
private noncomputable def dcaWitnessDual (k : ℕ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then 2 + 2 * ((1 / 2 : ℝ) ^ k) else 2 * ((1 / 2 : ℝ) ^ k))

private lemma dcaWitnessPrimal_coord (k : ℕ) :
    dcaWitnessPrimal k 0 = 1 + 2 * ((1 / 2 : ℝ) ^ k) ∧
      dcaWitnessPrimal k 1 = 2 * ((1 / 2 : ℝ) ^ k) := by
  simp [dcaWitnessPrimal]

private lemma dcaWitnessDual_coord (k : ℕ) :
    dcaWitnessDual k 0 = 2 + 2 * ((1 / 2 : ℝ) ^ k) ∧
      dcaWitnessDual k 1 = 2 * ((1 / 2 : ℝ) ^ k) := by
  simp [dcaWitnessDual]

/-- `(dcaWitnessPrimal, dcaWitnessDual)` is a genuine DCA sequence for the strongly convex
nonsmooth 2D DC program `dcaWitnessProgram`. -/
private theorem isPrimalDualDCASequence_dcaWitness :
    IsPrimalDualDCASequence dcaWitnessProgram.g dcaWitnessProgram.h dcaWitnessPrimal
      dcaWitnessDual := by
  intro k
  have hk0 := dcaWitnessPrimal_coord k
  have hk1 := dcaWitnessPrimal_coord (k + 1)
  have hyk := dcaWitnessDual_coord k
  have hpos : 0 < dcaWitnessPrimal k 0 := by
    rw [hk0.1]; positivity
  refine ⟨?_, ?_⟩
  · rw [dcaWitnessProgram_h, TauCeti.mem_subdifferential_coe_iff]
    intro z
    rw [innerₗ_apply_apply, eucl2_inner_apply, eucl2_norm_sq, eucl2_norm_sq,
      PiLp.sub_apply, PiLp.sub_apply, hk0.1, hk0.2, hyk.1, hyk.2,
      abs_of_pos (by linarith : 0 < 1 + 2 * (1 / 2 : ℝ) ^ k)]
    have hsign : z 0 ≤ |z 0| := le_abs_self (z 0)
    nlinarith [sq_nonneg (z 0 - (1 + 2 * (1 / 2 : ℝ) ^ k)), sq_nonneg (z 1 - 2 * (1 / 2 : ℝ) ^ k)]
  · have hg_in : InGamma0 dcaWitnessProgram.g :=
      ⟨⟨dcaWitnessProgram.g_ne_bot, 0, by rw [dcaWitnessProgram_g]; simp⟩, by
        rw [dcaWitnessProgram_g]
        exact (continuous_coe_real_ereal.comp (continuous_norm.pow 2)).lowerSemicontinuous,
        dcaWitnessProgram.convex_epigraph_g⟩
    rw [hg_in.mem_subdifferential_fenchelConjugate_iff, dcaWitnessProgram_g,
      TauCeti.mem_subdifferential_coe_iff]
    intro z
    rw [innerₗ_apply_apply, eucl2_inner_apply, eucl2_norm_sq, eucl2_norm_sq,
      PiLp.sub_apply, PiLp.sub_apply, hk1.1, hk1.2, hyk.1, hyk.2]
    have hpow : (1 / 2 : ℝ) ^ k = 2 * (1 / 2 : ℝ) ^ (k + 1) := by
      rw [pow_succ]; ring
    rw [hpow]
    nlinarith [sq_nonneg (z 0 - (1 + 2 * (1 / 2 : ℝ) ^ (k + 1))),
      sq_nonneg (z 1 - 2 * (1 / 2 : ℝ) ^ (k + 1))]

/-- Exact objective formula along the 2D witness trajectory:
`erealDcObj dcaWitnessProgram.g dcaWitnessProgram.h (dcaWitnessPrimal k) = -1/2 + 4 * (1/4)^k`,
giving strict objective descent at every step. -/
private theorem erealDcObj_dcaWitness_strictAnti :
    StrictAnti
      (fun k ↦ erealDcObj dcaWitnessProgram.g dcaWitnessProgram.h (dcaWitnessPrimal k)) := by
  have hval (k : ℕ) : erealDcObj dcaWitnessProgram.g dcaWitnessProgram.h (dcaWitnessPrimal k) =
      ((-(1 / 2 : ℝ) + 4 * ((1 / 4 : ℝ) ^ k) : ℝ) : EReal) := by
    have hk := dcaWitnessPrimal_coord k
    rw [dcaWitnessProgram_g, dcaWitnessProgram_h, erealDcObj_coe_coe, EReal.coe_eq_coe_iff,
      eucl2_norm_sq, hk.1, hk.2, abs_of_pos (by positivity : 0 < 1 + 2 * (1 / 2 : ℝ) ^ k)]
    have hsq : ((1 / 2 : ℝ) ^ k) ^ 2 = (1 / 4 : ℝ) ^ k := by
      rw [← pow_mul, mul_comm k 2, pow_mul]; norm_num
    linarith [hsq]
  refine strictAnti_nat_of_succ_lt fun k ↦ ?_
  rw [hval (k + 1), hval k, EReal.coe_lt_coe_iff, pow_succ]
  have hp : 0 < (1 / 4 : ℝ) ^ k := by positivity
  linarith

/-- The 2D strongly convex witness trajectory converges to the global minimizer and critical
point `(1, 0)`. -/
private theorem tendsto_dcaWitness_e0 :
    let e₀ : EuclideanSpace ℝ (Fin 2) :=
      WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then (1 : ℝ) else 0)
    Tendsto dcaWitnessPrimal atTop (𝓝 e₀) ∧
      IsDCCritical dcaWitnessProgram.g dcaWitnessProgram.h e₀ := by
  dsimp only
  change Tendsto dcaWitnessPrimal atTop (𝓝 eucl2Unit0) ∧
    IsDCCritical dcaWitnessProgram.g dcaWitnessProgram.h eucl2Unit0
  have hpow : Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hlim0 : Tendsto (fun k : ℕ ↦ dcaWitnessPrimal k 0) atTop (𝓝 (eucl2Unit0 0)) := by
    have heq : (fun k : ℕ ↦ dcaWitnessPrimal k 0) = fun k ↦ 1 + 2 * ((1 / 2 : ℝ) ^ k) :=
      funext fun k ↦ (dcaWitnessPrimal_coord k).1
    rw [heq, eucl2Unit0_coord.1]
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add (hpow.const_mul 2)
  have hlim1 : Tendsto (fun k : ℕ ↦ dcaWitnessPrimal k 1) atTop (𝓝 (eucl2Unit0 1)) := by
    have heq : (fun k : ℕ ↦ dcaWitnessPrimal k 1) = fun k ↦ 2 * ((1 / 2 : ℝ) ^ k) :=
      funext fun k ↦ (dcaWitnessPrimal_coord k).2
    rw [heq, eucl2Unit0_coord.2]
    simpa using hpow.const_mul 2
  have hlim : Tendsto dcaWitnessPrimal atTop (𝓝 eucl2Unit0) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hsq : Tendsto (fun k ↦ ‖dcaWitnessPrimal k - eucl2Unit0‖ ^ 2) atTop (𝓝 0) := by
      have heq : (fun k ↦ ‖dcaWitnessPrimal k - eucl2Unit0‖ ^ 2) =
          fun k ↦ (dcaWitnessPrimal k 0 - eucl2Unit0 0) ^ 2 +
            (dcaWitnessPrimal k 1 - eucl2Unit0 1) ^ 2 := funext fun k ↦ by
        rw [eucl2_norm_sq]; simp [PiLp.sub_apply]
      rw [heq]
      simpa using ((hlim0.sub_const (eucl2Unit0 0)).pow 2).add
        ((hlim1.sub_const (eucl2Unit0 1)).pow 2)
    simpa [Real.sqrt_sq (norm_nonneg _)] using hsq.sqrt
  have hcrit : IsDCCritical dcaWitnessProgram.g dcaWitnessProgram.h eucl2Unit0 := by
    refine ⟨(2 : ℝ) • eucl2Unit0, ?_, ?_⟩
    · rw [dcaWitnessProgram_g, TauCeti.mem_subdifferential_coe_iff]
      intro z
      rw [innerₗ_apply_apply, eucl2_inner_apply, eucl2_norm_sq, eucl2_norm_sq]
      simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, eucl2Unit0_coord.1,
        eucl2Unit0_coord.2, mul_one, mul_zero, one_pow, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, add_zero]
      nlinarith [sq_nonneg (z 0 - 1), sq_nonneg (z 1)]
    · rw [dcaWitnessProgram_h, TauCeti.mem_subdifferential_coe_iff]
      intro z
      rw [innerₗ_apply_apply, eucl2_inner_apply, eucl2_norm_sq, eucl2_norm_sq]
      simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, eucl2Unit0_coord.1,
        eucl2Unit0_coord.2, mul_one, mul_zero, one_pow, abs_one, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, add_zero]
      have hsign : z 0 ≤ |z 0| := le_abs_self (z 0)
      nlinarith [sq_nonneg (z 0 - 1), sq_nonneg (z 1)]
  exact ⟨hlim, hcrit⟩

/-- Sharpness witness for `LowerSemicontinuous g` in DCA descent: there exist convex proper
functions `g, h : ℝ → EReal` with `h` $1$-strongly convex and a valid `IsDCAStep g h 1 0 0` for
which the DC objective strictly increases from `0` to `1 / 2` because `g` fails lower
semicontinuity at `0`. -/
theorem exists_erealDcObj_lt_of_not_lsc_isDCAStep :
    ∃ (g h : ℝ → EReal) (x y x' : ℝ),
      (∀ z, g z ≠ ⊥) ∧ Convex ℝ {p : ℝ × ℝ | g p.1 ≤ p.2} ∧ ¬ LowerSemicontinuous g ∧
      IsStronglyConvexWith 0 g ∧ IsStronglyConvexWith 1 h ∧
      IsDCAStep g h x y x' ∧ erealDcObj g h x < erealDcObj g h x' := by
  classical
  let g : ℝ → EReal := fun z ↦ if z < 0 then ⊤ else if z = 0 then ((1 : ℝ) : EReal) else 0
  let h : ℝ → EReal := fun z ↦ (((1 / 2 : ℝ) * (z - 1) ^ 2 : ℝ) : EReal)
  have hg_bot : ∀ z, g z ≠ ⊥ := fun z ↦ by
    dsimp only [g]; split_ifs
    · exact top_ne_bot
    · exact EReal.coe_ne_bot _
    · exact EReal.coe_ne_bot _
  have hg_conv : Convex ℝ {p : ℝ × ℝ | g p.1 ≤ p.2} := by
    intro ⟨x₁, t₁⟩ h₁ ⟨x₂, t₂⟩ h₂ a b ha hb hab
    simp only [mem_ofPred_eq, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at h₁ h₂ ⊢
    have hx₁ : 0 ≤ x₁ ∧ (if x₁ = 0 then (1 : ℝ) else 0) ≤ t₁ := by
      dsimp only [g] at h₁
      split_ifs at h₁ with hn h0
      · exact absurd (top_le_iff.mp h₁) (EReal.coe_ne_top _)
      · rw [EReal.coe_le_coe_iff] at h₁
        exact ⟨le_of_eq h0.symm, by simpa [h0] using h₁⟩
      · rw [← EReal.coe_zero, EReal.coe_le_coe_iff] at h₁
        exact ⟨not_lt.mp hn, by simpa [h0] using h₁⟩
    have hx₂ : 0 ≤ x₂ ∧ (if x₂ = 0 then (1 : ℝ) else 0) ≤ t₂ := by
      dsimp only [g] at h₂
      split_ifs at h₂ with hn h0
      · exact absurd (top_le_iff.mp h₂) (EReal.coe_ne_top _)
      · rw [EReal.coe_le_coe_iff] at h₂
        exact ⟨le_of_eq h0.symm, by simpa [h0] using h₂⟩
      · rw [← EReal.coe_zero, EReal.coe_le_coe_iff] at h₂
        exact ⟨not_lt.mp hn, by simpa [h0] using h₂⟩
    have hnn : 0 ≤ a * x₁ + b * x₂ := add_nonneg (mul_nonneg ha hx₁.1) (mul_nonneg hb hx₂.1)
    dsimp only [g]
    rw [ite_eq_right_iff.mpr fun hlt ↦ absurd hnn (not_le.mpr hlt)]
    split_ifs with h0
    · have hzero : (1 : ℝ) ≤ a * t₁ + b * t₂ := by
        rcases eq_or_lt_of_le ha with rfl | ha_pos
        · have hb1 : b = 1 := by linarith
          subst hb1
          simp only [zero_mul, zero_add, one_mul] at h0 ⊢
          simpa [h0] using hx₂.2
        · have hx₁_0 : x₁ = 0 := by nlinarith [mul_nonneg hb hx₂.1]
          rcases eq_or_lt_of_le hb with rfl | hb_pos
          · have ha1 : a = 1 := by linarith
            subst ha1
            simpa [hx₁_0] using hx₁.2
          · have hx₂_0 : x₂ = 0 := by nlinarith [mul_nonneg ha hx₁.1]
            simp only [hx₁_0, hx₂_0, ↓reduceIte] at hx₁ hx₂
            nlinarith [mul_le_mul_of_nonneg_left hx₁.2 ha, mul_le_mul_of_nonneg_left hx₂.2 hb]
      exact EReal.coe_le_coe_iff.mpr hzero
    · have h0' : 0 ≤ a * t₁ + b * t₂ := by
        have ht₁ : 0 ≤ t₁ := le_trans (by split_ifs <;> norm_num) hx₁.2
        have ht₂ : 0 ≤ t₂ := le_trans (by split_ifs <;> norm_num) hx₂.2
        exact add_nonneg (mul_nonneg ha ht₁) (mul_nonneg hb ht₂)
      exact EReal.coe_le_coe_iff.mpr h0'
  have hg0 : g 0 = ((1 : ℝ) : EReal) := by
    dsimp only [g]; split_ifs <;> [linarith; rfl; contradiction]
  have hg1 : g 1 = 0 := by
    dsimp only [g]; split_ifs <;> [linarith; linarith; rfl]
  have hg_not_lsc : ¬ LowerSemicontinuous g := by
    intro hlsc
    have hlt0 : ((1 / 2 : ℝ) : EReal) < g 0 := by
      rw [hg0, EReal.coe_lt_coe_iff]; norm_num
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (hlsc 0 ((1 / 2 : ℝ) : EReal) hlt0)
    have hmem : δ / 2 ∈ ball (0 : ℝ) δ := by
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos (half_pos hδ)]
      linarith
    have hlt := hball hmem
    have hval : g (δ / 2) = 0 := by
      dsimp only [g]; split_ifs <;> [linarith; linarith; rfl]
    change ((1 / 2 : ℝ) : EReal) < g (δ / 2) at hlt
    rw [hval, ← EReal.coe_zero, EReal.coe_lt_coe_iff] at hlt
    linarith
  have hh_sc : IsStronglyConvexWith 1 h := by
    rw [isStronglyConvexWith_coe_iff, strongConvexOn_iff_convex]
    refine ⟨convex_univ, fun x _ y _ a b _ _ hab ↦ ?_⟩
    simp only [Real.norm_eq_abs, sq_abs, smul_eq_mul]
    have hx : (1 / 2 : ℝ) * (x - 1) ^ 2 - 1 / 2 * x ^ 2 = -x + 1 / 2 := by ring
    have hy : (1 / 2 : ℝ) * (y - 1) ^ 2 - 1 / 2 * y ^ 2 = -y + 1 / 2 := by ring
    have hz : (1 / 2 : ℝ) * (a * x + b * y - 1) ^ 2 - 1 / 2 * (a * x + b * y) ^ 2 =
        -(a * x + b * y) + 1 / 2 := by ring
    rw [hx, hy, hz]
    linarith [hab]
  have hconj_0 : fenchelConjugate (innerₗ ℝ) g 0 = 0 := by
    refine le_antisymm (TauCeti.fenchelConjugate_le (innerₗ ℝ) fun z ↦ ?_) ?_
    · dsimp only [g]
      split_ifs <;> simp
    · simpa [hg1] using TauCeti.sub_le_fenchelConjugate (innerₗ ℝ) g 1 0
  have hconj_le : ∀ y : ℝ, y ≤ 0 → fenchelConjugate (innerₗ ℝ) g y = 0 := fun y hy ↦ by
    refine le_antisymm (TauCeti.fenchelConjugate_le (innerₗ ℝ) fun z ↦ ?_) ?_
    · simp only [innerₗ_apply_apply, Real.inner_apply]
      dsimp only [g]
      split_ifs with hz0 hz1
      · simp
      · subst hz1; simp
      · rw [sub_zero, ← EReal.coe_zero, EReal.coe_le_coe_iff]
        have hznn : 0 ≤ z := not_lt.mp hz0
        exact mul_nonpos_of_nonneg_of_nonpos hznn hy
    · have hlim : Tendsto (fun n : ℕ ↦ ((1 / ((n : ℝ) + 1) * y : ℝ) : EReal))
          atTop (𝓝 (0 : EReal)) := by
        have h0 : Tendsto (fun n : ℕ ↦ (1 / ((n : ℝ) + 1)) * y) atTop (𝓝 (0 * y)) :=
          (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const y
        rw [zero_mul] at h0
        have h1 : Tendsto (fun n : ℕ ↦ (((1 / ((n : ℝ) + 1)) * y : ℝ) : EReal))
            atTop (𝓝 ((0 : ℝ) : EReal)) :=
          continuous_coe_real_ereal.continuousAt.tendsto.comp h0
        simpa using h1
      refine le_of_tendsto hlim (Eventually.of_forall fun n ↦ ?_)
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      have hg_val : g (1 / ((n : ℝ) + 1)) = 0 := by
        dsimp only [g]
        rw [ite_eq_right_iff.mpr fun hlt' ↦ absurd hpos (not_lt.mpr hlt'.le),
          ite_eq_right_iff.mpr fun heq ↦ absurd heq hpos.ne']
      simpa only [hg_val, sub_zero, innerₗ_apply_apply, Real.inner_apply] using
        TauCeti.sub_le_fenchelConjugate (innerₗ ℝ) g (1 / ((n : ℝ) + 1)) y
  have hstep : IsDCAStep g h 1 0 0 := by
    refine ⟨?_, ?_⟩
    · rw [TauCeti.mem_subdifferential_coe_iff]
      intro z
      simp only [innerₗ_apply_apply, Real.inner_apply, mul_zero, sub_self, ne_eq,
        OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
      positivity
    · rw [TauCeti.mem_subdifferential_iff]
      refine ⟨hconj_0 ▸ EReal.coe_ne_bot 0, hconj_0 ▸ EReal.coe_ne_top 0, fun y ↦ ?_⟩
      rw [hconj_0]
      simp only [innerₗ_apply_apply, Real.inner_apply, mul_zero, EReal.coe_zero, add_zero]
      rcases le_or_gt y 0 with hy | hy
      · rw [hconj_le y hy]
      · have h2 : (1 : EReal) ≤ fenchelConjugate (innerₗ ℝ) g y := by
          have hp : 0 < 1 / y := one_div_pos.mpr hy
          have hg2 : g (1 / y) = 0 := by
            dsimp only [g]
            rw [ite_eq_right_iff.mpr fun hlt' ↦ absurd hp (not_lt.mpr hlt'.le),
              ite_eq_right_iff.mpr fun heq ↦ absurd heq hp.ne']
          have hsub := TauCeti.sub_le_fenchelConjugate (innerₗ ℝ) g (1 / y) y
          rw [hg2, innerₗ_apply_apply, Real.inner_apply, one_div_mul_cancel hy.ne', sub_zero]
            at hsub
          simpa using hsub
        exact (by norm_num : (0 : EReal) ≤ 1).trans h2
  have hobj_lt : erealDcObj g h 1 < erealDcObj g h 0 := by
    have h1 : erealDcObj g h 1 = (0 : EReal) := by
      rw [erealDcObj_of_ne_top (by rw [hg1]; exact EReal.coe_ne_top 0), hg1]
      dsimp only [h]; norm_num
    have h0 : erealDcObj g h 0 = ((1 / 2 : ℝ) : EReal) := by
      rw [erealDcObj_of_ne_top (by rw [hg0]; exact EReal.coe_ne_top 1), hg0]
      dsimp only [h]
      rw [← EReal.coe_sub, EReal.coe_eq_coe_iff]
      norm_num
    rw [h1, h0, ← EReal.coe_zero, EReal.coe_lt_coe_iff]
    norm_num
  exact ⟨g, h, 1, 0, 0, hg_bot, hg_conv, hg_not_lsc,
    VariationalAnalysis.isStronglyConvexWith_zero_iff.mpr hg_conv, hh_sc, hstep, hobj_lt⟩

end Witnesses

end PaperLib.Optimization
