module

public import PaperLib.Optimization.FirstOrder.StripeProjection.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint

import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.InnerProductSpace.Convex
import Mathlib.Data.Finset.Card

/-!
# RESESOP-Kaczmarz Algorithm for Inexact Multi-Subproblem Linear Systems

This module formalizes the discrepancy-controlled RESESOP-Kaczmarz algorithm for consistent systems
of `Nτ ≥ 1` bounded linear operator equations `A i c = v i` (`i : Fin Nτ`) in real Hilbert spaces
with deterministic forward-operator perturbations `‖A i - Aη i‖ ≤ η i`, right-hand-side noise
bounds `‖v i - vδ i‖ ≤ δ i`, an a priori solution-norm bound `‖cStar‖ ≤ ρ`, a discrepancy
threshold `τ > 1`, optional projection onto a nonempty closed convex constraint set `K ⊆ H`, and
finite stripe-history index sets `J n ⊆ Finset.Iic n` containing `n`.

## Main declarations

* `PaperLib.Optimization.norm_perturbed_apply_sub_le`,
  `PaperLib.Optimization.exists_norm_perturbed_apply_sub_eq`: combined operator-and-data
  discrepancy bound `‖Aη c - vδ‖ ≤ η * ρ + δ` and exact sharpness witness for all
  nonnegative `(η, δ, ρ)`.
* `PaperLib.Optimization.resesopModIdx`, `PaperLib.Optimization.resesopDir`,
  `PaperLib.Optimization.resesopCenter`, `PaperLib.Optimization.resesopWidth`,
  `PaperLib.Optimization.resesopStripe`, `PaperLib.Optimization.resesopStripeInter`,
  `PaperLib.Optimization.resesopIter`, `PaperLib.Optimization.resesopTilde`: cyclic subproblem
  index, adjoint-residual search directions, stripe centers and half-widths, finite stripe
  intersections, and the recursive two-stage RESESOP-Kaczmarz sequence `(c_{(n)}, c~_{(n)})`.
* `PaperLib.Optimization.resesopCenter_eq_inner_dir_sub_norm_sq`,
  `PaperLib.Optimization.not_mem_resesopStripe_of_active`,
  `PaperLib.Optimization.resesopTilde_singleton_eq`: algebraic stripe-center identity, strict
  non-membership on active steps, and closed-form single-stripe update.
* `PaperLib.Optimization.mem_resesopStripe_of_sol`,
  `PaperLib.Optimization.mem_resesopStripeInter_of_sol`,
  `PaperLib.Optimization.resesopDir_ne_zero_of_active`,
  `PaperLib.Optimization.opNorm_pos_of_active`: universal stripe containment of every
  `ρ`-bounded exact solution and active-step nondegeneracy.
* `PaperLib.Optimization.norm_resesopIter_succ_sub_sq_add_le`,
  `PaperLib.Optimization.sum_norm_resesopIter_sub_sq_le`,
  `PaperLib.Optimization.summable_norm_resesopIter_sub_sq`: two-stage Pythagorean Fejér
  monotonicity and square-summability of step displacements.
* `PaperLib.Optimization.norm_resesopResidual_sub_le_opNorm_mul`,
  `PaperLib.Optimization.card_active_finset_le`,
  `PaperLib.Optimization.exists_resesopIter_eq_const_and_norm_le`,
  `PaperLib.Optimization.exists_resesopIter_eq_const_and_norm_le_of_mem`: active-step residual
  lower bound and quantitative finite-step termination at a discrepancy-feasible point of `K`.
* `PaperLib.Optimization.summable_norm_resesopResidual_sq_exact`,
  `PaperLib.Optimization.tendsto_norm_resesopResidual_exact`,
  `PaperLib.Optimization.tendsto_norm_apply_resesopIter_sub_exact`: square-summable residual
  decay and full subproblem residual convergence to `0` in the exact-data regime `η = δ = 0`.

## References

* F. Schöpfer and T. Schuster, *Fast regularizing sequential subspace optimization in Banach
  spaces*, Inverse Problems 25 (2009), 015013.
* T. Strohmer and R. Vershynin, *A randomized Kaczmarz algorithm with exponential convergence*,
  J. Fourier Anal. Appl. 15 (2009), 262–278.
* S. Agmon, *The relaxation method for linear inequalities*, Canad. J. Math. 6 (1954), 382–392.
* H. W. Engl, M. Hanke, and A. Neubauer, *Regularization of Inverse Problems*, Kluwer Academic
  Publishers, 1996.
* A. Cegielski, *Iterative Methods for Fixed Point Problems in Hilbert Spaces*, Lecture Notes in
  Mathematics 2057, Springer, 2012.
-/

public section

noncomputable section

open Filter Metric Set PaperLib.InnerProductSpace
open scoped InnerProductSpace Topology

namespace PaperLib.Optimization

/-! ### 1. Combined operator-and-data discrepancy bound -/

section DiscrepancyBound

/-- **Combined operator-and-data residual bound**: if `A c = v`, `‖A - Aη‖ ≤ η`, `‖v - vδ‖ ≤ δ`,
and `‖c‖ ≤ ρ`, then `‖Aη c - vδ‖ ≤ η * ρ + δ`. -/
theorem norm_perturbed_apply_sub_le
    {H Y : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (A Aη : H →L[ℝ] Y) (v vδ : Y) (c : H) {η δ ρ : ℝ}
    (hsol : A c = v) (hA : ‖A - Aη‖ ≤ η) (hv : ‖v - vδ‖ ≤ δ) (hc : ‖c‖ ≤ ρ) :
    ‖Aη c - vδ‖ ≤ η * ρ + δ := by
  have hη : 0 ≤ η := (norm_nonneg _).trans hA
  have hdecomp : Aη c - vδ = (Aη - A) c + (v - vδ) := by
    simp only [sub_apply, ← hsol]
    abel
  calc
    ‖Aη c - vδ‖ = ‖(Aη - A) c + (v - vδ)‖ := by rw [hdecomp]
    _ ≤ ‖(Aη - A) c‖ + ‖v - vδ‖ := norm_add_le _ _
    _ ≤ ‖Aη - A‖ * ‖c‖ + ‖v - vδ‖ := add_le_add (ContinuousLinearMap.le_opNorm _ _) le_rfl
    _ = ‖A - Aη‖ * ‖c‖ + ‖v - vδ‖ := by rw [norm_sub_rev]
    _ ≤ η * ‖c‖ + δ := add_le_add (mul_le_mul_of_nonneg_right hA (norm_nonneg c)) hv
    _ ≤ η * ρ + δ := add_le_add (mul_le_mul_of_nonneg_left hc hη) le_rfl

/-- **Sharpness of `norm_perturbed_apply_sub_le`**: for any `η ≥ 0`, `δ ≥ 0`, and `ρ ≥ 0`, there
exist bounded operators and vectors on `ℝ` attaining `‖Aη c - vδ‖ = η * ρ + δ`. -/
theorem exists_norm_perturbed_apply_sub_eq
    {η δ ρ : ℝ} (hη : 0 ≤ η) (hδ : 0 ≤ δ) (hρ : 0 ≤ ρ) :
    ∃ (A Aη : ℝ →L[ℝ] ℝ) (v vδ c : ℝ),
      A c = v ∧ ‖A - Aη‖ = η ∧ ‖v - vδ‖ = δ ∧ ‖c‖ = ρ ∧ ‖Aη c - vδ‖ = η * ρ + δ := by
  refine ⟨ContinuousLinearMap.id ℝ ℝ, (1 + η) • ContinuousLinearMap.id ℝ ℝ,
    ρ, ρ - δ, ρ, rfl, ?_, ?_, ?_, ?_⟩
  · have hsub : ContinuousLinearMap.id ℝ ℝ - (1 + η) • ContinuousLinearMap.id ℝ ℝ =
        (-η) • ContinuousLinearMap.id ℝ ℝ := by
      ext
      simp
    rw [hsub, norm_smul, ContinuousLinearMap.norm_id, Real.norm_eq_abs, abs_neg,
      abs_of_nonneg hη, mul_one]
  · simp only [sub_sub_cancel, Real.norm_eq_abs, abs_of_nonneg hδ]
  · simp only [Real.norm_eq_abs, abs_of_nonneg hρ]
  · simp only [smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul, Real.norm_eq_abs]
    have hval : (1 + η) * ρ - (ρ - δ) = η * ρ + δ := by ring
    rw [hval, abs_of_nonneg (add_nonneg (mul_nonneg hη hρ) hδ)]

end DiscrepancyBound

/-! ### 2. Modular indices, RESESOP stripes, and recursive iteration -/

section Definitions

/-- Cyclic subproblem index `[n] = n % Nτ` in `Fin Nτ`. -/
@[expose] def resesopModIdx (Nτ : ℕ) [NeZero Nτ] (n : ℕ) : Fin Nτ :=
  ⟨n % Nτ, Nat.mod_lt n (NeZero.pos Nτ)⟩

/-- Defining formula for `PaperLib.Optimization.resesopModIdx`. -/
theorem resesopModIdx_def (Nτ : ℕ) [NeZero Nτ] (n : ℕ) :
    resesopModIdx Nτ n = ⟨n % Nτ, Nat.mod_lt n (NeZero.pos Nτ)⟩ :=
  rfl

/-- Underlying natural value of `PaperLib.Optimization.resesopModIdx`. -/
@[simp, grind =]
theorem resesopModIdx_val (Nτ : ℕ) [NeZero Nτ] (n : ℕ) :
    (resesopModIdx Nτ n).val = n % Nτ :=
  rfl

/-- Cyclic invariance of `resesopModIdx` under adding multiples of `Nτ`. -/
@[simp]
theorem resesopModIdx_add_mul (Nτ : ℕ) [NeZero Nτ] (n m : ℕ) :
    resesopModIdx Nτ (n + m * Nτ) = resesopModIdx Nτ n := by
  ext
  simp [Nat.add_mul_mod_self_right]

/-- Cyclic invariance of `resesopModIdx` under adding multiples of `Nτ` on the left. -/
@[simp]
theorem resesopModIdx_mul_add (Nτ : ℕ) [NeZero Nτ] (m n : ℕ) :
    resesopModIdx Nτ (m * Nτ + n) = resesopModIdx Nτ n := by
  ext
  rw [resesopModIdx_val, resesopModIdx_val, Nat.mul_add_mod_self_right]

/-- Every subproblem index `i : Fin Nτ` is visited within any block of `Nτ` consecutive steps. -/
theorem exists_resesopModIdx_eq (Nτ : ℕ) [NeZero Nτ] (n₀ : ℕ) (i : Fin Nτ) :
    ∃ k < Nτ, resesopModIdx Nτ (n₀ + k) = i := by
  have hpos : 0 < Nτ := NeZero.pos Nτ
  refine ⟨(i.val + Nτ - n₀ % Nτ) % Nτ, Nat.mod_lt _ hpos, ?_⟩
  ext
  rw [resesopModIdx_val]
  have hle : n₀ % Nτ ≤ i.val + Nτ := (Nat.mod_lt n₀ hpos).le.trans (Nat.le_add_left Nτ i.val)
  rw [Nat.add_mod_mod, ← Nat.mod_add_mod, Nat.add_sub_cancel' hle, Nat.add_mod_right,
    Nat.mod_eq_of_lt i.isLt]

section StripeParams

variable {H Y : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

/-- Adjoint-residual search direction `A.adjoint (A c - v)` for a subproblem `(A, v)` at `c`. -/
@[expose] def resesopDir (A : H →L[ℝ] Y) (v : Y) (c : H) : H :=
  A.adjoint (A c - v)

/-- Defining formula for `PaperLib.Optimization.resesopDir`. -/
theorem resesopDir_def (A : H →L[ℝ] Y) (v : Y) (c : H) :
    resesopDir A v c = A.adjoint (A c - v) :=
  rfl

/-- Stripe center `⟪A c - v, v⟫_ℝ` for a subproblem `(A, v)` at `c`. -/
@[expose] def resesopCenter (A : H →L[ℝ] Y) (v : Y) (c : H) : ℝ :=
  ⟪A c - v, v⟫_ℝ

omit [CompleteSpace H] [CompleteSpace Y] in
/-- Defining formula for `PaperLib.Optimization.resesopCenter`. -/
theorem resesopCenter_def (A : H →L[ℝ] Y) (v : Y) (c : H) :
    resesopCenter A v c = ⟪A c - v, v⟫_ℝ :=
  rfl

/-- Stripe half-width `(η * ρ + δ) * ‖A c - v‖` for a subproblem `(A, v)` at `c`. -/
@[expose] def resesopWidth (A : H →L[ℝ] Y) (v : Y) (η δ ρ : ℝ) (c : H) : ℝ :=
  (η * ρ + δ) * ‖A c - v‖

omit [CompleteSpace H] [CompleteSpace Y] in
/-- Defining formula for `PaperLib.Optimization.resesopWidth`. -/
theorem resesopWidth_def (A : H →L[ℝ] Y) (v : Y) (η δ ρ : ℝ) (c : H) :
    resesopWidth A v η δ ρ c = (η * ρ + δ) * ‖A c - v‖ :=
  rfl

/-- Closed stripe `stripe (resesopDir A v c) (resesopCenter A v c) (resesopWidth A v η δ ρ c)`
associated with subproblem `(A, v)` at point `c`. -/
@[expose] def resesopStripe (A : H →L[ℝ] Y) (v : Y) (η δ ρ : ℝ) (c : H) : Set H :=
  stripe (resesopDir A v c) (resesopCenter A v c) (resesopWidth A v η δ ρ c)

/-- Defining formula for `PaperLib.Optimization.resesopStripe`. -/
theorem resesopStripe_def (A : H →L[ℝ] Y) (v : Y) (η δ ρ : ℝ) (c : H) :
    resesopStripe A v η δ ρ c =
      stripe (resesopDir A v c) (resesopCenter A v c) (resesopWidth A v η δ ρ c) :=
  rfl

/-- Membership characterization for `PaperLib.Optimization.resesopStripe`. -/
@[simp, grind =]
theorem mem_resesopStripe_iff {A : H →L[ℝ] Y} {v : Y} {η δ ρ : ℝ} {c x : H} :
    x ∈ resesopStripe A v η δ ρ c ↔
      |⟪resesopDir A v c, x⟫_ℝ - resesopCenter A v c| ≤ resesopWidth A v η δ ρ c :=
  Iff.rfl

/-- Every `resesopStripe` is closed in `H`. -/
theorem isClosed_resesopStripe (A : H →L[ℝ] Y) (v : Y) (η δ ρ : ℝ) (c : H) :
    IsClosed (resesopStripe A v η δ ρ c) :=
  isClosed_stripe _ _ _

/-- Every `resesopStripe` is convex in `H`. -/
theorem convex_resesopStripe (A : H →L[ℝ] Y) (v : Y) (η δ ρ : ℝ) (c : H) :
    Convex ℝ (resesopStripe A v η δ ρ c) :=
  convex_stripe _ _ _

end StripeParams

section IterationDefs

variable {Nτ : ℕ} [NeZero Nτ] {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [CompleteSpace H] {Y : Fin Nτ → Type*} [∀ i, NormedAddCommGroup (Y i)]
  [∀ i, InnerProductSpace ℝ (Y i)] [∀ i, CompleteSpace (Y i)]

/-- Finite intersection of RESESOP stripes along a sequence `seq : ℕ → H` over index finset `s`. -/
@[expose] def resesopStripeInter
    (Aη : ∀ i : Fin Nτ, H →L[ℝ] Y i) (vδ : ∀ i : Fin Nτ, Y i)
    (η δ : Fin Nτ → ℝ) (ρ : ℝ) (seq : ℕ → H) (s : Finset ℕ) : Set H :=
  stripeInter s
    (fun j ↦ resesopDir (Aη (resesopModIdx Nτ j)) (vδ (resesopModIdx Nτ j)) (seq j))
    (fun j ↦ resesopCenter (Aη (resesopModIdx Nτ j)) (vδ (resesopModIdx Nτ j)) (seq j))
    (fun j ↦ resesopWidth (Aη (resesopModIdx Nτ j)) (vδ (resesopModIdx Nτ j))
      (η (resesopModIdx Nτ j)) (δ (resesopModIdx Nτ j)) ρ (seq j))

/-- Defining formula for `PaperLib.Optimization.resesopStripeInter`. -/
theorem resesopStripeInter_def
    (Aη : ∀ i : Fin Nτ, H →L[ℝ] Y i) (vδ : ∀ i : Fin Nτ, Y i)
    (η δ : Fin Nτ → ℝ) (ρ : ℝ) (seq : ℕ → H) (s : Finset ℕ) :
    resesopStripeInter Aη vδ η δ ρ seq s =
      ⋂ j ∈ s, resesopStripe (Aη (resesopModIdx Nτ j)) (vδ (resesopModIdx Nτ j))
        (η (resesopModIdx Nτ j)) (δ (resesopModIdx Nτ j)) ρ (seq j) :=
  rfl

/-- Membership characterization for `PaperLib.Optimization.resesopStripeInter`. -/
@[grind =]
theorem mem_resesopStripeInter_iff
    {Aη : ∀ i : Fin Nτ, H →L[ℝ] Y i} {vδ : ∀ i : Fin Nτ, Y i}
    {η δ : Fin Nτ → ℝ} {ρ : ℝ} {seq : ℕ → H} {s : Finset ℕ} {x : H} :
    x ∈ resesopStripeInter Aη vδ η δ ρ seq s ↔
      ∀ j ∈ s,
        x ∈ resesopStripe (Aη (resesopModIdx Nτ j)) (vδ (resesopModIdx Nτ j))
          (η (resesopModIdx Nτ j)) (δ (resesopModIdx Nτ j)) ρ (seq j) := by
  simp [resesopStripeInter_def]

/-- Every `resesopStripeInter` is closed in `H`. -/
theorem isClosed_resesopStripeInter
    (Aη : ∀ i : Fin Nτ, H →L[ℝ] Y i) (vδ : ∀ i : Fin Nτ, Y i)
    (η δ : Fin Nτ → ℝ) (ρ : ℝ) (seq : ℕ → H) (s : Finset ℕ) :
    IsClosed (resesopStripeInter Aη vδ η δ ρ seq s) :=
  isClosed_stripeInter s _ _ _

/-- Every `resesopStripeInter` is convex in `H`. -/
theorem convex_resesopStripeInter
    (Aη : ∀ i : Fin Nτ, H →L[ℝ] Y i) (vδ : ∀ i : Fin Nτ, Y i)
    (η δ : Fin Nτ → ℝ) (ρ : ℝ) (seq : ℕ → H) (s : Finset ℕ) :
    Convex ℝ (resesopStripeInter Aη vδ η δ ρ seq s) :=
  convex_stripeInter s _ _ _

/-- Single intermediate RESESOP step computed from a history sequence `seq : ℕ → H`, filtering
`J n` to indices `j ≤ n`. -/
@[expose] def resesopNextFromSeq
    (Aη : ∀ i : Fin Nτ, H →L[ℝ] Y i) (vδ : ∀ i : Fin Nτ, Y i)
    (η δ : Fin Nτ → ℝ) (ρ τ : ℝ) (J : ℕ → Finset ℕ) (n : ℕ) (seq : ℕ → H) : H :=
  let i := resesopModIdx Nτ n
  if τ * (η i * ρ + δ i) < ‖Aη i (seq n) - vδ i‖ then
    PaperLib.NormedSpace.generalizedProj
      (resesopStripeInter Aη vδ η δ ρ seq ((J n).filter (· ≤ n))) (seq n)
  else
    seq n

/-- Defining formula for `PaperLib.Optimization.resesopNextFromSeq`. -/
theorem resesopNextFromSeq_def
    (Aη : ∀ i : Fin Nτ, H →L[ℝ] Y i) (vδ : ∀ i : Fin Nτ, Y i)
    (η δ : Fin Nτ → ℝ) (ρ τ : ℝ) (J : ℕ → Finset ℕ) (n : ℕ) (seq : ℕ → H) :
    resesopNextFromSeq Aη vδ η δ ρ τ J n seq =
      if τ * (η (resesopModIdx Nτ n) * ρ + δ (resesopModIdx Nτ n)) <
          ‖Aη (resesopModIdx Nτ n) (seq n) - vδ (resesopModIdx Nτ n)‖ then
        PaperLib.NormedSpace.generalizedProj
          (resesopStripeInter Aη vδ η δ ρ seq ((J n).filter (· ≤ n))) (seq n)
      else
        seq n :=
  rfl

/-- Recursive prefix sequences generating the constrained RESESOP-Kaczmarz iterates. -/
@[expose] def resesopPrefix
    (Aη : ∀ i : Fin Nτ, H →L[ℝ] Y i) (vδ : ∀ i : Fin Nτ, Y i)
    (η δ : Fin Nτ → ℝ) (ρ τ : ℝ) (K : Set H) (J : ℕ → Finset ℕ) (c₀ : H) :
    ℕ → ℕ → H
  | 0, _ => c₀
  | n + 1, k =>
    if k ≤ n then resesopPrefix Aη vδ η δ ρ τ K J c₀ n k
    else
      PaperLib.NormedSpace.generalizedProj K
        (resesopNextFromSeq Aη vδ η δ ρ τ J n (resesopPrefix Aη vδ η δ ρ τ K J c₀ n))

/-- The constrained RESESOP-Kaczmarz iterate sequence `c_{(n)}`. -/
@[expose] def resesopIter
    (Aη : ∀ i : Fin Nτ, H →L[ℝ] Y i) (vδ : ∀ i : Fin Nτ, Y i)
    (η δ : Fin Nτ → ℝ) (ρ τ : ℝ) (K : Set H) (J : ℕ → Finset ℕ) (c₀ : H) (n : ℕ) : H :=
  resesopPrefix Aη vδ η δ ρ τ K J c₀ n n

/-- The intermediate unconstrained RESESOP-Kaczmarz iterate sequence `c~_{(n)}`. -/
@[expose] def resesopTilde
    (Aη : ∀ i : Fin Nτ, H →L[ℝ] Y i) (vδ : ∀ i : Fin Nτ, Y i)
    (η δ : Fin Nτ → ℝ) (ρ τ : ℝ) (K : Set H) (J : ℕ → Finset ℕ) (c₀ : H) (n : ℕ) : H :=
  resesopNextFromSeq Aη vδ η δ ρ τ J n (resesopPrefix Aη vδ η δ ρ τ K J c₀ n)

/-- Initial iterate `c_{(0)} = c₀`. -/
@[simp]
theorem resesopIter_zero
    (Aη : ∀ i : Fin Nτ, H →L[ℝ] Y i) (vδ : ∀ i : Fin Nτ, Y i)
    (η δ : Fin Nτ → ℝ) (ρ τ : ℝ) (K : Set H) (J : ℕ → Finset ℕ) (c₀ : H) :
    resesopIter Aη vδ η δ ρ τ K J c₀ 0 = c₀ :=
  rfl

/-- Every prefix `resesopPrefix ... n` agrees with `resesopIter` on all indices `k ≤ n`. -/
theorem resesopPrefix_eq_resesopIter_of_le
    (Aη : ∀ i : Fin Nτ, H →L[ℝ] Y i) (vδ : ∀ i : Fin Nτ, Y i)
    (η δ : Fin Nτ → ℝ) (ρ τ : ℝ) (K : Set H) (J : ℕ → Finset ℕ) (c₀ : H) :
    ∀ {n k : ℕ}, k ≤ n →
      resesopPrefix Aη vδ η δ ρ τ K J c₀ n k = resesopIter Aη vδ η δ ρ τ K J c₀ k
  | 0, _, hk => by
    obtain rfl : _ = 0 := Nat.le_zero.mp hk
    rfl
  | n + 1, k, hk => by
    rcases Nat.lt_or_eq_of_le hk with hlt | rfl
    · have hkn : k ≤ n := Nat.lt_succ_iff.mp hlt
      rw [resesopPrefix]
      split_ifs
      exact resesopPrefix_eq_resesopIter_of_le Aη vδ η δ ρ τ K J c₀ hkn
    · rfl

/-- Next iterate relation `c_{(n + 1)} = generalizedProj K (c~_{(n)})`. -/
theorem resesopIter_succ
    (Aη : ∀ i : Fin Nτ, H →L[ℝ] Y i) (vδ : ∀ i : Fin Nτ, Y i)
    (η δ : Fin Nτ → ℝ) (ρ τ : ℝ) (K : Set H) (J : ℕ → Finset ℕ) (c₀ : H) (n : ℕ) :
    resesopIter Aη vδ η δ ρ τ K J c₀ (n + 1) =
      PaperLib.NormedSpace.generalizedProj K (resesopTilde Aη vδ η δ ρ τ K J c₀ n) := by
  dsimp only [resesopIter, resesopPrefix]
  rw [ite_eq_right (Nat.not_succ_le_self n)]
  rfl

private lemma resesopStripeInter_prefix_eq
    (Aη : ∀ i : Fin Nτ, H →L[ℝ] Y i) (vδ : ∀ i : Fin Nτ, Y i)
    (η δ : Fin Nτ → ℝ) (ρ τ : ℝ) (K : Set H) (J : ℕ → Finset ℕ) (c₀ : H) (n : ℕ) :
    resesopStripeInter Aη vδ η δ ρ
        (resesopPrefix Aη vδ η δ ρ τ K J c₀ n) ((J n).filter (· ≤ n)) =
      resesopStripeInter Aη vδ η δ ρ
        (resesopIter Aη vδ η δ ρ τ K J c₀) ((J n).filter (· ≤ n)) := by
  ext x
  simp only [mem_resesopStripeInter_iff, Finset.mem_filter]
  refine forall₂_congr fun j hj ↦ ?_
  rw [resesopPrefix_eq_resesopIter_of_le Aη vδ η δ ρ τ K J c₀ hj.2]

/-- General intermediate-step unfolding in terms of `resesopIter` over `(J n).filter (· ≤ n)`. -/
theorem resesopTilde_eq_ite_filter
    (Aη : ∀ i : Fin Nτ, H →L[ℝ] Y i) (vδ : ∀ i : Fin Nτ, Y i)
    (η δ : Fin Nτ → ℝ) (ρ τ : ℝ) (K : Set H) (J : ℕ → Finset ℕ) (c₀ : H) (n : ℕ) :
    resesopTilde Aη vδ η δ ρ τ K J c₀ n =
      if τ * (η (resesopModIdx Nτ n) * ρ + δ (resesopModIdx Nτ n)) <
          ‖Aη (resesopModIdx Nτ n) (resesopIter Aη vδ η δ ρ τ K J c₀ n) -
            vδ (resesopModIdx Nτ n)‖ then
        PaperLib.NormedSpace.generalizedProj
          (resesopStripeInter Aη vδ η δ ρ
            (resesopIter Aη vδ η δ ρ τ K J c₀) ((J n).filter (· ≤ n)))
          (resesopIter Aη vδ η δ ρ τ K J c₀ n)
      else
        resesopIter Aη vδ η δ ρ τ K J c₀ n := by
  rw [resesopTilde, resesopNextFromSeq_def, resesopStripeInter_prefix_eq]
  rfl

/-- Intermediate-step unfolding in terms of `resesopIter` when `J n ⊆ Finset.Iic n`. -/
theorem resesopTilde_eq_ite
    (Aη : ∀ i : Fin Nτ, H →L[ℝ] Y i) (vδ : ∀ i : Fin Nτ, Y i)
    (η δ : Fin Nτ → ℝ) (ρ τ : ℝ) (K : Set H) (J : ℕ → Finset ℕ) (c₀ : H) {n : ℕ}
    (hJ : J n ⊆ Finset.Iic n) :
    resesopTilde Aη vδ η δ ρ τ K J c₀ n =
      if τ * (η (resesopModIdx Nτ n) * ρ + δ (resesopModIdx Nτ n)) <
          ‖Aη (resesopModIdx Nτ n) (resesopIter Aη vδ η δ ρ τ K J c₀ n) -
            vδ (resesopModIdx Nτ n)‖ then
        PaperLib.NormedSpace.generalizedProj
          (resesopStripeInter Aη vδ η δ ρ (resesopIter Aη vδ η δ ρ τ K J c₀) (J n))
          (resesopIter Aη vδ η δ ρ τ K J c₀ n)
      else
        resesopIter Aη vδ η δ ρ τ K J c₀ n := by
  have hfilt : (J n).filter (· ≤ n) = J n :=
    Finset.filter_eq_self.mpr fun j hj ↦ Finset.mem_Iic.mp (hJ hj)
  rw [resesopTilde_eq_ite_filter, hfilt]

/-- Active-step branch for `resesopTilde` when `J n ⊆ Finset.Iic n`. -/
theorem resesopTilde_eq_of_active
    (Aη : ∀ i : Fin Nτ, H →L[ℝ] Y i) (vδ : ∀ i : Fin Nτ, Y i)
    (η δ : Fin Nτ → ℝ) (ρ τ : ℝ) (K : Set H) (J : ℕ → Finset ℕ) (c₀ : H) {n : ℕ}
    (hJ : J n ⊆ Finset.Iic n)
    (hact : τ * (η (resesopModIdx Nτ n) * ρ + δ (resesopModIdx Nτ n)) <
      ‖Aη (resesopModIdx Nτ n) (resesopIter Aη vδ η δ ρ τ K J c₀ n) -
        vδ (resesopModIdx Nτ n)‖) :
    resesopTilde Aη vδ η δ ρ τ K J c₀ n =
      PaperLib.NormedSpace.generalizedProj
        (resesopStripeInter Aη vδ η δ ρ (resesopIter Aη vδ η δ ρ τ K J c₀) (J n))
        (resesopIter Aη vδ η δ ρ τ K J c₀ n) := by
  rw [resesopTilde_eq_ite Aη vδ η δ ρ τ K J c₀ hJ, ite_eq_left hact]

/-- Inactive-step branch for `resesopTilde`: when the local residual does not exceed the
threshold, `c~_{(n)} = c_{(n)}`. -/
theorem resesopTilde_eq_of_inactive
    (Aη : ∀ i : Fin Nτ, H →L[ℝ] Y i) (vδ : ∀ i : Fin Nτ, Y i)
    (η δ : Fin Nτ → ℝ) (ρ τ : ℝ) (K : Set H) (J : ℕ → Finset ℕ) (c₀ : H) {n : ℕ}
    (hinact : ‖Aη (resesopModIdx Nτ n) (resesopIter Aη vδ η δ ρ τ K J c₀ n) -
        vδ (resesopModIdx Nτ n)‖ ≤
      τ * (η (resesopModIdx Nτ n) * ρ + δ (resesopModIdx Nτ n))) :
    resesopTilde Aη vδ η δ ρ τ K J c₀ n = resesopIter Aη vδ η δ ρ τ K J c₀ n := by
  rw [resesopTilde_eq_ite_filter, ite_eq_right (not_lt.mpr hinact)]

/-- Every positive-index iterate `c_{(n + 1)}` lies in `K` whenever `K` is nonempty, closed, and
convex. -/
theorem resesopIter_succ_mem
    (Aη : ∀ i : Fin Nτ, H →L[ℝ] Y i) (vδ : ∀ i : Fin Nτ, Y i)
    (η δ : Fin Nτ → ℝ) (ρ τ : ℝ) {K : Set H}
    (hne : K.Nonempty) (hclosed : IsClosed K) (hconv : Convex ℝ K)
    (J : ℕ → Finset ℕ) (c₀ : H) (n : ℕ) :
    resesopIter Aη vδ η δ ρ τ K J c₀ (n + 1) ∈ K := by
  rw [resesopIter_succ]
  exact PaperLib.NormedSpace.generalizedProj_mem_of_uniformConvex hne hclosed hconv _

end IterationDefs

end Definitions

/-! ### 3. Stripe center identity and single-stripe closed-form update -/

section CenterIdentity

section SingleSubproblem

variable {H Y : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

/-- **Stripe center identity**:
`⟪A c - v, v⟫_ℝ = ⟪A.adjoint (A c - v), c⟫_ℝ - ‖A c - v‖ ^ 2`. -/
theorem resesopCenter_eq_inner_dir_sub_norm_sq (A : H →L[ℝ] Y) (v : Y) (c : H) :
    resesopCenter A v c = ⟪resesopDir A v c, c⟫_ℝ - ‖A c - v‖ ^ 2 := by
  rw [resesopCenter_def, resesopDir_def, ContinuousLinearMap.adjoint_inner_left,
    ← real_inner_self_eq_norm_sq, ← inner_sub_right, sub_sub_cancel]

/-- Dual rearrangement of the stripe center identity:
`⟪resesopDir A v c, c⟫_ℝ - resesopCenter A v c = ‖A c - v‖ ^ 2`. -/
theorem inner_resesopDir_sub_resesopCenter_eq (A : H →L[ℝ] Y) (v : Y) (c : H) :
    ⟪resesopDir A v c, c⟫_ℝ - resesopCenter A v c = ‖A c - v‖ ^ 2 := by
  rw [resesopCenter_eq_inner_dir_sub_norm_sq]
  ring

/-- On an active step (`1 ≤ τ`, `0 ≤ η * ρ + δ`, and `τ * (η * ρ + δ) < ‖A c - v‖`), the
residual norm is strictly positive and `resesopWidth A v η δ ρ c < ⟪resesopDir A v c, c⟫_ℝ -
resesopCenter A v c`. -/
theorem resesopWidth_lt_inner_sub_resesopCenter_of_active
    (A : H →L[ℝ] Y) (v : Y) {η δ ρ τ : ℝ} (c : H)
    (hτ : 1 ≤ τ) (hnoise : 0 ≤ η * ρ + δ) (hact : τ * (η * ρ + δ) < ‖A c - v‖) :
    0 < ‖A c - v‖ ∧
      resesopWidth A v η δ ρ c < ⟪resesopDir A v c, c⟫_ℝ - resesopCenter A v c := by
  have hle : η * ρ + δ ≤ τ * (η * ρ + δ) := le_mul_of_one_le_left hnoise hτ
  have hlt_r : η * ρ + δ < ‖A c - v‖ := lt_of_le_of_lt hle hact
  have hr_pos : 0 < ‖A c - v‖ := lt_of_le_of_lt hnoise hlt_r
  refine ⟨hr_pos, ?_⟩
  rw [inner_resesopDir_sub_resesopCenter_eq, resesopWidth_def, sq]
  exact mul_lt_mul_of_pos_right hlt_r hr_pos

/-- On an active step, the current point `c` lies strictly outside `resesopStripe A v η δ ρ c`. -/
theorem not_mem_resesopStripe_of_active
    (A : H →L[ℝ] Y) (v : Y) {η δ ρ τ : ℝ} (c : H)
    (hτ : 1 ≤ τ) (hnoise : 0 ≤ η * ρ + δ) (hact : τ * (η * ρ + δ) < ‖A c - v‖) :
    c ∉ resesopStripe A v η δ ρ c := by
  intro hmem
  have hwidth := (resesopWidth_lt_inner_sub_resesopCenter_of_active A v c hτ hnoise hact).2
  rw [mem_resesopStripe_iff] at hmem
  have hle := (le_abs_self _).trans hmem
  linarith

end SingleSubproblem

/-- **Closed-form single-stripe update**: when `J n = {n}`, `1 ≤ τ`, `0 ≤ η [n] * ρ + δ [n]`,
step `n` is active, and `u_{n,n} ≠ 0`, the intermediate iterate satisfies
`c~_{(n)} = c_{(n)} - (‖r_n‖ * (‖r_n‖ - (η [n] * ρ + δ [n])) / ‖u_{n,n}‖ ^ 2) • u_{n,n}`. -/
theorem resesopTilde_singleton_eq
    {Nτ : ℕ} [NeZero Nτ] {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {Y : Fin Nτ → Type*} [∀ i, NormedAddCommGroup (Y i)]
    [∀ i, InnerProductSpace ℝ (Y i)] [∀ i, CompleteSpace (Y i)]
    (Aη : ∀ i : Fin Nτ, H →L[ℝ] Y i) (vδ : ∀ i : Fin Nτ, Y i)
    (η δ : Fin Nτ → ℝ) (ρ τ : ℝ) (K : Set H) (J : ℕ → Finset ℕ) (c₀ : H) {n : ℕ}
    (hJ : J n = {n}) (hτ : 1 ≤ τ)
    (hnoise : 0 ≤ η (resesopModIdx Nτ n) * ρ + δ (resesopModIdx Nτ n))
    (hact : τ * (η (resesopModIdx Nτ n) * ρ + δ (resesopModIdx Nτ n)) <
      ‖Aη (resesopModIdx Nτ n) (resesopIter Aη vδ η δ ρ τ K J c₀ n) -
        vδ (resesopModIdx Nτ n)‖)
    (hdir : resesopDir (Aη (resesopModIdx Nτ n)) (vδ (resesopModIdx Nτ n))
      (resesopIter Aη vδ η δ ρ τ K J c₀ n) ≠ 0) :
    let i := resesopModIdx Nτ n
    let cₙ := resesopIter Aη vδ η δ ρ τ K J c₀ n
    let rₙ := Aη i cₙ - vδ i
    let u := resesopDir (Aη i) (vδ i) cₙ
    resesopTilde Aη vδ η δ ρ τ K J c₀ n =
      cₙ - (‖rₙ‖ * (‖rₙ‖ - (η i * ρ + δ i)) / ‖u‖ ^ 2) • u := by
  dsimp only
  set i := resesopModIdx Nτ n
  set cₙ := resesopIter Aη vδ η δ ρ τ K J c₀ n
  set rₙ := Aη i cₙ - vδ i
  set u := resesopDir (Aη i) (vδ i) cₙ
  set α := resesopCenter (Aη i) (vδ i) cₙ
  set ξ := resesopWidth (Aη i) (vδ i) (η i) (δ i) ρ cₙ
  have hJ_sub : J n ⊆ Finset.Iic n := by
    rw [hJ]
    exact Finset.singleton_subset_iff.mpr (Finset.mem_Iic.mpr le_rfl)
  rw [resesopTilde_eq_of_active Aη vδ η δ ρ τ K J c₀ hJ_sub hact]
  have hinter_eq :
      resesopStripeInter Aη vδ η δ ρ (resesopIter Aη vδ η δ ρ τ K J c₀) (J n) =
        stripe u α ξ := by
    ext x
    simp [resesopStripeInter_def, hJ, u, α, ξ, i, cₙ]
  have hξ : 0 ≤ ξ := mul_nonneg hnoise (norm_nonneg rₙ)
  rw [hinter_eq, ← stripeProj_eq_generalizedProj hdir α hξ cₙ]
  have hwidth := (resesopWidth_lt_inner_sub_resesopCenter_of_active (Aη i) (vδ i) cₙ
    hτ hnoise hact).2
  change ξ < ⟪u, cₙ⟫_ℝ - α at hwidth
  have hnot_le : ¬ |⟪u, cₙ⟫_ℝ - α| ≤ ξ := by
    intro hle
    linarith [(le_abs_self (⟪u, cₙ⟫_ℝ - α)).trans hle]
  rw [stripeProj_def, ite_eq_right hnot_le, ite_eq_left hwidth]
  have hid : ⟪u, cₙ⟫_ℝ - α = ‖rₙ‖ ^ 2 :=
    inner_resesopDir_sub_resesopCenter_eq (Aη i) (vδ i) cₙ
  rw [hid]
  have hnum : ‖rₙ‖ ^ 2 - ξ = ‖rₙ‖ * (‖rₙ‖ - (η i * ρ + δ i)) := by
    dsimp only [ξ]
    rw [resesopWidth_def]
    ring
  rw [hnum]

end CenterIdentity

/-! ### 4. Stripe containment, Fejér monotonicity, termination, and convergence -/

section Convergence

section Containment

/-- **Universal stripe containment**: every `ρ`-bounded solution `cStar` of `A cStar = v` belongs
to `resesopStripe Aη vδ η δ ρ c` for every point `c : H` whenever `‖A - Aη‖ ≤ η` and
`‖v - vδ‖ ≤ δ`. -/
theorem mem_resesopStripe_of_sol
    {H Y : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    {A Aη : H →L[ℝ] Y} {v vδ : Y} {η δ ρ : ℝ} {cStar : H}
    (hsol : A cStar = v) (hA : ‖A - Aη‖ ≤ η) (hv : ‖v - vδ‖ ≤ δ) (hcStar : ‖cStar‖ ≤ ρ)
    (c : H) :
    cStar ∈ resesopStripe Aη vδ η δ ρ c := by
  rw [mem_resesopStripe_iff, resesopDir_def, resesopCenter_def, resesopWidth_def,
    ContinuousLinearMap.adjoint_inner_left, ← inner_sub_right]
  calc
    |⟪Aη c - vδ, Aη cStar - vδ⟫_ℝ|
      ≤ ‖Aη c - vδ‖ * ‖Aη cStar - vδ‖ := abs_real_inner_le_norm _ _
    _ ≤ ‖Aη c - vδ‖ * (η * ρ + δ) :=
      mul_le_mul_of_nonneg_left (norm_perturbed_apply_sub_le A Aη v vδ cStar hsol hA hv hcStar)
        (norm_nonneg _)
    _ = (η * ρ + δ) * ‖Aη c - vδ‖ := mul_comm _ _

/-- Every `ρ`-bounded common solution `cStar` belongs to every finite stripe intersection
`resesopStripeInter Aη vδ η δ ρ seq s`. -/
theorem mem_resesopStripeInter_of_sol
    {Nτ : ℕ} [NeZero Nτ] {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {Y : Fin Nτ → Type*} [∀ i, NormedAddCommGroup (Y i)]
    [∀ i, InnerProductSpace ℝ (Y i)] [∀ i, CompleteSpace (Y i)]
    {A Aη : ∀ i : Fin Nτ, H →L[ℝ] Y i} {v vδ : ∀ i : Fin Nτ, Y i}
    {η δ : Fin Nτ → ℝ} {ρ : ℝ} {cStar : H}
    (hA : ∀ i, ‖A i - Aη i‖ ≤ η i) (hv : ∀ i, ‖v i - vδ i‖ ≤ δ i)
    (hcStar_norm : ‖cStar‖ ≤ ρ) (hcStar_sol : ∀ i, A i cStar = v i)
    (seq : ℕ → H) (s : Finset ℕ) :
    cStar ∈ resesopStripeInter Aη vδ η δ ρ seq s := by
  rw [mem_resesopStripeInter_iff]
  intro j _
  let i := resesopModIdx Nτ j
  exact mem_resesopStripe_of_sol (hcStar_sol i) (hA i) (hv i) hcStar_norm (seq j)

/-- On any active step with a `ρ`-bounded exact solution, `c~_{(n)}` belongs to `H_n` (assuming
`J n ⊆ Finset.Iic n`). -/
theorem resesopTilde_mem_resesopStripeInter_of_active
    {Nτ : ℕ} [NeZero Nτ] {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {Y : Fin Nτ → Type*} [∀ i, NormedAddCommGroup (Y i)]
    [∀ i, InnerProductSpace ℝ (Y i)] [∀ i, CompleteSpace (Y i)]
    {A Aη : ∀ i : Fin Nτ, H →L[ℝ] Y i} {v vδ : ∀ i : Fin Nτ, Y i}
    {η δ : Fin Nτ → ℝ} {ρ τ : ℝ} (K : Set H) (J : ℕ → Finset ℕ) (c₀ : H)
    (hA : ∀ i, ‖A i - Aη i‖ ≤ η i) (hv : ∀ i, ‖v i - vδ i‖ ≤ δ i)
    {cStar : H} (hcStar_norm : ‖cStar‖ ≤ ρ) (hcStar_sol : ∀ i, A i cStar = v i)
    {n : ℕ} (hJ : J n ⊆ Finset.Iic n)
    (hact : τ * (η (resesopModIdx Nτ n) * ρ + δ (resesopModIdx Nτ n)) <
      ‖Aη (resesopModIdx Nτ n) (resesopIter Aη vδ η δ ρ τ K J c₀ n) -
        vδ (resesopModIdx Nτ n)‖) :
    resesopTilde Aη vδ η δ ρ τ K J c₀ n ∈
      resesopStripeInter Aη vδ η δ ρ (resesopIter Aη vδ η δ ρ τ K J c₀) (J n) := by
  rw [resesopTilde_eq_of_active Aη vδ η δ ρ τ K J c₀ hJ hact]
  exact stripeInter_proj_mem
    ⟨cStar, mem_resesopStripeInter_of_sol hA hv hcStar_norm hcStar_sol _ (J n)⟩ _

/-- Strict positivity of `⟪u, c - cStar⟫_ℝ` on an active step when `1 < τ` and `cStar` is a
`ρ`-bounded solution. -/
theorem inner_resesopDir_sub_pos_of_active
    {H Y : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    {A Aη : H →L[ℝ] Y} {v vδ : Y} {η δ ρ τ : ℝ} {cStar : H}
    (hτ : 1 < τ) (hA : ‖A - Aη‖ ≤ η) (hv : ‖v - vδ‖ ≤ δ) (hcStar_norm : ‖cStar‖ ≤ ρ)
    (hsol : A cStar = v) (c : H) (hact : τ * (η * ρ + δ) < ‖Aη c - vδ‖) :
    0 < ⟪resesopDir Aη vδ c, c - cStar⟫_ℝ := by
  have hη : 0 ≤ η := (norm_nonneg _).trans hA
  have hδ : 0 ≤ δ := (norm_nonneg _).trans hv
  have hρ : 0 ≤ ρ := (norm_nonneg _).trans hcStar_norm
  have hnoise : 0 ≤ η * ρ + δ := add_nonneg (mul_nonneg hη hρ) hδ
  have hτ_le : η * ρ + δ ≤ τ * (η * ρ + δ) := le_mul_of_one_le_left hnoise hτ.le
  have hlt_r : η * ρ + δ < ‖Aη c - vδ‖ := lt_of_le_of_lt hτ_le hact
  have hr_pos : 0 < ‖Aη c - vδ‖ := lt_of_le_of_lt hnoise hlt_r
  have hcStar_mem : cStar ∈ resesopStripe Aη vδ η δ ρ c :=
    mem_resesopStripe_of_sol hsol hA hv hcStar_norm c
  rw [mem_resesopStripe_iff, resesopWidth_def] at hcStar_mem
  have hupper : ⟪resesopDir Aη vδ c, cStar⟫_ℝ - resesopCenter Aη vδ c ≤
      (η * ρ + δ) * ‖Aη c - vδ‖ := (le_abs_self _).trans hcStar_mem
  have hc_eq : ⟪resesopDir Aη vδ c, c⟫_ℝ - resesopCenter Aη vδ c = ‖Aη c - vδ‖ ^ 2 :=
    inner_resesopDir_sub_resesopCenter_eq Aη vδ c
  have hdiff : ‖Aη c - vδ‖ * (‖Aη c - vδ‖ - (η * ρ + δ)) ≤
      ⟪resesopDir Aη vδ c, c - cStar⟫_ℝ := by
    rw [inner_sub_right]
    linarith [sq (‖Aη c - vδ‖)]
  have hpos_prod : 0 < ‖Aη c - vδ‖ * (‖Aη c - vδ‖ - (η * ρ + δ)) :=
    mul_pos hr_pos (sub_pos.mpr hlt_r)
  exact lt_of_lt_of_le hpos_prod hdiff

/-- Nonvanishing of the active search direction `resesopDir Aη vδ c ≠ 0` when `1 < τ` and a
`ρ`-bounded solution exists. -/
theorem resesopDir_ne_zero_of_active
    {H Y : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    {A Aη : H →L[ℝ] Y} {v vδ : Y} {η δ ρ τ : ℝ} {cStar : H}
    (hτ : 1 < τ) (hA : ‖A - Aη‖ ≤ η) (hv : ‖v - vδ‖ ≤ δ) (hcStar_norm : ‖cStar‖ ≤ ρ)
    (hsol : A cStar = v) (c : H) (hact : τ * (η * ρ + δ) < ‖Aη c - vδ‖) :
    resesopDir Aη vδ c ≠ 0 := by
  intro hzero
  have hpos := inner_resesopDir_sub_pos_of_active hτ hA hv hcStar_norm hsol c hact
  rw [hzero, inner_zero_left] at hpos
  exact lt_irrefl 0 hpos

/-- Positivity of the operator norm `0 < ‖Aη‖` on any active step when `1 < τ` and a `ρ`-bounded
solution exists. -/
theorem opNorm_pos_of_active
    {H Y : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    {A Aη : H →L[ℝ] Y} {v vδ : Y} {η δ ρ τ : ℝ} {cStar : H}
    (hτ : 1 < τ) (hA : ‖A - Aη‖ ≤ η) (hv : ‖v - vδ‖ ≤ δ) (hcStar_norm : ‖cStar‖ ≤ ρ)
    (hsol : A cStar = v) (c : H) (hact : τ * (η * ρ + δ) < ‖Aη c - vδ‖) :
    0 < ‖Aη‖ := by
  have hdir := resesopDir_ne_zero_of_active hτ hA hv hcStar_norm hsol c hact
  rw [resesopDir_def] at hdir
  have hpos : 0 < ‖Aη.adjoint (Aη c - vδ)‖ := norm_pos_iff.mpr hdir
  have hle : ‖Aη.adjoint (Aη c - vδ)‖ ≤ ‖Aη‖ * ‖Aη c - vδ‖ := by
    calc
      ‖Aη.adjoint (Aη c - vδ)‖ ≤ ‖Aη.adjoint‖ * ‖Aη c - vδ‖ :=
        ContinuousLinearMap.le_opNorm _ _
      _ = ‖Aη‖ * ‖Aη c - vδ‖ := by rw [LinearIsometryEquiv.norm_map]
  rcases lt_or_ge 0 ‖Aη‖ with hlt | hle0
  · exact hlt
  · have hnorm0 : ‖Aη‖ = 0 := le_antisymm hle0 (norm_nonneg _)
    rw [hnorm0, zero_mul] at hle
    linarith

end Containment

section FejerMonotonicity

variable {Nτ : ℕ} [NeZero Nτ] {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [CompleteSpace H] {Y : Fin Nτ → Type*} [∀ i, NormedAddCommGroup (Y i)]
  [∀ i, InnerProductSpace ℝ (Y i)] [∀ i, CompleteSpace (Y i)]

/-- **Two-stage Pythagorean Fejér monotonicity**: for every `cStar ∈ K` with `‖cStar‖ ≤ ρ` and
`A i cStar = v i`, every step `n` satisfies
`‖c_{(n+1)} - cStar‖ ^ 2 + ‖c_{(n+1)} - c~_{(n)}‖ ^ 2 + ‖c~_{(n)} - c_{(n)}‖ ^ 2 ≤
‖c_{(n)} - cStar‖ ^ 2`. -/
theorem norm_resesopIter_succ_sub_sq_add_le
    {A Aη : ∀ i : Fin Nτ, H →L[ℝ] Y i} {v vδ : ∀ i : Fin Nτ, Y i}
    {η δ : Fin Nτ → ℝ} {ρ : ℝ} (τ : ℝ) {K : Set H} (J : ℕ → Finset ℕ) (c₀ : H)
    (hK_closed : IsClosed K) (hK_conv : Convex ℝ K)
    (hA : ∀ i, ‖A i - Aη i‖ ≤ η i) (hv : ∀ i, ‖v i - vδ i‖ ≤ δ i)
    {cStar : H} (hcStarK : cStar ∈ K) (hcStar_norm : ‖cStar‖ ≤ ρ)
    (hcStar_sol : ∀ i, A i cStar = v i) (n : ℕ) :
    let c := resesopIter Aη vδ η δ ρ τ K J c₀
    let cTilde := resesopTilde Aη vδ η δ ρ τ K J c₀
    ‖c (n + 1) - cStar‖ ^ 2 + ‖c (n + 1) - cTilde n‖ ^ 2 + ‖cTilde n - c n‖ ^ 2 ≤
      ‖c n - cStar‖ ^ 2 := by
  dsimp only
  set c := resesopIter Aη vδ η δ ρ τ K J c₀
  set cTilde := resesopTilde Aη vδ η δ ρ τ K J c₀
  have hstage1 : ‖cTilde n - cStar‖ ^ 2 + ‖cTilde n - c n‖ ^ 2 ≤ ‖c n - cStar‖ ^ 2 := by
    dsimp only [cTilde]
    rw [resesopTilde_eq_ite_filter]
    split_ifs with hact
    · have hmem : cStar ∈
          resesopStripeInter Aη vδ η δ ρ c ((J n).filter (· ≤ n)) :=
        mem_resesopStripeInter_of_sol hA hv hcStar_norm hcStar_sol c ((J n).filter (· ≤ n))
      exact norm_generalizedProj_stripeInter_sub_sq_add_le (c n) hmem
    · change ‖resesopIter Aη vδ η δ ρ τ K J c₀ n - cStar‖ ^ 2 +
          ‖resesopIter Aη vδ η δ ρ τ K J c₀ n - resesopIter Aη vδ η δ ρ τ K J c₀ n‖ ^ 2 ≤
          ‖resesopIter Aη vδ η δ ρ τ K J c₀ n - cStar‖ ^ 2
      simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        add_zero, le_refl]
  have hstage2 : ‖c (n + 1) - cStar‖ ^ 2 + ‖c (n + 1) - cTilde n‖ ^ 2 ≤
      ‖cTilde n - cStar‖ ^ 2 := by
    have hsucc : c (n + 1) = PaperLib.NormedSpace.generalizedProj K (cTilde n) :=
      resesopIter_succ Aη vδ η δ ρ τ K J c₀ n
    rw [hsucc]
    have halber := PaperLib.NormedSpace.lyapunovFunctional_add_generalizedProj_le_of_uniformConvex
      ⟨cStar, hcStarK⟩ hK_closed hK_conv (cTilde n) hcStarK
    simpa only [PaperLib.InnerProductSpace.lyapunovFunctional_eq, norm_sub_rev cStar _] using halber
  linarith

/-- Nonincreasing intermediate-step error `‖c~_{(n)} - cStar‖ ≤ ‖c_{(n)} - cStar‖`. -/
theorem norm_resesopTilde_sub_le
    {A Aη : ∀ i : Fin Nτ, H →L[ℝ] Y i} {v vδ : ∀ i : Fin Nτ, Y i}
    {η δ : Fin Nτ → ℝ} {ρ : ℝ} (τ : ℝ) {K : Set H} (J : ℕ → Finset ℕ) (c₀ : H)
    (hA : ∀ i, ‖A i - Aη i‖ ≤ η i) (hv : ∀ i, ‖v i - vδ i‖ ≤ δ i)
    {cStar : H} (hcStar_norm : ‖cStar‖ ≤ ρ) (hcStar_sol : ∀ i, A i cStar = v i) (n : ℕ) :
    ‖resesopTilde Aη vδ η δ ρ τ K J c₀ n - cStar‖ ≤
      ‖resesopIter Aη vδ η δ ρ τ K J c₀ n - cStar‖ := by
  have hsq : ‖resesopTilde Aη vδ η δ ρ τ K J c₀ n - cStar‖ ^ 2 ≤
      ‖resesopIter Aη vδ η δ ρ τ K J c₀ n - cStar‖ ^ 2 := by
    rw [resesopTilde_eq_ite_filter]
    split_ifs with hact
    · have hmem : cStar ∈
          resesopStripeInter Aη vδ η δ ρ
            (resesopIter Aη vδ η δ ρ τ K J c₀) ((J n).filter (· ≤ n)) :=
        mem_resesopStripeInter_of_sol hA hv hcStar_norm hcStar_sol _ ((J n).filter (· ≤ n))
      have hpyth := norm_generalizedProj_stripeInter_sub_sq_add_le
        (resesopIter Aη vδ η δ ρ τ K J c₀ n) hmem
      change ‖PaperLib.NormedSpace.generalizedProj
            (resesopStripeInter Aη vδ η δ ρ (resesopIter Aη vδ η δ ρ τ K J c₀)
              ((J n).filter (· ≤ n)))
            (resesopIter Aη vδ η δ ρ τ K J c₀ n) - cStar‖ ^ 2 +
          ‖PaperLib.NormedSpace.generalizedProj
            (resesopStripeInter Aη vδ η δ ρ (resesopIter Aη vδ η δ ρ τ K J c₀)
              ((J n).filter (· ≤ n)))
            (resesopIter Aη vδ η δ ρ τ K J c₀ n) - resesopIter Aη vδ η δ ρ τ K J c₀ n‖ ^ 2 ≤
          ‖resesopIter Aη vδ η δ ρ τ K J c₀ n - cStar‖ ^ 2 at hpyth
      linarith [sq_nonneg
        ‖PaperLib.NormedSpace.generalizedProj
          (resesopStripeInter Aη vδ η δ ρ
            (resesopIter Aη vδ η δ ρ τ K J c₀) ((J n).filter (· ≤ n)))
          (resesopIter Aη vδ η δ ρ τ K J c₀ n) - resesopIter Aη vδ η δ ρ τ K J c₀ n‖]
    · exact le_rfl
  nlinarith [norm_nonneg (resesopTilde Aη vδ η δ ρ τ K J c₀ n - cStar),
    norm_nonneg (resesopIter Aη vδ η δ ρ τ K J c₀ n - cStar)]

/-- One-step Fejér monotonicity `‖c_{(n + 1)} - cStar‖ ≤ ‖c_{(n)} - cStar‖`. -/
theorem norm_resesopIter_succ_sub_le
    {A Aη : ∀ i : Fin Nτ, H →L[ℝ] Y i} {v vδ : ∀ i : Fin Nτ, Y i}
    {η δ : Fin Nτ → ℝ} {ρ : ℝ} (τ : ℝ) {K : Set H} (J : ℕ → Finset ℕ) (c₀ : H)
    (hK_closed : IsClosed K) (hK_conv : Convex ℝ K)
    (hA : ∀ i, ‖A i - Aη i‖ ≤ η i) (hv : ∀ i, ‖v i - vδ i‖ ≤ δ i)
    {cStar : H} (hcStarK : cStar ∈ K) (hcStar_norm : ‖cStar‖ ≤ ρ)
    (hcStar_sol : ∀ i, A i cStar = v i) (n : ℕ) :
    ‖resesopIter Aη vδ η δ ρ τ K J c₀ (n + 1) - cStar‖ ≤
      ‖resesopIter Aη vδ η δ ρ τ K J c₀ n - cStar‖ := by
  have hfejer := norm_resesopIter_succ_sub_sq_add_le τ J c₀ hK_closed hK_conv hA hv
    hcStarK hcStar_norm hcStar_sol n
  dsimp only at hfejer
  have hsq : ‖resesopIter Aη vδ η δ ρ τ K J c₀ (n + 1) - cStar‖ ^ 2 ≤
      ‖resesopIter Aη vδ η δ ρ τ K J c₀ n - cStar‖ ^ 2 := by
    linarith [sq_nonneg
      ‖resesopIter Aη vδ η δ ρ τ K J c₀ (n + 1) - resesopTilde Aη vδ η δ ρ τ K J c₀ n‖,
      sq_nonneg ‖resesopTilde Aη vδ η δ ρ τ K J c₀ n - resesopIter Aη vδ η δ ρ τ K J c₀ n‖]
  nlinarith [hsq, norm_nonneg (resesopIter Aη vδ η δ ρ τ K J c₀ (n + 1) - cStar),
    norm_nonneg (resesopIter Aη vδ η δ ρ τ K J c₀ n - cStar)]

/-- Monotone decay of `n ↦ ‖c_{(n)} - cStar‖`. -/
theorem antitone_norm_resesopIter_sub
    {A Aη : ∀ i : Fin Nτ, H →L[ℝ] Y i} {v vδ : ∀ i : Fin Nτ, Y i}
    {η δ : Fin Nτ → ℝ} {ρ : ℝ} (τ : ℝ) {K : Set H} (J : ℕ → Finset ℕ) (c₀ : H)
    (hK_closed : IsClosed K) (hK_conv : Convex ℝ K)
    (hA : ∀ i, ‖A i - Aη i‖ ≤ η i) (hv : ∀ i, ‖v i - vδ i‖ ≤ δ i)
    {cStar : H} (hcStarK : cStar ∈ K) (hcStar_norm : ‖cStar‖ ≤ ρ)
    (hcStar_sol : ∀ i, A i cStar = v i) :
    Antitone (fun n ↦ ‖resesopIter Aη vδ η δ ρ τ K J c₀ n - cStar‖) :=
  antitone_nat_of_succ_le fun n ↦
    norm_resesopIter_succ_sub_le τ J c₀ hK_closed hK_conv hA hv hcStarK hcStar_norm hcStar_sol n

/-- Telescoping bound on partial sums of squared step displacements:
`∑ n ∈ Finset.range N, (‖c_{(n + 1)} - c~_{(n)}‖ ^ 2 + ‖c~_{(n)} - c_{(n)}‖ ^ 2) ≤`
`‖c₀ - cStar‖ ^ 2`. -/
theorem sum_norm_resesopIter_sub_sq_le
    {A Aη : ∀ i : Fin Nτ, H →L[ℝ] Y i} {v vδ : ∀ i : Fin Nτ, Y i}
    {η δ : Fin Nτ → ℝ} {ρ : ℝ} (τ : ℝ) {K : Set H} (J : ℕ → Finset ℕ) (c₀ : H)
    (hK_closed : IsClosed K) (hK_conv : Convex ℝ K)
    (hA : ∀ i, ‖A i - Aη i‖ ≤ η i) (hv : ∀ i, ‖v i - vδ i‖ ≤ δ i)
    {cStar : H} (hcStarK : cStar ∈ K) (hcStar_norm : ‖cStar‖ ≤ ρ)
    (hcStar_sol : ∀ i, A i cStar = v i) (N : ℕ) :
    let c := resesopIter Aη vδ η δ ρ τ K J c₀
    let cTilde := resesopTilde Aη vδ η δ ρ τ K J c₀
    ∑ n ∈ Finset.range N, (‖c (n + 1) - cTilde n‖ ^ 2 + ‖cTilde n - c n‖ ^ 2) ≤
      ‖c₀ - cStar‖ ^ 2 := by
  dsimp only
  set c := resesopIter Aη vδ η δ ρ τ K J c₀
  set cTilde := resesopTilde Aη vδ η δ ρ τ K J c₀
  have hsum :
      ∑ n ∈ Finset.range N, (‖c (n + 1) - cTilde n‖ ^ 2 + ‖cTilde n - c n‖ ^ 2) ≤
        ∑ n ∈ Finset.range N, (‖c n - cStar‖ ^ 2 - ‖c (n + 1) - cStar‖ ^ 2) := by
    refine Finset.sum_le_sum fun n _ ↦ ?_
    have hfejer := norm_resesopIter_succ_sub_sq_add_le τ J c₀ hK_closed hK_conv hA hv
      hcStarK hcStar_norm hcStar_sol n
    dsimp only at hfejer
    linarith
  have htel :
      ∑ n ∈ Finset.range N, (‖c n - cStar‖ ^ 2 - ‖c (n + 1) - cStar‖ ^ 2) =
        ‖c 0 - cStar‖ ^ 2 - ‖c N - cStar‖ ^ 2 :=
    Finset.sum_range_sub' (fun n ↦ ‖c n - cStar‖ ^ 2) N
  have hc0 : c 0 = c₀ := resesopIter_zero Aη vδ η δ ρ τ K J c₀
  rw [hc0] at htel
  linarith [sq_nonneg ‖c N - cStar‖]

/-- Summability of `n ↦ ‖c_{(n + 1)} - c~_{(n)}‖ ^ 2 + ‖c~_{(n)} - c_{(n)}‖ ^ 2`. -/
theorem summable_norm_resesopIter_sub_sq
    {A Aη : ∀ i : Fin Nτ, H →L[ℝ] Y i} {v vδ : ∀ i : Fin Nτ, Y i}
    {η δ : Fin Nτ → ℝ} {ρ : ℝ} (τ : ℝ) {K : Set H} (J : ℕ → Finset ℕ) (c₀ : H)
    (hK_closed : IsClosed K) (hK_conv : Convex ℝ K)
    (hA : ∀ i, ‖A i - Aη i‖ ≤ η i) (hv : ∀ i, ‖v i - vδ i‖ ≤ δ i)
    {cStar : H} (hcStarK : cStar ∈ K) (hcStar_norm : ‖cStar‖ ≤ ρ)
    (hcStar_sol : ∀ i, A i cStar = v i) :
    let c := resesopIter Aη vδ η δ ρ τ K J c₀
    let cTilde := resesopTilde Aη vδ η δ ρ τ K J c₀
    Summable (fun n ↦ ‖c (n + 1) - cTilde n‖ ^ 2 + ‖cTilde n - c n‖ ^ 2) := by
  dsimp only
  refine summable_of_sum_range_le (c := ‖c₀ - cStar‖ ^ 2) (fun _ ↦ by positivity) fun N ↦ ?_
  exact sum_norm_resesopIter_sub_sq_le τ J c₀ hK_closed hK_conv hA hv
    hcStarK hcStar_norm hcStar_sol N

/-- Infinite series upper bound on squared two-stage step displacements. -/
theorem tsum_norm_resesopIter_sub_sq_le
    {A Aη : ∀ i : Fin Nτ, H →L[ℝ] Y i} {v vδ : ∀ i : Fin Nτ, Y i}
    {η δ : Fin Nτ → ℝ} {ρ : ℝ} (τ : ℝ) {K : Set H} (J : ℕ → Finset ℕ) (c₀ : H)
    (hK_closed : IsClosed K) (hK_conv : Convex ℝ K)
    (hA : ∀ i, ‖A i - Aη i‖ ≤ η i) (hv : ∀ i, ‖v i - vδ i‖ ≤ δ i)
    {cStar : H} (hcStarK : cStar ∈ K) (hcStar_norm : ‖cStar‖ ≤ ρ)
    (hcStar_sol : ∀ i, A i cStar = v i) :
    let c := resesopIter Aη vδ η δ ρ τ K J c₀
    let cTilde := resesopTilde Aη vδ η δ ρ τ K J c₀
    ∑' n, (‖c (n + 1) - cTilde n‖ ^ 2 + ‖cTilde n - c n‖ ^ 2) ≤ ‖c₀ - cStar‖ ^ 2 := by
  dsimp only
  refine Real.tsum_le_of_sum_range_le (fun _ ↦ by positivity) fun N ↦ ?_
  exact sum_norm_resesopIter_sub_sq_le τ J c₀ hK_closed hK_conv hA hv
    hcStarK hcStar_norm hcStar_sol N

/-- Summability of `n ↦ ‖c~_{(n)} - c_{(n)}‖ ^ 2`. -/
theorem summable_norm_resesopTilde_sub_sq
    {A Aη : ∀ i : Fin Nτ, H →L[ℝ] Y i} {v vδ : ∀ i : Fin Nτ, Y i}
    {η δ : Fin Nτ → ℝ} {ρ : ℝ} (τ : ℝ) {K : Set H} (J : ℕ → Finset ℕ) (c₀ : H)
    (hK_closed : IsClosed K) (hK_conv : Convex ℝ K)
    (hA : ∀ i, ‖A i - Aη i‖ ≤ η i) (hv : ∀ i, ‖v i - vδ i‖ ≤ δ i)
    {cStar : H} (hcStarK : cStar ∈ K) (hcStar_norm : ‖cStar‖ ≤ ρ)
    (hcStar_sol : ∀ i, A i cStar = v i) :
    Summable (fun n ↦ ‖resesopTilde Aη vδ η δ ρ τ K J c₀ n -
      resesopIter Aη vδ η δ ρ τ K J c₀ n‖ ^ 2) := by
  have hsum := summable_norm_resesopIter_sub_sq τ J c₀ hK_closed hK_conv hA hv
    hcStarK hcStar_norm hcStar_sol
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_) hsum
  linarith [sq_nonneg
    ‖resesopIter Aη vδ η δ ρ τ K J c₀ (n + 1) - resesopTilde Aη vδ η δ ρ τ K J c₀ n‖]

/-- Infinite series upper bound `∑' n, ‖c~_{(n)} - c_{(n)}‖ ^ 2 ≤ ‖c₀ - cStar‖ ^ 2`. -/
theorem tsum_norm_resesopTilde_sub_sq_le
    {A Aη : ∀ i : Fin Nτ, H →L[ℝ] Y i} {v vδ : ∀ i : Fin Nτ, Y i}
    {η δ : Fin Nτ → ℝ} {ρ : ℝ} (τ : ℝ) {K : Set H} (J : ℕ → Finset ℕ) (c₀ : H)
    (hK_closed : IsClosed K) (hK_conv : Convex ℝ K)
    (hA : ∀ i, ‖A i - Aη i‖ ≤ η i) (hv : ∀ i, ‖v i - vδ i‖ ≤ δ i)
    {cStar : H} (hcStarK : cStar ∈ K) (hcStar_norm : ‖cStar‖ ≤ ρ)
    (hcStar_sol : ∀ i, A i cStar = v i) :
    ∑' n, ‖resesopTilde Aη vδ η δ ρ τ K J c₀ n -
        resesopIter Aη vδ η δ ρ τ K J c₀ n‖ ^ 2 ≤ ‖c₀ - cStar‖ ^ 2 := by
  have hsum := summable_norm_resesopIter_sub_sq τ J c₀ hK_closed hK_conv hA hv
    hcStarK hcStar_norm hcStar_sol
  have hsum1 := summable_norm_resesopTilde_sub_sq τ J c₀ hK_closed hK_conv hA hv
    hcStarK hcStar_norm hcStar_sol
  have hle := Summable.tsum_le_tsum (fun n ↦ by
    linarith [sq_nonneg
      ‖resesopIter Aη vδ η δ ρ τ K J c₀ (n + 1) - resesopTilde Aη vδ η δ ρ τ K J c₀ n‖])
    hsum1 hsum
  exact hle.trans (tsum_norm_resesopIter_sub_sq_le τ J c₀ hK_closed hK_conv hA hv
    hcStarK hcStar_norm hcStar_sol)

/-- Convergence of step differences `‖c_{(n + 1)} - c_{(n)}‖ → 0` whenever a `ρ`-bounded
solution in `K` exists. -/
theorem tendsto_norm_resesopIter_succ_sub_self
    {A Aη : ∀ i : Fin Nτ, H →L[ℝ] Y i} {v vδ : ∀ i : Fin Nτ, Y i}
    {η δ : Fin Nτ → ℝ} {ρ : ℝ} (τ : ℝ) {K : Set H} (J : ℕ → Finset ℕ) (c₀ : H)
    (hK_closed : IsClosed K) (hK_conv : Convex ℝ K)
    (hA : ∀ i, ‖A i - Aη i‖ ≤ η i) (hv : ∀ i, ‖v i - vδ i‖ ≤ δ i)
    {cStar : H} (hcStarK : cStar ∈ K) (hcStar_norm : ‖cStar‖ ≤ ρ)
    (hcStar_sol : ∀ i, A i cStar = v i) :
    Tendsto (fun n ↦ ‖resesopIter Aη vδ η δ ρ τ K J c₀ (n + 1) -
      resesopIter Aη vδ η δ ρ τ K J c₀ n‖) atTop (𝓝 0) := by
  set c := resesopIter Aη vδ η δ ρ τ K J c₀
  set cTilde := resesopTilde Aη vδ η δ ρ τ K J c₀
  have hsum := summable_norm_resesopIter_sub_sq τ J c₀ hK_closed hK_conv hA hv
    hcStarK hcStar_norm hcStar_sol
  have hlim_sum : Tendsto (fun n ↦ ‖c (n + 1) - cTilde n‖ ^ 2 + ‖cTilde n - c n‖ ^ 2)
      atTop (𝓝 0) := hsum.tendsto_atTop_zero
  have hlim_sq1 : Tendsto (fun n ↦ ‖c (n + 1) - cTilde n‖ ^ 2) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ by positivity)
      (fun n ↦ by linarith [sq_nonneg ‖cTilde n - c n‖]) hlim_sum
  have hlim_sq2 : Tendsto (fun n ↦ ‖cTilde n - c n‖ ^ 2) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ by positivity)
      (fun n ↦ by linarith [sq_nonneg ‖c (n + 1) - cTilde n‖]) hlim_sum
  have hlim1 : Tendsto (fun n ↦ ‖c (n + 1) - cTilde n‖) atTop (𝓝 0) := by
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hlim_sq1
    simpa only [Function.comp_def, Real.sqrt_zero, Real.sqrt_sq (norm_nonneg _)] using hsqrt
  have hlim2 : Tendsto (fun n ↦ ‖cTilde n - c n‖) atTop (𝓝 0) := by
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hlim_sq2
    simpa only [Function.comp_def, Real.sqrt_zero, Real.sqrt_sq (norm_nonneg _)] using hsqrt
  have hadd : Tendsto (fun n ↦ ‖c (n + 1) - cTilde n‖ + ‖cTilde n - c n‖) atTop (𝓝 0) := by
    simpa only [add_zero] using hlim1.add hlim2
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hadd
  calc
    ‖c (n + 1) - c n‖ = ‖(c (n + 1) - cTilde n) + (cTilde n - c n)‖ := by
      congr 1; abel
    _ ≤ ‖c (n + 1) - cTilde n‖ + ‖cTilde n - c n‖ := norm_add_le _ _

end FejerMonotonicity

section TerminationAndExact

variable {Nτ : ℕ} [NeZero Nτ] {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [CompleteSpace H] {Y : Fin Nτ → Type*} [∀ i, NormedAddCommGroup (Y i)]
  [∀ i, InnerProductSpace ℝ (Y i)] [∀ i, CompleteSpace (Y i)]

/-- **Active-step residual lower bound**: on every active step `n` with `n ∈ J n`,
`‖r_n‖ - (η [n] * ρ + δ [n]) ≤ ‖Aη [n]‖ * ‖c~_{(n)} - c_{(n)}‖`. -/
theorem norm_resesopResidual_sub_le_opNorm_mul
    {A Aη : ∀ i : Fin Nτ, H →L[ℝ] Y i} {v vδ : ∀ i : Fin Nτ, Y i}
    {η δ : Fin Nτ → ℝ} {ρ τ : ℝ} (K : Set H) (J : ℕ → Finset ℕ) (c₀ : H)
    (hA : ∀ i, ‖A i - Aη i‖ ≤ η i) (hv : ∀ i, ‖v i - vδ i‖ ≤ δ i)
    {cStar : H} (hcStar_norm : ‖cStar‖ ≤ ρ) (hcStar_sol : ∀ i, A i cStar = v i)
    {n : ℕ} (hnJ : n ∈ J n)
    (hact : τ * (η (resesopModIdx Nτ n) * ρ + δ (resesopModIdx Nτ n)) <
      ‖Aη (resesopModIdx Nτ n) (resesopIter Aη vδ η δ ρ τ K J c₀ n) -
        vδ (resesopModIdx Nτ n)‖) :
    let i := resesopModIdx Nτ n
    let c := resesopIter Aη vδ η δ ρ τ K J c₀
    let cTilde := resesopTilde Aη vδ η δ ρ τ K J c₀
    ‖Aη i (c n) - vδ i‖ - (η i * ρ + δ i) ≤ ‖Aη i‖ * ‖cTilde n - c n‖ := by
  dsimp only
  set i := resesopModIdx Nτ n
  set c := resesopIter Aη vδ η δ ρ τ K J c₀
  set cTilde := resesopTilde Aη vδ η δ ρ τ K J c₀
  set rₙ := Aη i (c n) - vδ i
  set u := resesopDir (Aη i) (vδ i) (c n)
  have hη : 0 ≤ η i := (norm_nonneg _).trans (hA i)
  have hδ : 0 ≤ δ i := (norm_nonneg _).trans (hv i)
  have hρ : 0 ≤ ρ := (norm_nonneg _).trans hcStar_norm
  have hnoise : 0 ≤ η i * ρ + δ i := add_nonneg (mul_nonneg hη hρ) hδ
  rcases eq_or_lt_of_le (norm_nonneg rₙ) with hr0 | hr_pos
  · rw [← hr0]
    have hmul : 0 ≤ ‖Aη i‖ * ‖cTilde n - c n‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
    linarith
  · have hmem_inter : cTilde n ∈
        resesopStripeInter Aη vδ η δ ρ c ((J n).filter (· ≤ n)) := by
      dsimp only [cTilde]
      rw [resesopTilde_eq_ite_filter]
      split_ifs with h
      · exact stripeInter_proj_mem
          ⟨cStar, mem_resesopStripeInter_of_sol hA hv hcStar_norm hcStar_sol c
            ((J n).filter (· ≤ n))⟩ _
      · exact absurd hact h
    have hmem_stripe : cTilde n ∈ resesopStripe (Aη i) (vδ i) (η i) (δ i) ρ (c n) :=
      (mem_resesopStripeInter_iff.mp hmem_inter) n (Finset.mem_filter.mpr ⟨hnJ, le_rfl⟩)
    rw [mem_resesopStripe_iff, resesopWidth_def] at hmem_stripe
    have hstripe_le : ⟪u, cTilde n⟫_ℝ - resesopCenter (Aη i) (vδ i) (c n) ≤
        (η i * ρ + δ i) * ‖rₙ‖ := (le_abs_self _).trans hmem_stripe
    have hcenter_eq : ⟪u, c n⟫_ℝ - resesopCenter (Aη i) (vδ i) (c n) = ‖rₙ‖ ^ 2 :=
      inner_resesopDir_sub_resesopCenter_eq (Aη i) (vδ i) (c n)
    have hinner_ge : ‖rₙ‖ * (‖rₙ‖ - (η i * ρ + δ i)) ≤ ⟪u, c n - cTilde n⟫_ℝ := by
      rw [inner_sub_right]
      linarith [sq ‖rₙ‖]
    have hu_norm : ‖u‖ ≤ ‖Aη i‖ * ‖rₙ‖ := by
      dsimp only [u, resesopDir]
      calc
        ‖(Aη i).adjoint rₙ‖ ≤ ‖(Aη i).adjoint‖ * ‖rₙ‖ :=
          ContinuousLinearMap.le_opNorm _ _
        _ = ‖Aη i‖ * ‖rₙ‖ := by rw [LinearIsometryEquiv.norm_map]
    have hcs : ⟪u, c n - cTilde n⟫_ℝ ≤ ‖Aη i‖ * ‖rₙ‖ * ‖cTilde n - c n‖ := by
      calc
        ⟪u, c n - cTilde n⟫_ℝ ≤ ‖u‖ * ‖c n - cTilde n‖ := real_inner_le_norm _ _
        _ = ‖u‖ * ‖cTilde n - c n‖ := by rw [norm_sub_rev]
        _ ≤ (‖Aη i‖ * ‖rₙ‖) * ‖cTilde n - c n‖ :=
          mul_le_mul_of_nonneg_right hu_norm (norm_nonneg _)
    have hprod : ‖rₙ‖ * (‖rₙ‖ - (η i * ρ + δ i)) ≤ ‖rₙ‖ * (‖Aη i‖ * ‖cTilde n - c n‖) := by
      linarith
    exact le_of_mul_le_mul_left hprod hr_pos

/-- **Quantitative active-step cardinality bound**: under `1 < τ` and `∀ i, 0 < η i * ρ + δ i`,
every finite set `F : Finset ℕ` of active steps satisfies `F.card ≤ K_act`. -/
theorem card_active_finset_le
    {A Aη : ∀ i : Fin Nτ, H →L[ℝ] Y i} {v vδ : ∀ i : Fin Nτ, Y i}
    {η δ : Fin Nτ → ℝ} {ρ τ : ℝ} (K : Set H) (J : ℕ → Finset ℕ) (c₀ : H)
    (hτ : 1 < τ) (hnoise : ∀ i, 0 < η i * ρ + δ i)
    (hK_closed : IsClosed K) (hK_conv : Convex ℝ K)
    (hA : ∀ i, ‖A i - Aη i‖ ≤ η i) (hv : ∀ i, ‖v i - vδ i‖ ≤ δ i)
    {cStar : H} (hcStarK : cStar ∈ K) (hcStar_norm : ‖cStar‖ ≤ ρ)
    (hcStar_sol : ∀ i, A i cStar = v i) (hJ_mem : ∀ n, n ∈ J n)
    {F : Finset ℕ}
    (hF : ∀ n ∈ F,
      τ * (η (resesopModIdx Nτ n) * ρ + δ (resesopModIdx Nτ n)) <
        ‖Aη (resesopModIdx Nτ n) (resesopIter Aη vδ η δ ρ τ K J c₀ n) -
          vδ (resesopModIdx Nτ n)‖) :
    let epsMin : ℝ := Finset.univ.inf' Finset.univ_nonempty (fun i : Fin Nτ ↦ η i * ρ + δ i)
    let MPlus : ℝ := max (1 : ℝ) (Finset.univ.sup' Finset.univ_nonempty (fun i : Fin Nτ ↦ ‖Aη i‖))
    F.card ≤ Nat.floor (MPlus ^ 2 * ‖c₀ - cStar‖ ^ 2 / ((τ - 1) ^ 2 * epsMin ^ 2)) := by
  dsimp only
  set epsMin : ℝ := Finset.univ.inf' Finset.univ_nonempty (fun i : Fin Nτ ↦ η i * ρ + δ i)
  set MPlus : ℝ := max (1 : ℝ) (Finset.univ.sup' Finset.univ_nonempty (fun i : Fin Nτ ↦ ‖Aη i‖))
  set c := resesopIter Aη vδ η δ ρ τ K J c₀
  set cTilde := resesopTilde Aη vδ η δ ρ τ K J c₀
  have heps_pos : 0 < epsMin := by
    rw [Finset.lt_inf'_iff]
    exact fun i _ ↦ hnoise i
  have hM_pos : 0 < MPlus := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hτ_sub : 0 < τ - 1 := sub_pos.mpr hτ
  have hden_pos : 0 < (τ - 1) ^ 2 * epsMin ^ 2 :=
    mul_pos (sq_pos_of_pos hτ_sub) (sq_pos_of_pos heps_pos)
  have hstep_sq : ∀ n ∈ F, ((τ - 1) ^ 2 * epsMin ^ 2) / MPlus ^ 2 ≤ ‖cTilde n - c n‖ ^ 2 := by
    intro n hnF
    set i := resesopModIdx Nτ n
    have heps_le : epsMin ≤ η i * ρ + δ i :=
      Finset.inf'_le (fun j : Fin Nτ ↦ η j * ρ + δ j) (Finset.mem_univ i)
    have hM_le : ‖Aη i‖ ≤ MPlus :=
      (Finset.le_sup' (fun j : Fin Nτ ↦ ‖Aη j‖) (Finset.mem_univ i)).trans (le_max_right _ _)
    have hact := hF n hnF
    have hlow := norm_resesopResidual_sub_le_opNorm_mul K J c₀ hA hv hcStar_norm hcStar_sol
      (hJ_mem n) hact
    dsimp only at hlow
    have hgap : (τ - 1) * epsMin < ‖Aη i (c n) - vδ i‖ - (η i * ρ + δ i) := by
      have h1 : (τ - 1) * epsMin ≤ (τ - 1) * (η i * ρ + δ i) :=
        mul_le_mul_of_nonneg_left heps_le hτ_sub.le
      have h2 : (τ - 1) * (η i * ρ + δ i) < ‖Aη i (c n) - vδ i‖ - (η i * ρ + δ i) := by
        linarith
      exact lt_of_le_of_lt h1 h2
    have hprod_lt : (τ - 1) * epsMin < MPlus * ‖cTilde n - c n‖ := by
      calc
        (τ - 1) * epsMin < ‖Aη i (c n) - vδ i‖ - (η i * ρ + δ i) := hgap
        _ ≤ ‖Aη i‖ * ‖cTilde n - c n‖ := hlow
        _ ≤ MPlus * ‖cTilde n - c n‖ := mul_le_mul_of_nonneg_right hM_le (norm_nonneg _)
    have hsq_le : ((τ - 1) * epsMin) ^ 2 ≤ (MPlus * ‖cTilde n - c n‖) ^ 2 :=
      pow_le_pow_left₀ (mul_pos hτ_sub heps_pos).le hprod_lt.le 2
    have hMsq_pos : 0 < MPlus ^ 2 := sq_pos_of_pos hM_pos
    rw [div_le_iff₀ hMsq_pos]
    nlinarith
  let N : ℕ := F.sup id + 1
  have hF_sub : F ⊆ Finset.range N := fun n hnF ↦
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hnF))
  have hsum_F :
      (F.card : ℝ) * (((τ - 1) ^ 2 * epsMin ^ 2) / MPlus ^ 2) ≤ ‖c₀ - cStar‖ ^ 2 := by
    calc
      (F.card : ℝ) * (((τ - 1) ^ 2 * epsMin ^ 2) / MPlus ^ 2)
        = ∑ _n ∈ F, ((τ - 1) ^ 2 * epsMin ^ 2) / MPlus ^ 2 := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ n ∈ F, ‖cTilde n - c n‖ ^ 2 := Finset.sum_le_sum hstep_sq
      _ ≤ ∑ n ∈ Finset.range N, ‖cTilde n - c n‖ ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg hF_sub fun _ _ _ ↦ sq_nonneg _
      _ ≤ ∑ n ∈ Finset.range N, (‖c (n + 1) - cTilde n‖ ^ 2 + ‖cTilde n - c n‖ ^ 2) :=
          Finset.sum_le_sum fun n _ ↦ by linarith [sq_nonneg ‖c (n + 1) - cTilde n‖]
      _ ≤ ‖c₀ - cStar‖ ^ 2 := sum_norm_resesopIter_sub_sq_le τ J c₀ hK_closed hK_conv hA hv
          hcStarK hcStar_norm hcStar_sol N
  have hcard_le : (F.card : ℝ) ≤ MPlus ^ 2 * ‖c₀ - cStar‖ ^ 2 / ((τ - 1) ^ 2 * epsMin ^ 2) := by
    rw [le_div_iff₀ hden_pos]
    have hMsq_pos : 0 < MPlus ^ 2 := sq_pos_of_pos hM_pos
    have hmul := mul_le_mul_of_nonneg_right hsum_F hMsq_pos.le
    have hcancel :
        (F.card : ℝ) * (((τ - 1) ^ 2 * epsMin ^ 2) / MPlus ^ 2) * MPlus ^ 2 =
          (F.card : ℝ) * ((τ - 1) ^ 2 * epsMin ^ 2) := by
      field_simp
    linarith
  exact Nat.le_floor hcard_le

private theorem exists_resesopIter_eq_const_from
    {A Aη : ∀ i : Fin Nτ, H →L[ℝ] Y i} {v vδ : ∀ i : Fin Nτ, Y i}
    {η δ : Fin Nτ → ℝ} {ρ τ : ℝ} (K : Set H) (J : ℕ → Finset ℕ) (c₀ : H)
    (hτ : 1 < τ) (hnoise : ∀ i, 0 < η i * ρ + δ i)
    (hK_closed : IsClosed K) (hK_conv : Convex ℝ K)
    (hA : ∀ i, ‖A i - Aη i‖ ≤ η i) (hv : ∀ i, ‖v i - vδ i‖ ≤ δ i)
    {cStar : H} (hcStarK : cStar ∈ K) (hcStar_norm : ‖cStar‖ ≤ ρ)
    (hcStar_sol : ∀ i, A i cStar = v i) (hJ_mem : ∀ n, n ∈ J n)
    (n₀ : ℕ) (hn₀_mem : resesopIter Aη vδ η δ ρ τ K J c₀ n₀ ∈ K) :
    let epsMin : ℝ := Finset.univ.inf' Finset.univ_nonempty (fun i : Fin Nτ ↦ η i * ρ + δ i)
    let MPlus : ℝ := max (1 : ℝ) (Finset.univ.sup' Finset.univ_nonempty (fun i : Fin Nτ ↦ ‖Aη i‖))
    let Kact : ℕ := Nat.floor (MPlus ^ 2 * ‖c₀ - cStar‖ ^ 2 / ((τ - 1) ^ 2 * epsMin ^ 2))
    ∃ nStar ≤ n₀ + Nτ * Kact,
      (∀ n ≥ nStar, resesopIter Aη vδ η δ ρ τ K J c₀ n =
        resesopIter Aη vδ η δ ρ τ K J c₀ nStar) ∧
      resesopIter Aη vδ η δ ρ τ K J c₀ nStar ∈ K ∧
      ∀ i : Fin Nτ,
        ‖Aη i (resesopIter Aη vδ η δ ρ τ K J c₀ nStar) - vδ i‖ ≤ τ * (η i * ρ + δ i) := by
  dsimp only
  set epsMin : ℝ := Finset.univ.inf' Finset.univ_nonempty (fun i : Fin Nτ ↦ η i * ρ + δ i)
  set MPlus : ℝ := max (1 : ℝ) (Finset.univ.sup' Finset.univ_nonempty (fun i : Fin Nτ ↦ ‖Aη i‖))
  set Kact : ℕ := Nat.floor (MPlus ^ 2 * ‖c₀ - cStar‖ ^ 2 / ((τ - 1) ^ 2 * epsMin ^ 2))
  set c := resesopIter Aη vδ η δ ρ τ K J c₀
  let actSet : Finset ℕ := (Finset.range (n₀ + (Kact + 1) * Nτ)).filter
    (fun n ↦ τ * (η (resesopModIdx Nτ n) * ρ + δ (resesopModIdx Nτ n)) <
      ‖Aη (resesopModIdx Nτ n) (c n) - vδ (resesopModIdx Nτ n)‖)
  have hcard : actSet.card ≤ Kact :=
    card_active_finset_le K J c₀ hτ hnoise hK_closed hK_conv hA hv
      hcStarK hcStar_norm hcStar_sol hJ_mem fun n hn ↦ (Finset.mem_filter.mp hn).2
  have hex_block : ∃ m < Kact + 1, ∀ k < Nτ,
      ‖Aη (resesopModIdx Nτ (n₀ + m * Nτ + k)) (c (n₀ + m * Nτ + k)) -
        vδ (resesopModIdx Nτ (n₀ + m * Nτ + k))‖ ≤
        τ * (η (resesopModIdx Nτ (n₀ + m * Nτ + k)) * ρ +
          δ (resesopModIdx Nτ (n₀ + m * Nτ + k))) := by
    by_contra hno
    push Not at hno
    have hchoose : ∀ m : Fin (Kact + 1), ∃ k < Nτ, n₀ + m.val * Nτ + k ∈ actSet := by
      intro m
      obtain ⟨k, hk_lt, hk_act⟩ := hno m.val m.isLt
      refine ⟨k, hk_lt, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, hk_act⟩⟩
      have hmul : (m.val + 1) * Nτ ≤ (Kact + 1) * Nτ := Nat.mul_le_mul_right Nτ m.isLt
      have hlt : m.val * Nτ + k < (m.val + 1) * Nτ := by
        rw [Nat.add_one_mul]
        exact Nat.add_lt_add_left hk_lt _
      omega
    choose k hk_lt hk_mem using hchoose
    let f : Fin (Kact + 1) → ℕ := fun m ↦ n₀ + m.val * Nτ + k m
    have hf_inj : Function.Injective f := by
      intro m₁ m₂ heq
      by_contra hne
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
      · have h1 : m₁.val * Nτ + k m₁ < (m₁.val + 1) * Nτ := by
          rw [Nat.add_one_mul]
          exact Nat.add_lt_add_left (hk_lt m₁) _
        have h2 : (m₁.val + 1) * Nτ ≤ m₂.val * Nτ := Nat.mul_le_mul_right Nτ hlt
        dsimp only [f] at heq
        omega
      · have h1 : m₂.val * Nτ + k m₂ < (m₂.val + 1) * Nτ := by
          rw [Nat.add_one_mul]
          exact Nat.add_lt_add_left (hk_lt m₂) _
        have h2 : (m₂.val + 1) * Nτ ≤ m₁.val * Nτ := Nat.mul_le_mul_right Nτ hlt
        dsimp only [f] at heq
        omega
    have hsub : Finset.univ.image f ⊆ actSet := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨m, _, rfl⟩
      exact hk_mem m
    have himg_card : (Finset.univ.image f).card = Kact + 1 := by
      rw [Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_fin]
    have hle : Kact + 1 ≤ actSet.card := by
      rw [← himg_card]
      exact Finset.card_le_card hsub
    omega
  obtain ⟨m, hm_lt, hm_inact⟩ := hex_block
  let nStar : ℕ := n₀ + m * Nτ
  have hnStar_le : nStar ≤ n₀ + Nτ * Kact := by
    have hm_le : m ≤ Kact := Nat.lt_succ_iff.mp hm_lt
    calc
      n₀ + m * Nτ = n₀ + Nτ * m := by rw [Nat.mul_comm]
      _ ≤ n₀ + Nτ * Kact := Nat.add_le_add_left (Nat.mul_le_mul_left Nτ hm_le) n₀
  have hnStar_mem : c nStar ∈ K := by
    by_cases hm0 : m = 0
    · simpa [nStar, hm0] using hn₀_mem
    · have hpos : 0 < m * Nτ := Nat.mul_pos (Nat.pos_of_ne_zero hm0) (NeZero.pos Nτ)
      obtain ⟨p, hp⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : nStar ≠ 0)
      rw [hp]
      exact resesopIter_succ_mem Aη vδ η δ ρ τ ⟨cStar, hcStarK⟩ hK_closed hK_conv J c₀ p
  have hc_succ : ∀ n, c (n + 1) =
      PaperLib.NormedSpace.generalizedProj K (resesopTilde Aη vδ η δ ρ τ K J c₀ n) :=
    resesopIter_succ Aη vδ η δ ρ τ K J c₀
  have hc_block : ∀ k ≤ Nτ, c (nStar + k) = c nStar := by
    intro k hk
    induction k with
    | zero => rfl
    | succ k ih =>
      have hk_lt : k < Nτ := hk
      have hprev : c (nStar + k) = c nStar := ih hk_lt.le
      have hinact := hm_inact k hk_lt
      have htilde : resesopTilde Aη vδ η δ ρ τ K J c₀ (nStar + k) = c (nStar + k) :=
        resesopTilde_eq_of_inactive Aη vδ η δ ρ τ K J c₀ hinact
      rw [← Nat.add_assoc, hc_succ (nStar + k), htilde, hprev,
        PaperLib.NormedSpace.generalizedProj_eq_self hnStar_mem]
  have hres_le : ∀ i : Fin Nτ, ‖Aη i (c nStar) - vδ i‖ ≤ τ * (η i * ρ + δ i) := by
    intro i
    obtain ⟨k, hk_lt, hk_mod⟩ := exists_resesopModIdx_eq Nτ nStar i
    have hinact := hm_inact k hk_lt
    have hck : c (nStar + k) = c nStar := hc_block k hk_lt.le
    change ‖Aη (resesopModIdx Nτ (n₀ + m * Nτ + k)) (c (n₀ + m * Nτ + k)) -
        vδ (resesopModIdx Nτ (n₀ + m * Nτ + k))‖ ≤
      τ * (η (resesopModIdx Nτ (n₀ + m * Nτ + k)) * ρ +
        δ (resesopModIdx Nτ (n₀ + m * Nτ + k))) at hinact
    have hnStar_eq : n₀ + m * Nτ = nStar := rfl
    rw [hnStar_eq, hk_mod, hck] at hinact
    exact hinact
  have hconst_add : ∀ d : ℕ, c (nStar + d) = c nStar := by
    intro d
    induction d with
    | zero => rfl
    | succ d ih =>
      have hinact : ‖Aη (resesopModIdx Nτ (nStar + d)) (c (nStar + d)) -
          vδ (resesopModIdx Nτ (nStar + d))‖ ≤
          τ * (η (resesopModIdx Nτ (nStar + d)) * ρ + δ (resesopModIdx Nτ (nStar + d))) := by
        rw [ih]
        exact hres_le _
      have htilde : resesopTilde Aη vδ η δ ρ τ K J c₀ (nStar + d) = c (nStar + d) :=
        resesopTilde_eq_of_inactive Aη vδ η δ ρ τ K J c₀ hinact
      rw [← Nat.add_assoc, hc_succ (nStar + d), htilde, ih,
        PaperLib.NormedSpace.generalizedProj_eq_self hnStar_mem]
  refine ⟨nStar, hnStar_le, fun n hn ↦ ?_, hnStar_mem, hres_le⟩
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
  exact hconst_add d

/-- **Finite-step termination under positive noise bounds**: when `1 < τ`,
`∀ i, 0 < η i * ρ + δ i`, `cStar ∈ K`, `‖cStar‖ ≤ ρ`, `A i cStar = v i`, and `∀ n, n ∈ J n`,
there exists a stopping index `nStar ≤ 1 + Nτ * K_act` after which `c_{(n)} = c_{(nStar)} ∈ K`
for all `n ≥ nStar` and every subproblem meets its Morozov discrepancy bound. -/
theorem exists_resesopIter_eq_const_and_norm_le
    {A Aη : ∀ i : Fin Nτ, H →L[ℝ] Y i} {v vδ : ∀ i : Fin Nτ, Y i}
    {η δ : Fin Nτ → ℝ} {ρ τ : ℝ} (K : Set H) (J : ℕ → Finset ℕ) (c₀ : H)
    (hτ : 1 < τ) (hnoise : ∀ i, 0 < η i * ρ + δ i)
    (hK_closed : IsClosed K) (hK_conv : Convex ℝ K)
    (hA : ∀ i, ‖A i - Aη i‖ ≤ η i) (hv : ∀ i, ‖v i - vδ i‖ ≤ δ i)
    {cStar : H} (hcStarK : cStar ∈ K) (hcStar_norm : ‖cStar‖ ≤ ρ)
    (hcStar_sol : ∀ i, A i cStar = v i) (hJ_mem : ∀ n, n ∈ J n) :
    let epsMin : ℝ := Finset.univ.inf' Finset.univ_nonempty (fun i : Fin Nτ ↦ η i * ρ + δ i)
    let MPlus : ℝ := max (1 : ℝ) (Finset.univ.sup' Finset.univ_nonempty (fun i : Fin Nτ ↦ ‖Aη i‖))
    let Kact : ℕ := Nat.floor (MPlus ^ 2 * ‖c₀ - cStar‖ ^ 2 / ((τ - 1) ^ 2 * epsMin ^ 2))
    ∃ nStar ≤ 1 + Nτ * Kact,
      (∀ n ≥ nStar, resesopIter Aη vδ η δ ρ τ K J c₀ n =
        resesopIter Aη vδ η δ ρ τ K J c₀ nStar) ∧
      resesopIter Aη vδ η δ ρ τ K J c₀ nStar ∈ K ∧
      ∀ i : Fin Nτ,
        ‖Aη i (resesopIter Aη vδ η δ ρ τ K J c₀ nStar) - vδ i‖ ≤ τ * (η i * ρ + δ i) :=
  exists_resesopIter_eq_const_from K J c₀ hτ hnoise hK_closed hK_conv hA hv
    hcStarK hcStar_norm hcStar_sol hJ_mem 1
    (resesopIter_succ_mem Aη vδ η δ ρ τ ⟨cStar, hcStarK⟩ hK_closed hK_conv J c₀ 0)

/-- **Finite-step termination from a feasible start `c₀ ∈ K`**: sharpens the stopping-index
bound in `exists_resesopIter_eq_const_and_norm_le` to `nStar ≤ Nτ * K_act`. -/
theorem exists_resesopIter_eq_const_and_norm_le_of_mem
    {A Aη : ∀ i : Fin Nτ, H →L[ℝ] Y i} {v vδ : ∀ i : Fin Nτ, Y i}
    {η δ : Fin Nτ → ℝ} {ρ τ : ℝ} (K : Set H) (J : ℕ → Finset ℕ) {c₀ : H}
    (hc₀K : c₀ ∈ K) (hτ : 1 < τ) (hnoise : ∀ i, 0 < η i * ρ + δ i)
    (hK_closed : IsClosed K) (hK_conv : Convex ℝ K)
    (hA : ∀ i, ‖A i - Aη i‖ ≤ η i) (hv : ∀ i, ‖v i - vδ i‖ ≤ δ i)
    {cStar : H} (hcStarK : cStar ∈ K) (hcStar_norm : ‖cStar‖ ≤ ρ)
    (hcStar_sol : ∀ i, A i cStar = v i) (hJ_mem : ∀ n, n ∈ J n) :
    let epsMin : ℝ := Finset.univ.inf' Finset.univ_nonempty (fun i : Fin Nτ ↦ η i * ρ + δ i)
    let MPlus : ℝ := max (1 : ℝ) (Finset.univ.sup' Finset.univ_nonempty (fun i : Fin Nτ ↦ ‖Aη i‖))
    let Kact : ℕ := Nat.floor (MPlus ^ 2 * ‖c₀ - cStar‖ ^ 2 / ((τ - 1) ^ 2 * epsMin ^ 2))
    ∃ nStar ≤ Nτ * Kact,
      (∀ n ≥ nStar, resesopIter Aη vδ η δ ρ τ K J c₀ n =
        resesopIter Aη vδ η δ ρ τ K J c₀ nStar) ∧
      resesopIter Aη vδ η δ ρ τ K J c₀ nStar ∈ K ∧
      ∀ i : Fin Nτ,
        ‖Aη i (resesopIter Aη vδ η δ ρ τ K J c₀ nStar) - vδ i‖ ≤ τ * (η i * ρ + δ i) := by
  simpa only [Nat.zero_add] using
    exists_resesopIter_eq_const_from K J c₀ hτ hnoise hK_closed hK_conv hA hv
      hcStarK hcStar_norm hcStar_sol hJ_mem 0
      (by simpa only [resesopIter_zero] using hc₀K)

private lemma norm_resesopResidual_sq_le_exact
    {A Aη : ∀ i : Fin Nτ, H →L[ℝ] Y i} {v vδ : ∀ i : Fin Nτ, Y i}
    {η δ : Fin Nτ → ℝ} {ρ τ : ℝ} (K : Set H) (J : ℕ → Finset ℕ) (c₀ : H)
    (hη : ∀ i, η i = 0) (hδ : ∀ i, δ i = 0)
    (hA : ∀ i, ‖A i - Aη i‖ ≤ η i) (hv : ∀ i, ‖v i - vδ i‖ ≤ δ i)
    {cStar : H} (hcStar_norm : ‖cStar‖ ≤ ρ) (hcStar_sol : ∀ i, A i cStar = v i)
    (hJ_mem : ∀ n, n ∈ J n) (n : ℕ) :
    let Mmax : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun i : Fin Nτ ↦ ‖A i‖)
    ‖A (resesopModIdx Nτ n) (resesopIter Aη vδ η δ ρ τ K J c₀ n) -
        v (resesopModIdx Nτ n)‖ ^ 2 ≤
      Mmax ^ 2 * ‖resesopTilde Aη vδ η δ ρ τ K J c₀ n -
        resesopIter Aη vδ η δ ρ τ K J c₀ n‖ ^ 2 := by
  dsimp only
  set i := resesopModIdx Nτ n
  set Mmax : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun i : Fin Nτ ↦ ‖A i‖)
  have hAi : Aη i = A i := by
    have h0 : ‖A i - Aη i‖ = 0 := le_antisymm (by simpa [hη i] using hA i) (norm_nonneg _)
    exact (sub_eq_zero.mp (norm_eq_zero.mp h0)).symm
  have hvi : vδ i = v i := by
    have h0 : ‖v i - vδ i‖ = 0 := le_antisymm (by simpa [hδ i] using hv i) (norm_nonneg _)
    exact (sub_eq_zero.mp (norm_eq_zero.mp h0)).symm
  set r := A i (resesopIter Aη vδ η δ ρ τ K J c₀ n) - v i
  have hr_le : ‖r‖ ≤ Mmax *
      ‖resesopTilde Aη vδ η δ ρ τ K J c₀ n - resesopIter Aη vδ η δ ρ τ K J c₀ n‖ := by
    rcases eq_or_lt_of_le (norm_nonneg r) with hr0 | hr_pos
    · rw [← hr0]
      have hM : 0 ≤ Mmax := (norm_nonneg (A i)).trans
        (Finset.le_sup' (fun j : Fin Nτ ↦ ‖A j‖) (Finset.mem_univ i))
      exact mul_nonneg hM (norm_nonneg _)
    · have hact : τ * (η i * ρ + δ i) <
          ‖Aη i (resesopIter Aη vδ η δ ρ τ K J c₀ n) - vδ i‖ := by
        simpa [hη i, hδ i, hAi, hvi] using hr_pos
      have hlow := norm_resesopResidual_sub_le_opNorm_mul K J c₀ hA hv hcStar_norm hcStar_sol
        (hJ_mem n) hact
      dsimp only at hlow
      rw [hAi, hvi, hη i, hδ i, zero_mul, add_zero, sub_zero] at hlow
      have hM_le : ‖A i‖ ≤ Mmax := Finset.le_sup' (fun j : Fin Nτ ↦ ‖A j‖) (Finset.mem_univ i)
      exact hlow.trans (mul_le_mul_of_nonneg_right hM_le (norm_nonneg _))
  calc
    ‖r‖ ^ 2 ≤ (Mmax * ‖resesopTilde Aη vδ η δ ρ τ K J c₀ n -
        resesopIter Aη vδ η δ ρ τ K J c₀ n‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg r) hr_le 2
    _ = Mmax ^ 2 * ‖resesopTilde Aη vδ η δ ρ τ K J c₀ n -
        resesopIter Aη vδ η δ ρ τ K J c₀ n‖ ^ 2 := by ring

/-- **Square-summability of cyclic residuals in the exact-data regime**: when `η = 0` and `δ = 0`,
`n ↦ ‖A [n] (c_{(n)}) - v [n]‖ ^ 2` is summable. -/
theorem summable_norm_resesopResidual_sq_exact
    {A Aη : ∀ i : Fin Nτ, H →L[ℝ] Y i} {v vδ : ∀ i : Fin Nτ, Y i}
    {η δ : Fin Nτ → ℝ} {ρ : ℝ} (τ : ℝ) {K : Set H} (J : ℕ → Finset ℕ) (c₀ : H)
    (hη : ∀ i, η i = 0) (hδ : ∀ i, δ i = 0)
    (hK_closed : IsClosed K) (hK_conv : Convex ℝ K)
    (hA : ∀ i, ‖A i - Aη i‖ ≤ η i) (hv : ∀ i, ‖v i - vδ i‖ ≤ δ i)
    {cStar : H} (hcStarK : cStar ∈ K) (hcStar_norm : ‖cStar‖ ≤ ρ)
    (hcStar_sol : ∀ i, A i cStar = v i) (hJ_mem : ∀ n, n ∈ J n) :
    Summable (fun n ↦ ‖A (resesopModIdx Nτ n) (resesopIter Aη vδ η δ ρ τ K J c₀ n) -
      v (resesopModIdx Nτ n)‖ ^ 2) := by
  let Mmax : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun i : Fin Nτ ↦ ‖A i‖)
  have hsum := (summable_norm_resesopTilde_sub_sq τ J c₀ hK_closed hK_conv hA hv
    hcStarK hcStar_norm hcStar_sol).mul_left (Mmax ^ 2)
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_) hsum
  exact norm_resesopResidual_sq_le_exact K J c₀ hη hδ hA hv hcStar_norm hcStar_sol hJ_mem n

/-- **Exact-data `ℓ²` residual bound**: when `η = 0` and `δ = 0`,
`∑' n, ‖A [n] (c_{(n)}) - v [n]‖ ^ 2 ≤ M_max ^ 2 * ‖c₀ - cStar‖ ^ 2`. -/
theorem tsum_norm_resesopResidual_sq_exact_le
    {A Aη : ∀ i : Fin Nτ, H →L[ℝ] Y i} {v vδ : ∀ i : Fin Nτ, Y i}
    {η δ : Fin Nτ → ℝ} {ρ : ℝ} (τ : ℝ) {K : Set H} (J : ℕ → Finset ℕ) (c₀ : H)
    (hη : ∀ i, η i = 0) (hδ : ∀ i, δ i = 0)
    (hK_closed : IsClosed K) (hK_conv : Convex ℝ K)
    (hA : ∀ i, ‖A i - Aη i‖ ≤ η i) (hv : ∀ i, ‖v i - vδ i‖ ≤ δ i)
    {cStar : H} (hcStarK : cStar ∈ K) (hcStar_norm : ‖cStar‖ ≤ ρ)
    (hcStar_sol : ∀ i, A i cStar = v i) (hJ_mem : ∀ n, n ∈ J n) :
    let Mmax : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun i : Fin Nτ ↦ ‖A i‖)
    ∑' n, ‖A (resesopModIdx Nτ n) (resesopIter Aη vδ η δ ρ τ K J c₀ n) -
        v (resesopModIdx Nτ n)‖ ^ 2 ≤ Mmax ^ 2 * ‖c₀ - cStar‖ ^ 2 := by
  dsimp only
  set Mmax : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun i : Fin Nτ ↦ ‖A i‖)
  have hsum_res := summable_norm_resesopResidual_sq_exact τ J c₀ hη hδ hK_closed hK_conv hA hv
    hcStarK hcStar_norm hcStar_sol hJ_mem
  have hsum_step := summable_norm_resesopTilde_sub_sq τ J c₀ hK_closed hK_conv hA hv
    hcStarK hcStar_norm hcStar_sol
  have hle := Summable.tsum_le_tsum (fun n ↦
    norm_resesopResidual_sq_le_exact K J c₀ hη hδ hA hv hcStar_norm hcStar_sol hJ_mem n)
    hsum_res (hsum_step.mul_left (Mmax ^ 2))
  rw [tsum_mul_left] at hle
  have htsum_step := tsum_norm_resesopTilde_sub_sq_le τ J c₀ hK_closed hK_conv hA hv
    hcStarK hcStar_norm hcStar_sol
  exact hle.trans (mul_le_mul_of_nonneg_left htsum_step (sq_nonneg Mmax))

/-- Convergence of the cyclic residual norms `‖A [n] (c_{(n)}) - v [n]‖ → 0` when `η = 0` and
`δ = 0`. -/
theorem tendsto_norm_resesopResidual_exact
    {A Aη : ∀ i : Fin Nτ, H →L[ℝ] Y i} {v vδ : ∀ i : Fin Nτ, Y i}
    {η δ : Fin Nτ → ℝ} {ρ : ℝ} (τ : ℝ) {K : Set H} (J : ℕ → Finset ℕ) (c₀ : H)
    (hη : ∀ i, η i = 0) (hδ : ∀ i, δ i = 0)
    (hK_closed : IsClosed K) (hK_conv : Convex ℝ K)
    (hA : ∀ i, ‖A i - Aη i‖ ≤ η i) (hv : ∀ i, ‖v i - vδ i‖ ≤ δ i)
    {cStar : H} (hcStarK : cStar ∈ K) (hcStar_norm : ‖cStar‖ ≤ ρ)
    (hcStar_sol : ∀ i, A i cStar = v i) (hJ_mem : ∀ n, n ∈ J n) :
    Tendsto (fun n ↦ ‖A (resesopModIdx Nτ n) (resesopIter Aη vδ η δ ρ τ K J c₀ n) -
      v (resesopModIdx Nτ n)‖) atTop (𝓝 0) := by
  have hlim_sq := (summable_norm_resesopResidual_sq_exact τ J c₀ hη hδ hK_closed hK_conv hA hv
    hcStarK hcStar_norm hcStar_sol hJ_mem).tendsto_atTop_zero
  have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hlim_sq
  simpa only [Function.comp_def, Real.sqrt_zero, Real.sqrt_sq (norm_nonneg _)] using hsqrt

/-- **Exact-data subproblem residual convergence**: when `η = 0` and `δ = 0`, every individual
subproblem residual `‖A i (c_{(n)}) - v i‖` converges to `0` as `n → ∞`. -/
theorem tendsto_norm_apply_resesopIter_sub_exact
    {A Aη : ∀ i : Fin Nτ, H →L[ℝ] Y i} {v vδ : ∀ i : Fin Nτ, Y i}
    {η δ : Fin Nτ → ℝ} {ρ : ℝ} (τ : ℝ) {K : Set H} (J : ℕ → Finset ℕ) (c₀ : H)
    (hη : ∀ i, η i = 0) (hδ : ∀ i, δ i = 0)
    (hK_closed : IsClosed K) (hK_conv : Convex ℝ K)
    (hA : ∀ i, ‖A i - Aη i‖ ≤ η i) (hv : ∀ i, ‖v i - vδ i‖ ≤ δ i)
    {cStar : H} (hcStarK : cStar ∈ K) (hcStar_norm : ‖cStar‖ ≤ ρ)
    (hcStar_sol : ∀ i, A i cStar = v i) (hJ_mem : ∀ n, n ∈ J n) (i : Fin Nτ) :
    Tendsto (fun n ↦ ‖A i (resesopIter Aη vδ η δ ρ τ K J c₀ n) - v i‖) atTop (𝓝 0) := by
  classical
  set c := resesopIter Aη vδ η δ ρ τ K J c₀
  let k : ℕ → ℕ := fun n ↦ (exists_resesopModIdx_eq Nτ n i).choose
  have hk_lt : ∀ n, k n < Nτ := fun n ↦ (exists_resesopModIdx_eq Nτ n i).choose_spec.1
  have hk_mod : ∀ n, resesopModIdx Nτ (n + k n) = i :=
    fun n ↦ (exists_resesopModIdx_eq Nτ n i).choose_spec.2
  have hres_lim := tendsto_norm_resesopResidual_exact τ J c₀ hη hδ hK_closed hK_conv hA hv
    hcStarK hcStar_norm hcStar_sol hJ_mem
  have hidx_lim : Tendsto (fun n ↦ n + k n) atTop atTop :=
    tendsto_atTop_mono (fun n ↦ Nat.le_add_right n (k n)) tendsto_id
  have hshifted_res : Tendsto
      (fun n ↦ ‖A (resesopModIdx Nτ (n + k n)) (c (n + k n)) - v (resesopModIdx Nτ (n + k n))‖)
      atTop (𝓝 0) := hres_lim.comp hidx_lim
  have hstep_lim := tendsto_norm_resesopIter_succ_sub_self τ J c₀ hK_closed hK_conv hA hv
    hcStarK hcStar_norm hcStar_sol
  have hsum_lim :
      Tendsto (fun n ↦ ∑ s ∈ Finset.range Nτ, ‖c (n + s + 1) - c (n + s)‖) atTop (𝓝 0) := by
    have hlim_k : ∀ k : ℕ,
        Tendsto (fun n ↦ ∑ s ∈ Finset.range k, ‖c (n + s + 1) - c (n + s)‖) atTop (𝓝 0) := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        have hstep_k : Tendsto (fun n ↦ ‖c (n + k + 1) - c (n + k)‖) atTop (𝓝 0) := by
          have hshift : Tendsto (fun n : ℕ ↦ n + k) atTop atTop := tendsto_add_atTop_nat k
          simpa only [Function.comp_def] using hstep_lim.comp hshift
        simpa only [Finset.sum_range_succ, add_zero] using ih.add hstep_k
    exact hlim_k Nτ
  have hbound_lim :
      Tendsto (fun n ↦
          ‖A (resesopModIdx Nτ (n + k n)) (c (n + k n)) - v (resesopModIdx Nτ (n + k n))‖ +
            ‖A i‖ * ∑ s ∈ Finset.range Nτ, ‖c (n + s + 1) - c (n + s)‖)
        atTop (𝓝 0) := by
    simpa only [mul_zero, add_zero] using hshifted_res.add (tendsto_const_nhds.mul hsum_lim)
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hbound_lim
  have htri : ‖A i (c n) - v i‖ ≤
      ‖A i (c (n + k n)) - v i‖ + ‖A i‖ * ‖c n - c (n + k n)‖ := by
    calc
      ‖A i (c n) - v i‖ = ‖(A i (c (n + k n)) - v i) + A i (c n - c (n + k n))‖ := by
        rw [map_sub]
        congr 1
        abel
      _ ≤ ‖A i (c (n + k n)) - v i‖ + ‖A i (c n - c (n + k n))‖ := norm_add_le _ _
      _ ≤ ‖A i (c (n + k n)) - v i‖ + ‖A i‖ * ‖c n - c (n + k n)‖ :=
        add_le_add_right (ContinuousLinearMap.le_opNorm _ _) _
  have htel : c n - c (n + k n) = ∑ s ∈ Finset.range (k n), (c (n + s) - c (n + s + 1)) := by
    have h := Finset.sum_range_sub' (fun s ↦ c (n + s)) (k n)
    simpa only [Nat.add_zero, Nat.add_assoc] using h.symm
  have hdiff_le : ‖c n - c (n + k n)‖ ≤
      ∑ s ∈ Finset.range Nτ, ‖c (n + s + 1) - c (n + s)‖ := by
    calc
      ‖c n - c (n + k n)‖ = ‖∑ s ∈ Finset.range (k n), (c (n + s) - c (n + s + 1))‖ := by
        rw [htel]
      _ ≤ ∑ s ∈ Finset.range (k n), ‖c (n + s) - c (n + s + 1)‖ := norm_sum_le _ _
      _ = ∑ s ∈ Finset.range (k n), ‖c (n + s + 1) - c (n + s)‖ := by
        refine Finset.sum_congr rfl fun s _ ↦ norm_sub_rev _ _
      _ ≤ ∑ s ∈ Finset.range Nτ, ‖c (n + s + 1) - c (n + s)‖ :=
        Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.range_mono (hk_lt n).le) (fun _ _ _ ↦ norm_nonneg _)
  have hmod_eq : ‖A i (c (n + k n)) - v i‖ =
      ‖A (resesopModIdx Nτ (n + k n)) (c (n + k n)) - v (resesopModIdx Nτ (n + k n))‖ := by
    rw [hk_mod n]
  rw [hmod_eq] at htri
  calc
    ‖A i (c n) - v i‖ ≤
        ‖A (resesopModIdx Nτ (n + k n)) (c (n + k n)) - v (resesopModIdx Nτ (n + k n))‖ +
          ‖A i‖ * ‖c n - c (n + k n)‖ := htri
    _ ≤ ‖A (resesopModIdx Nτ (n + k n)) (c (n + k n)) - v (resesopModIdx Nτ (n + k n))‖ +
        ‖A i‖ * ∑ s ∈ Finset.range Nτ, ‖c (n + s + 1) - c (n + s)‖ :=
      add_le_add_right (mul_le_mul_of_nonneg_left hdiff_le (norm_nonneg _)) _

end TerminationAndExact

end Convergence

end PaperLib.Optimization
