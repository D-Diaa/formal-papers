/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.NonlinearPotentialPDE.BallDirichletSolver
public import PaperLib.Analysis.NonlinearPotentialPDE.BallEvansKrylov
public import PaperLib.Analysis.NonlinearPotentialPDE.BallHessianEstimate
public import PaperLib.Analysis.NonlinearPotentialPDE.HolderNemytskii
public import PaperLib.Analysis.NonlinearPotentialPDE.InteriorRegularityBootstrap

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Topology.Connected.Basic

/-!
# Classical Dirichlet Solver for the $k$-Hessian Equation on the Unit Ball

Proves existence of classical `C⁴(B₁) ∩ C^{2,γ}(\overline{B₁})` admissible solutions to the
non-degenerate $k$-Hessian Dirichlet problem
`kHessianRoot k (D²v) = g` in `B₁(0)`, `v = φ` on `∂B₁(0)`
for smooth `φ, g : ℝ^{n+1} → ℝ` with `g > 0` on `closedBall 0 1`, via the continuity method
combining:

1. Strict Fréchet differentiability of smooth Nemytskii operators on `HolderSpace α X Y`
   (`HolderNemytskii.lean`) and the linear elliptic Schauder isomorphism
   `ballEllipticZeroOpEquiv` (openness).
2. The global `C²` a priori bound `exists_ball_kHessian_apriori_c2`, uniform ellipticity on
   `kHessianSubCone`, global Evans–Krylov estimate `exists_ball_evansKrylov_holder`, interior
   `C⁴` bootstrap `contDiffOn_four_of_nonlinear_elliptic`, and Arzelà–Ascoli compactness
   `BallC2ZeroHolderSpace.exists_subseq_tendsto_of_norm_le` (closedness).

## Main declarations

* `TauCeti.PDE.exists_ball_kHessian_classical_sol`: classical `C⁴(B₁) ∩ C²(\overline{B₁})`
  admissible Dirichlet solver for `kHessianRoot k (D²v) = g > 0` on `B₁(0)`.
-/

public section

noncomputable section

open Filter InnerProductSpace MeasureTheory Metric Set Topology
open scoped BoundedContinuousFunction ContDiff ENNReal NNReal RealInnerProductSpace

namespace TauCeti.PDE

/-! ### Section 1: Linearization and Local Openness on the Unit Ball -/

section BallKHessianOpenness

variable {n : ℕ} {α : ℝ≥0}

local notation "E" => EuclideanSpace ℝ (Fin (n + 1))
local notation "Bilin" => (EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ]
  EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ)

local instance : Nonempty (closedBall (0 : E) 1) :=
  ⟨⟨0, mem_closedBall_self zero_le_one⟩⟩

/-- Nonlinear $k$-Hessian operator on zero-boundary `C^{2,α}` perturbations around a background
Hessian field `B₀`. -/
def kHessianHolderOp (k : ℕ) (B₀ : HolderSpace α (closedBall (0 : E) 1) Bilin)
    (w : BallC2ZeroHolderSpace α n) : HolderSpace α (closedBall (0 : E) 1) ℝ :=
  nemytskiiHolder (kHessianRoot (n := n) k)
    (B₀ + BallC2HolderSpace.secondFDerivCLM (BallC2ZeroHolderSpace.toBallC2CLM w))

theorem kHessianHolderOp_apply_of_cone {k : ℕ} (hk1 : 1 ≤ k)
    {B₀ : HolderSpace α (closedBall (0 : E) 1) Bilin} {w : BallC2ZeroHolderSpace α n}
    (hcone : ∀ x : closedBall (0 : E) 1,
      B₀ x + w.toBallC2.secondFDeriv x ∈ kHessianCone (n := n) k)
    (x : closedBall (0 : E) 1) :
    kHessianHolderOp k B₀ w x = kHessianRoot k (B₀ x + w.toBallC2.secondFDeriv x) := by
  let f : HolderSpace α (closedBall (0 : E) 1) Bilin :=
    B₀ + BallC2HolderSpace.secondFDerivCLM (BallC2ZeroHolderSpace.toBallC2CLM w)
  have hf_eq : ∀ y : closedBall (0 : E) 1, f y = B₀ y + w.toBallC2.secondFDeriv y := fun y => by
    simp [f, HolderSpace.add_apply, BallC2HolderSpace.secondFDerivCLM_apply,
      BallC2ZeroHolderSpace.toBallC2CLM_apply]
  have hf_cone : ∀ y : closedBall (0 : E) 1, f y ∈ kHessianCone (n := n) k := fun y => by
    rw [hf_eq y]; exact hcone y
  obtain ⟨δ, K, hδ, hK_comp, hK_sub, htube⟩ :=
    exists_compact_tube_subset (isOpen_kHessianCone (n := n) k) hf_cone
  obtain ⟨hc, hh⟩ := memHolder_comp_of_tube (f₀ := f) (f := f)
    (isOpen_kHessianCone (n := n) k) hK_comp hK_sub hδ htube
    ((contDiffOn_kHessianRoot hk1).of_le (by norm_num)) (fun y => by simp; linarith)
  simpa only [kHessianHolderOp, hf_eq x] using nemytskiiHolder_apply_of_memHolder hc hh x

private theorem hasStrictFDerivAt_kHessianHolderOp {k : ℕ} (hk1 : 1 ≤ k)
    (B₀ : HolderSpace α (closedBall (0 : E) 1) Bilin)
    (w₀ : BallC2ZeroHolderSpace α n)
    (hw₀_cone : ∀ x : closedBall (0 : E) 1,
      B₀ x + w₀.toBallC2.secondFDeriv x ∈ kHessianCone (n := n) k) :
    let S : BallC2ZeroHolderSpace α n →L[ℝ] HolderSpace α (closedBall (0 : E) 1) Bilin :=
      BallC2HolderSpace.secondFDerivCLM.comp BallC2ZeroHolderSpace.toBallC2CLM
    ∃ DG₀ : HolderSpace α (closedBall (0 : E) 1) (Bilin →L[ℝ] ℝ),
      (∀ x : closedBall (0 : E) 1,
        DG₀ x = _root_.fderiv ℝ (kHessianRoot k) (B₀ x + w₀.toBallC2.secondFDeriv x)) ∧
      HasStrictFDerivAt (kHessianHolderOp k B₀) ((holderApplyCLM DG₀).comp S) w₀ := by
  intro S
  let f₀ : HolderSpace α (closedBall (0 : E) 1) Bilin := B₀ + S w₀
  have hf₀_eq : ∀ x : closedBall (0 : E) 1, f₀ x = B₀ x + w₀.toBallC2.secondFDeriv x := fun x => by
    simp only [f₀, S, HolderSpace.add_apply, ContinuousLinearMap.comp_apply,
      BallC2ZeroHolderSpace.toBallC2CLM_apply, BallC2HolderSpace.secondFDerivCLM_apply]
  have hf₀_cone : ∀ x : closedBall (0 : E) 1, f₀ x ∈ kHessianCone (n := n) k := fun x => by
    rw [hf₀_eq x]; exact hw₀_cone x
  obtain ⟨DG₀, hDG₀, hstrict_N⟩ := hasStrictFDerivAt_nemytskiiHolder
    (isOpen_kHessianCone (n := n) k) ((contDiffOn_kHessianRoot hk1).of_le (by norm_num)) hf₀_cone
  have haff : HasStrictFDerivAt (fun w : BallC2ZeroHolderSpace α n => B₀ + S w) S w₀ :=
    (hasStrictFDerivAt_const B₀ w₀).add S.hasStrictFDerivAt |>.congr_fderiv (by simp)
  have hcomp := hstrict_N.comp w₀ haff
  have hop_eq : (fun w : BallC2ZeroHolderSpace α n => nemytskiiHolder (kHessianRoot k) (B₀ + S w)) =
      kHessianHolderOp k B₀ := funext fun w => by
    simp only [kHessianHolderOp, S, ContinuousLinearMap.comp_apply,
      BallC2ZeroHolderSpace.toBallC2CLM_apply, BallC2HolderSpace.secondFDerivCLM_apply]
  rw [hop_eq] at hcomp
  exact ⟨DG₀, fun x => by rw [hDG₀ x, hf₀_eq x], hcomp⟩

private theorem holderApplyCLM_comp_eq_ballElliptic {k : ℕ} (hα1 : α < 1)
    (B₀ : HolderSpace α (closedBall (0 : E) 1) Bilin)
    (w₀ : BallC2ZeroHolderSpace α n)
    (DG₀ : HolderSpace α (closedBall (0 : E) 1) (Bilin →L[ℝ] ℝ))
    (hDG₀ : ∀ x : closedBall (0 : E) 1,
      DG₀ x = _root_.fderiv ℝ (kHessianRoot k) (B₀ x + w₀.toBallC2.secondFDeriv x))
    (a : Fin (n + 1) → Fin (n + 1) → HolderSpace α (closedBall (0 : E) 1) ℝ)
    (ha : ∀ i j, a i j =
      HolderSpace.compLeftL (ContinuousLinearMap.apply ℝ ℝ (basisBilin i j)) DG₀) :
    (holderApplyCLM DG₀).comp
        (BallC2HolderSpace.secondFDerivCLM.comp BallC2ZeroHolderSpace.toBallC2CLM) =
      ballEllipticZeroOpCLM hα1.le a 0 0 := by
  ext w x
  rw [ContinuousLinearMap.comp_apply, holderApplyCLM_apply, hDG₀ x,
    ballEllipticZeroOpCLM_apply]
  simp only [ContinuousLinearMap.comp_apply, BallC2ZeroHolderSpace.toBallC2CLM_apply,
    BallC2HolderSpace.secondFDerivCLM_apply, Pi.zero_apply, HolderSpace.zero_apply,
    zero_mul, Finset.sum_const_zero, add_zero]
  rw [fderiv_bilin_eq_sum_gradMat]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [ha i j, HolderSpace.compLeftL_apply, ContinuousLinearMap.apply_apply, hDG₀ x,
    gradMat_apply]

private theorem exists_DG0_coeff_uniformElliptic {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ n + 1)
    (B₀ : HolderSpace α (closedBall (0 : E) 1) Bilin)
    (w₀ : BallC2ZeroHolderSpace α n)
    (hw₀_cone : ∀ x : closedBall (0 : E) 1,
      B₀ x + w₀.toBallC2.secondFDeriv x ∈ kHessianCone (n := n) k)
    (a : Fin (n + 1) → Fin (n + 1) → HolderSpace α (closedBall (0 : E) 1) ℝ)
    (ha : ∀ i j (x : closedBall (0 : E) 1), a i j x =
      _root_.fderiv ℝ (kHessianRoot k) (B₀ x + w₀.toBallC2.secondFDeriv x) (basisBilin i j)) :
    ∃ lam : ℝ, 0 < lam ∧ ∀ (x : closedBall (0 : E) 1) (ξ : E),
      lam * ‖ξ‖ ^ 2 ≤ (Matrix.of fun i j => a i j x).toQuadraticForm' ξ := by
  let f₀ : HolderSpace α (closedBall (0 : E) 1) Bilin :=
    B₀ + w₀.toBallC2.secondFDeriv
  have hf₀_eq : ∀ x : closedBall (0 : E) 1, f₀ x = B₀ x + w₀.toBallC2.secondFDeriv x := fun x =>
    HolderSpace.add_apply B₀ w₀.toBallC2.secondFDeriv x
  have hf₀_cone : ∀ x : closedBall (0 : E) 1, f₀ x ∈ kHessianCone (n := n) k := fun x =>
    (hf₀_eq x).symm ▸ hw₀_cone x
  have hroot_pos : ∀ x : closedBall (0 : E) 1, 0 < kHessianRoot k (f₀ x) := fun x =>
    Real.rpow_pos_of_pos ((hf₀_cone x).2 k hk1 le_rfl) _
  have hroot_cont : Continuous (fun x : closedBall (0 : E) 1 => kHessianRoot k (f₀ x)) :=
    (continuous_kHessianRoot k).comp f₀.continuous
  obtain ⟨xmin, _, hxmin⟩ := isCompact_univ.exists_isMinOn univ_nonempty hroot_cont.continuousOn
  set c₀ : ℝ := kHessianRoot k (f₀ xmin) / 2
  have hc₀ : 0 < c₀ := half_pos (hroot_pos xmin)
  set R₀ : ℝ := ‖f₀‖ + 1
  have hR₀ : 0 < R₀ := by positivity
  have hf₀_sub : ∀ x : closedBall (0 : E) 1, f₀ x ∈ kHessianSubCone (n := n) k c₀ R₀ := fun x =>
    ⟨hf₀_cone x, lt_of_lt_of_le (half_lt_self (hroot_pos xmin)) (hxmin (mem_univ x)),
      (HolderSpace.norm_apply_le f₀ x).trans_lt (by linarith)⟩
  obtain ⟨lam, _, hlam, _, hell⟩ := exists_kHessianSubCone_uniformElliptic (n := n) hk1 hkN hc₀ hR₀
  refine ⟨lam, hlam, fun x ξ => ?_⟩
  have hmat : (Matrix.of fun i j => a i j x) = gradMat (kHessianRoot k) (f₀ x) := by
    ext i j
    simp only [Matrix.of_apply, ha i j x, ← hf₀_eq x, gradMat_apply]
  exact (congrArg (fun M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ => M.toQuadraticForm' ξ)
    hmat).symm ▸ (hell (f₀ x) (hf₀_sub x)).1 ξ

private theorem exists_kHessianHolderOp_equiv_of_DG0 {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ n + 1)
    (hα : 0 < α) (hα1 : α < 1)
    (B₀ : HolderSpace α (closedBall (0 : E) 1) Bilin)
    (w₀ : BallC2ZeroHolderSpace α n)
    (hw₀_cone : ∀ x : closedBall (0 : E) 1,
      B₀ x + w₀.toBallC2.secondFDeriv x ∈ kHessianCone (n := n) k)
    (DG₀ : HolderSpace α (closedBall (0 : E) 1) (Bilin →L[ℝ] ℝ))
    (hDG₀ : ∀ x : closedBall (0 : E) 1,
      DG₀ x = _root_.fderiv ℝ (kHessianRoot k) (B₀ x + w₀.toBallC2.secondFDeriv x)) :
    ∃ e : BallC2ZeroHolderSpace α n ≃L[ℝ] HolderSpace α (closedBall (0 : E) 1) ℝ,
      (e : BallC2ZeroHolderSpace α n →L[ℝ] HolderSpace α (closedBall (0 : E) 1) ℝ) =
        (holderApplyCLM DG₀).comp
          (BallC2HolderSpace.secondFDerivCLM.comp BallC2ZeroHolderSpace.toBallC2CLM) := by
  let a : Fin (n + 1) → Fin (n + 1) → HolderSpace α (closedBall (0 : E) 1) ℝ :=
    fun i j => HolderSpace.compLeftL (ContinuousLinearMap.apply ℝ ℝ (basisBilin i j)) DG₀
  have hlin_eq := holderApplyCLM_comp_eq_ballElliptic hα1 B₀ w₀ DG₀ hDG₀ a (fun _ _ => rfl)
  obtain ⟨lam, hlam, ha_ell⟩ :=
    exists_DG0_coeff_uniformElliptic hk1 hkN B₀ w₀ hw₀_cone a fun i j x => by
      simp only [a, HolderSpace.compLeftL_apply, ContinuousLinearMap.apply_apply, hDG₀ x]
  refine ⟨ballEllipticZeroOpEquiv hα hα1 a 0 0 hlam ha_ell (fun _ => le_rfl), ?_⟩
  rw [hlin_eq]
  exact ContinuousLinearMap.ext fun w =>
    ballEllipticZeroOpEquiv_apply hα hα1 a 0 0 hlam ha_ell (fun _ => le_rfl) w

/-- **Local openness of the $k$-Hessian operator in `BallC2ZeroHolderSpace α n`.**
If `w₀` is an admissible solution, then every right-hand side `h` sufficiently close to
`kHessianHolderOp k B₀ w₀` in `HolderSpace α (closedBall 0 1) ℝ` admits an admissible solution
`w ∈ BallC2ZeroHolderSpace α n`. -/
theorem kHessianHolderOp_eventually_solvable {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ n + 1)
    (hα : 0 < α) (hα1 : α < 1)
    (B₀ : HolderSpace α (closedBall (0 : E) 1) Bilin)
    (w₀ : BallC2ZeroHolderSpace α n)
    (hw₀_cone : ∀ x : closedBall (0 : E) 1,
      B₀ x + w₀.toBallC2.secondFDeriv x ∈ kHessianCone (n := n) k) :
    ∃ ε > 0, ∀ h : HolderSpace α (closedBall (0 : E) 1) ℝ,
      ‖h - kHessianHolderOp k B₀ w₀‖ < ε →
      ∃ w : BallC2ZeroHolderSpace α n,
        (∀ x : closedBall (0 : E) 1,
          B₀ x + w.toBallC2.secondFDeriv x ∈ kHessianCone (n := n) k) ∧
        (∀ x : closedBall (0 : E) 1,
          kHessianRoot k (B₀ x + w.toBallC2.secondFDeriv x) = h x) := by
  let S : BallC2ZeroHolderSpace α n →L[ℝ] HolderSpace α (closedBall (0 : E) 1) Bilin :=
    BallC2HolderSpace.secondFDerivCLM.comp BallC2ZeroHolderSpace.toBallC2CLM
  let f₀ : HolderSpace α (closedBall (0 : E) 1) Bilin := B₀ + S w₀
  have hf₀_cone : ∀ x : closedBall (0 : E) 1, f₀ x ∈ kHessianCone (n := n) k := fun x => by
    simpa [f₀, S, HolderSpace.add_apply, BallC2HolderSpace.secondFDerivCLM_apply,
      BallC2ZeroHolderSpace.toBallC2CLM_apply] using hw₀_cone x
  obtain ⟨DG₀, hDG₀, hstrict_op⟩ := hasStrictFDerivAt_kHessianHolderOp hk1 B₀ w₀ hw₀_cone
  obtain ⟨e, he_coe⟩ :=
    exists_kHessianHolderOp_equiv_of_DG0 hk1 hkN hα hα1 B₀ w₀ hw₀_cone DG₀ hDG₀
  have hstrict_e : HasStrictFDerivAt (kHessianHolderOp k B₀)
      (e : BallC2ZeroHolderSpace α n →L[ℝ] HolderSpace α (closedBall (0 : E) 1) ℝ) w₀ := by
    rwa [he_coe]
  -- Open cone neighborhood around w₀
  obtain ⟨δ, K, hδ, _, hK_sub, htube⟩ :=
    exists_compact_tube_subset (isOpen_kHessianCone (n := n) k) hf₀_cone
  have hinv_r := hstrict_e.eventually_right_inverse
  have hinv_t := hstrict_e.localInverse_tendsto
  have hball_nhds : ball w₀ δ ∈ 𝓝 w₀ := Metric.ball_mem_nhds w₀ hδ
  have hev : ∀ᶠ h in 𝓝 (kHessianHolderOp k B₀ w₀),
      kHessianHolderOp k B₀ (hstrict_e.localInverse _ _ _ h) = h ∧
      hstrict_e.localInverse _ _ _ h ∈ ball w₀ δ :=
    hinv_r.and (hinv_t.eventually hball_nhds)
  obtain ⟨ε, hε, hball_ev⟩ := Metric.eventually_nhds_iff_ball.1 hev
  refine ⟨ε, hε, fun h hh => ?_⟩
  have hh_mem : h ∈ ball (kHessianHolderOp k B₀ w₀) ε := by
    rwa [mem_ball, dist_eq_norm]
  obtain ⟨hsol, hw_ball⟩ := hball_ev h hh_mem
  let w : BallC2ZeroHolderSpace α n := hstrict_e.localInverse _ _ _ h
  have hw_cone : ∀ x : closedBall (0 : E) 1,
      B₀ x + w.toBallC2.secondFDeriv x ∈ kHessianCone (n := n) k := fun x => by
    have hdist : ‖(B₀ x + w.toBallC2.secondFDeriv x) - f₀ x‖ ≤ δ := by
      have hEq : (B₀ x + w.toBallC2.secondFDeriv x) - f₀ x =
          (w.toBallC2.secondFDeriv - w₀.toBallC2.secondFDeriv) x := by
        simp only [f₀, S, ContinuousLinearMap.comp_apply, BallC2ZeroHolderSpace.toBallC2CLM_apply,
          BallC2HolderSpace.secondFDerivCLM_apply, HolderSpace.add_apply, HolderSpace.sub_apply]
        abel
      rw [hEq]
      have h1 := HolderSpace.norm_apply_le (w.toBallC2.secondFDeriv - w₀.toBallC2.secondFDeriv) x
      have h2 : ‖(w - w₀).toBallC2.secondFDeriv‖ ≤ ‖w - w₀‖ := by
        rw [← BallC2ZeroHolderSpace.norm_toBallC2]
        exact (w - w₀).toBallC2.norm_secondFDeriv_le
      have h3 : ‖w - w₀‖ < δ := by simpa [w, mem_ball, dist_eq_norm] using hw_ball
      exact h1.trans (h2.trans h3.le)
    exact hK_sub (htube x (by rw [mem_closedBall, dist_eq_norm]; exact hdist))
  refine ⟨w, hw_cone, fun x => ?_⟩
  rw [← kHessianHolderOp_apply_of_cone hk1 hw_cone x, hsol]

end BallKHessianOpenness

/-! ### Section 3: Interior $C^4$ Bootstrap and Global $C^{2,\gamma}$ A Priori Bound -/

section BallKHessianBootstrap

variable {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin (n + 1))
local notation "Bilin" => (EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ]
  EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ)

/-- Convert a norm Hölder bound on `s ⊆ E` into `HolderOnWith`. -/
private lemma holderOnWith_of_norm_bound {F : Type*} [NormedAddCommGroup F] {α K : ℝ≥0}
    {f : E → F} {s : Set E}
    (h : ∀ x ∈ s, ∀ y ∈ s, ‖f x - f y‖ ≤ (K : ℝ) * ‖x - y‖ ^ (α : ℝ)) :
    HolderOnWith K α f s := fun x hx y hy => by
  rw [edist_dist, edist_dist, dist_eq_norm, dist_eq_norm,
    ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) α.coe_nonneg,
    ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul K.coe_nonneg]
  exact ENNReal.ofReal_le_ofReal (h x hx y hy)

/-- For `α ≤ 1` and `0 ≤ d ≤ 2`, we have `d ≤ 2 * d ^ (α : ℝ)`. -/
private lemma le_two_mul_rpow_of_le_two {α : ℝ≥0} (hα1 : α ≤ 1) {d : ℝ} (hd0 : 0 ≤ d)
    (hd2 : d ≤ 2) : d ≤ 2 * d ^ (α : ℝ) := by
  rcases eq_or_lt_of_le hd0 with rfl | hd_pos
  · simp [Real.rpow_nonneg le_rfl]
  have h1a : (0 : ℝ) ≤ 1 - (α : ℝ) := sub_nonneg.2 (by exact_mod_cast hα1)
  have hle1 : 1 - (α : ℝ) ≤ 1 := by linarith [α.coe_nonneg]
  have hpow : d ^ (1 - (α : ℝ)) ≤ 2 := by
    calc d ^ (1 - (α : ℝ)) ≤ (2 : ℝ) ^ (1 - (α : ℝ)) :=
          Real.rpow_le_rpow hd0 hd2 h1a
      _ ≤ (2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hle1
      _ = 2 := Real.rpow_one 2
  calc d = d ^ ((1 - (α : ℝ)) + (α : ℝ)) := by rw [sub_add_cancel, Real.rpow_one]
    _ = d ^ (1 - (α : ℝ)) * d ^ (α : ℝ) := Real.rpow_add hd_pos _ _
    _ ≤ 2 * d ^ (α : ℝ) := mul_le_mul_of_nonneg_right hpow (Real.rpow_nonneg hd0 _)

/-- Any `BallC2ZeroHolderSpace α n` admissible solution `v = φ + w` of the smooth $k$-Hessian
equation on the unit ball is automatically `ContDiffOn ℝ 4` on `ball 0 1`. -/
theorem ball_kHessian_contDiffOn_four_of_holder {k : ℕ} {α : ℝ≥0}
    (hk1 : 1 ≤ k) (hkN : k ≤ n + 1) (hα : 0 < α) (hα1 : α < 1)
    {φ g : E → ℝ} {w : BallC2ZeroHolderSpace α n}
    (hφ : ContDiff ℝ 4 φ) (hg : ContDiffOn ℝ 3 g (ball (0 : E) 1))
    (hcone : ∀ x : closedBall (0 : E) 1,
      _root_.fderiv ℝ (_root_.fderiv ℝ φ) x + w.toBallC2.secondFDeriv x ∈ kHessianCone (n := n) k)
    (hpde : ∀ x : closedBall (0 : E) 1,
      kHessianRoot k (_root_.fderiv ℝ (_root_.fderiv ℝ φ) x + w.toBallC2.secondFDeriv x) = g x) :
    ContDiffOn ℝ 4 (fun x => φ x + w.toBallC2.extend x) (ball (0 : E) 1) := by
  let v : E → ℝ := fun x => φ x + w.toBallC2.extend x
  let D2φ : E → Bilin := _root_.fderiv ℝ (_root_.fderiv ℝ φ)
  let Φ : BallC2HolderSpace α n := BallC2HolderSpace.ofContDiff (hφ.of_le (by norm_num)) hα1.le
  let f₀ : HolderSpace α (closedBall (0 : E) 1) Bilin := Φ.secondFDeriv + w.toBallC2.secondFDeriv
  have hf₀_eq : ∀ x : closedBall (0 : E) 1, f₀ x = D2φ x + w.toBallC2.secondFDeriv x := fun x => by
    simp [f₀, Φ, D2φ, HolderSpace.add_apply]
  have hv_c2 : ContDiffOn ℝ 2 v (ball (0 : E) 1) :=
    (hφ.of_le (by norm_num)).contDiffOn.add w.toBallC2.contDiffOn_extend
  have hD2v_eq : ∀ (x : E) (hx : x ∈ ball (0 : E) 1),
      _root_.fderiv ℝ (_root_.fderiv ℝ v) x = f₀ ⟨x, ball_subset_closedBall hx⟩ := fun x hx => by
    have h1 : ∀ y ∈ ball (0 : E) 1,
        HasFDerivAt v (_root_.fderiv ℝ φ y + w.toBallC2.extendFDeriv y) y := fun y hy => by
      rw [w.toBallC2.extendFDeriv_of_mem (ball_subset_closedBall hy)]
      exact ((hφ.differentiable (by norm_num) y).hasFDerivAt).add (w.toBallC2.hasFDerivAt_extend hy)
    have hev : _root_.fderiv ℝ v =ᶠ[𝓝 x]
        fun y => _root_.fderiv ℝ φ y + w.toBallC2.extendFDeriv y := by
      filter_upwards [isOpen_ball.mem_nhds hx] with y hy using (h1 y hy).fderiv
    have h2 : HasFDerivAt (fun y => _root_.fderiv ℝ φ y + w.toBallC2.extendFDeriv y)
        (D2φ x + w.toBallC2.secondFDeriv ⟨x, ball_subset_closedBall hx⟩) x :=
      (((hφ.fderiv_right (m := 3) (by norm_num)).differentiable (by norm_num) x).hasFDerivAt).add
        (w.toBallC2.hasFDerivAt_extendFDeriv hx)
    rw [hev.fderiv_eq, h2.fderiv, hf₀_eq ⟨x, ball_subset_closedBall hx⟩]
  -- Uniform subcone `kHessianSubCone k c₀ R₀` containing the compact image `f₀(closedBall 0 1)`
  have hroot_pos : ∀ x : closedBall (0 : E) 1, 0 < kHessianRoot k (f₀ x) := fun x => by
    rw [hf₀_eq x]
    exact Real.rpow_pos_of_pos ((hcone x).2 k hk1 le_rfl) _
  have hroot_cont : Continuous (fun x : closedBall (0 : E) 1 => kHessianRoot k (f₀ x)) :=
    (continuous_kHessianRoot k).comp f₀.continuous
  have hne : (univ : Set (closedBall (0 : E) 1)).Nonempty :=
    ⟨⟨0, mem_closedBall_self zero_le_one⟩, mem_univ _⟩
  obtain ⟨xmin, _, hxmin⟩ := isCompact_univ.exists_isMinOn hne hroot_cont.continuousOn
  set c₀ : ℝ := kHessianRoot k (f₀ xmin) / 2
  have hc₀ : 0 < c₀ := half_pos (hroot_pos xmin)
  set R₀ : ℝ := ‖f₀‖ + 1
  have hR₀ : 0 < R₀ := by positivity
  have hf₀_sub : ∀ x : closedBall (0 : E) 1, f₀ x ∈ kHessianSubCone (n := n) k c₀ R₀ := fun x =>
    ⟨by rw [hf₀_eq x]; exact hcone x,
      lt_of_lt_of_le (half_lt_self (hroot_pos xmin)) (hxmin (mem_univ x)),
      (HolderSpace.norm_apply_le f₀ x).trans_lt (by linarith)⟩
  obtain ⟨lam, Lam, hlam, hlamLam, hell⟩ :=
    exists_kHessianSubCone_uniformElliptic (n := n) hk1 hkN hc₀ hR₀
  refine contDiffOn_four_of_nonlinear_elliptic hα hα1 isOpen_ball
    (isOpen_kHessianSubCone k c₀ R₀)
    (((contDiffOn_kHessianRoot hk1).of_le (by norm_num)).mono fun B hB => hB.1)
    hlam hlamLam hell hg hv_c2
    (fun x hx => by rw [hD2v_eq x hx]; exact hf₀_sub ⟨x, ball_subset_closedBall hx⟩)
    (fun x₀ hx₀ => ?_)
    (fun x hx => by
      rw [hD2v_eq x hx, hf₀_eq ⟨x, ball_subset_closedBall hx⟩]
      exact hpde ⟨x, ball_subset_closedBall hx⟩)
  -- Local `C^{2,α}` Hölder bound for `iteratedFDeriv ℝ 2 v` on `closedBall x₀ r ⊆ ball 0 1`
  have hx0_lt : ‖x₀‖ < 1 := mem_ball_zero_iff.1 hx₀
  set r : ℝ := (1 - ‖x₀‖) / 2
  have hr : 0 < r := by positivity
  have hr_sub : closedBall x₀ r ⊆ ball (0 : E) 1 := fun y hy => by
    rw [mem_closedBall, dist_eq_norm] at hy
    rw [mem_ball_zero_iff]
    calc ‖y‖ = ‖(y - x₀) + x₀‖ := by abel_nf
      _ ≤ ‖y - x₀‖ + ‖x₀‖ := norm_add_le _ _
      _ ≤ r + ‖x₀‖ := by linarith
      _ < 1 := by simp only [r]; linarith
  refine ⟨r, hr, hr_sub, ‖f₀‖₊, (holderOnWith_fderiv_fderiv_iff_iteratedFDeriv_two v).1 ?_⟩
  refine holderOnWith_of_norm_bound fun x hx y hy => ?_
  rw [hD2v_eq x (hr_sub hx), hD2v_eq y (hr_sub hy)]
  simpa [dist_eq_norm, Subtype.dist_eq] using
    f₀.holderWith_nnnorm.dist_le ⟨x, ball_subset_closedBall (hr_sub hx)⟩
      ⟨y, ball_subset_closedBall (hr_sub hy)⟩

private theorem ballC2ZeroHolder_norm_le_of_bounds {α : ℝ≥0} (hα1 : α < 1)
    {M₀ M₁ M₂ Mφ₀ Mφ₁ Mφ₂ Mφ₃ K_ev : ℝ}
    (hM0 : 0 ≤ M₀) (hM1 : 0 ≤ M₁) (hM2 : 0 ≤ M₂)
    (hMφ0 : 0 ≤ Mφ₀) (hMφ1 : 0 ≤ Mφ₁) (hMφ2 : 0 ≤ Mφ₂) (hMφ3 : 0 ≤ Mφ₃) (hK_ev : 0 ≤ K_ev)
    {φ : E → ℝ} (hφ : ContDiff ℝ 4 φ)
    (hφ_bd : ∀ x ∈ closedBall (0 : E) 1, |φ x| ≤ Mφ₀)
    (hDφ_bd : ∀ x ∈ closedBall (0 : E) 1, ‖_root_.fderiv ℝ φ x‖ ≤ Mφ₁)
    (hD2φ_bd : ∀ x ∈ closedBall (0 : E) 1, ‖_root_.fderiv ℝ (_root_.fderiv ℝ φ) x‖ ≤ Mφ₂)
    (hD3φ_bd : ∀ x ∈ closedBall (0 : E) 1,
      ‖_root_.fderiv ℝ (_root_.fderiv ℝ (_root_.fderiv ℝ φ)) x‖ ≤ Mφ₃)
    {w : BallC2ZeroHolderSpace α n}
    (hv_c0 : ∀ x ∈ closedBall (0 : E) 1, |φ x + w.toBallC2.extend x| ≤ M₀)
    (hv_c1 : ∀ x ∈ closedBall (0 : E) 1,
      ‖_root_.fderiv ℝ φ x + w.toBallC2.extendFDeriv x‖ ≤ M₁)
    (hv_c2 : ∀ x ∈ closedBall (0 : E) 1,
      ‖_root_.fderiv ℝ (_root_.fderiv ℝ φ) x + w.toBallC2.extendSecondFDeriv x‖ ≤ M₂)
    (hD2v_hol : ∀ x ∈ closedBall (0 : E) 1, ∀ y ∈ closedBall (0 : E) 1,
      ‖(_root_.fderiv ℝ (_root_.fderiv ℝ φ) x + w.toBallC2.extendSecondFDeriv x) -
        (_root_.fderiv ℝ (_root_.fderiv ℝ φ) y + w.toBallC2.extendSecondFDeriv y)‖ ≤
          K_ev * ‖x - y‖ ^ (α : ℝ)) :
    ‖w‖ ≤ max (M₀ + Mφ₀) (max (M₁ + Mφ₁) ((M₂ + Mφ₂) + (K_ev + 2 * Mφ₃))) := by
  have hK_nn : 0 ≤ K_ev + 2 * Mφ₃ := by linarith
  rw [← BallC2ZeroHolderSpace.norm_toBallC2, BallC2HolderSpace.norm_eq_max]
  refine max_le_max ?_ (max_le_max ?_ ?_)
  · rw [BoundedContinuousFunction.norm_le (add_nonneg hM0 hMφ0)]
    intro x
    have hvx : w.toBallC2.toBCF x = (φ x + w.toBallC2.extend x) - φ x := by
      rw [w.toBallC2.extend_of_mem x.2]; ring
    rw [hvx, Real.norm_eq_abs]
    exact (abs_sub _ _).trans (add_le_add (hv_c0 x x.2) (hφ_bd x x.2))
  · rw [BoundedContinuousFunction.norm_le (add_nonneg hM1 hMφ1)]
    intro x
    have hDx : w.toBallC2.fderivBCF x =
        (_root_.fderiv ℝ φ x + w.toBallC2.extendFDeriv x) - _root_.fderiv ℝ φ x := by
      rw [w.toBallC2.extendFDeriv_of_mem x.2, add_sub_cancel_left]
    rw [hDx]
    exact (norm_sub_le _ _).trans (add_le_add (hv_c1 x x.2) (hDφ_bd x x.2))
  · refine (HolderSpace.norm_le_of_norm_le_of_holderWith (M := M₂ + Mφ₂)
      (K := (K_ev + 2 * Mφ₃).toNNReal) (add_nonneg hM2 hMφ2) (fun x => ?_) ?_).trans ?_
    · have hD2x : w.toBallC2.secondFDeriv x =
          (_root_.fderiv ℝ (_root_.fderiv ℝ φ) x + w.toBallC2.extendSecondFDeriv x) -
            _root_.fderiv ℝ (_root_.fderiv ℝ φ) x := by
        rw [w.toBallC2.extendSecondFDeriv_of_mem x.2, add_sub_cancel_left]
      rw [hD2x]
      exact (norm_sub_le _ _).trans (add_le_add (hv_c2 x x.2) (hD2φ_bd x x.2))
    · refine holderWith_of_dist_le fun x y => ?_
      rw [dist_eq_norm, Subtype.dist_eq, dist_eq_norm, Real.coe_toNNReal _ hK_nn]
      have hD2x : w.toBallC2.secondFDeriv x =
          (_root_.fderiv ℝ (_root_.fderiv ℝ φ) x + w.toBallC2.extendSecondFDeriv x) -
            _root_.fderiv ℝ (_root_.fderiv ℝ φ) x := by
        rw [w.toBallC2.extendSecondFDeriv_of_mem x.2, add_sub_cancel_left]
      have hD2y : w.toBallC2.secondFDeriv y =
          (_root_.fderiv ℝ (_root_.fderiv ℝ φ) y + w.toBallC2.extendSecondFDeriv y) -
            _root_.fderiv ℝ (_root_.fderiv ℝ φ) y := by
        rw [w.toBallC2.extendSecondFDeriv_of_mem y.2, add_sub_cancel_left]
      rw [hD2x, hD2y]
      set a₁ : Bilin := _root_.fderiv ℝ (_root_.fderiv ℝ φ) x + w.toBallC2.extendSecondFDeriv x
      set a₂ : Bilin := _root_.fderiv ℝ (_root_.fderiv ℝ φ) y + w.toBallC2.extendSecondFDeriv y
      set b₁ : Bilin := _root_.fderiv ℝ (_root_.fderiv ℝ φ) x
      set b₂ : Bilin := _root_.fderiv ℝ (_root_.fderiv ℝ φ) y
      have hsplit : (a₁ - b₁) - (a₂ - b₂) = (a₁ - a₂) - (b₁ - b₂) := by abel
      rw [hsplit]
      have hD2φ_diff : ‖b₁ - b₂‖ ≤ Mφ₃ * ‖(x : E) - (y : E)‖ := by
        have hd : Differentiable ℝ (_root_.fderiv ℝ (_root_.fderiv ℝ φ)) :=
          ((hφ.fderiv_right (m := 3) (by norm_num)).fderiv_right (m := 2)
            (by norm_num)).differentiable (by norm_num)
        simpa [dist_eq_norm, b₁, b₂] using
          (convex_closedBall (0 : E) 1).norm_image_sub_le_of_norm_fderiv_le
            (fun z _ => hd z) (fun z hz => hD3φ_bd z hz) y.2 x.2
      have hxy_le2 : ‖(x : E) - (y : E)‖ ≤ 2 := by
        calc ‖(x : E) - (y : E)‖ ≤ ‖(x : E)‖ + ‖(y : E)‖ := norm_sub_le _ _
          _ ≤ 1 + 1 := add_le_add (mem_closedBall_zero_iff.1 x.2) (mem_closedBall_zero_iff.1 y.2)
          _ = 2 := by norm_num
      have hD2φ_hol : ‖b₁ - b₂‖ ≤ 2 * Mφ₃ * ‖(x : E) - (y : E)‖ ^ (α : ℝ) := by
        calc ‖b₁ - b₂‖ ≤ Mφ₃ * ‖(x : E) - (y : E)‖ := hD2φ_diff
          _ ≤ Mφ₃ * (2 * ‖(x : E) - (y : E)‖ ^ (α : ℝ)) :=
              mul_le_mul_of_nonneg_left
                (le_two_mul_rpow_of_le_two hα1.le (norm_nonneg _) hxy_le2) hMφ3
          _ = 2 * Mφ₃ * ‖(x : E) - (y : E)‖ ^ (α : ℝ) := by ring
      have hv_hol : ‖a₁ - a₂‖ ≤ K_ev * ‖(x : E) - (y : E)‖ ^ (α : ℝ) := hD2v_hol x x.2 y y.2
      exact (norm_sub_le _ _).trans (by nlinarith)
    · rw [Real.coe_toNNReal _ hK_nn]

/-- **Uniform `BallC2ZeroHolderSpace α n` a priori bound** for smooth $k$-Hessian Dirichlet
solutions on the unit ball, with Hölder exponent `α ∈ (0, 1)` and norm bound `M_tot ≥ 0`
depending only on `n, k` and the uniform data bounds `c_g, M_g₀..M_g₂, Mφ₀..Mφ₄`. -/
theorem exists_ball_kHessian_holder_apriori {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ n + 1)
    {c_g M_g₀ M_g₁ M_g₂ Mφ₀ Mφ₁ Mφ₂ Mφ₃ Mφ₄ : ℝ}
    (hcg : 0 < c_g) (hMg0 : 0 ≤ M_g₀) (hMg1 : 0 ≤ M_g₁) (hMg2 : 0 ≤ M_g₂)
    (hMφ0 : 0 ≤ Mφ₀) (hMφ1 : 0 ≤ Mφ₁) (hMφ2 : 0 ≤ Mφ₂) (hMφ3 : 0 ≤ Mφ₃) (hMφ4 : 0 ≤ Mφ₄) :
    ∃ (α : ℝ≥0) (M_tot : ℝ), 0 < α ∧ α < 1 ∧ 0 ≤ M_tot ∧
      ∀ ⦃φ g : E → ℝ⦄ ⦃w : BallC2ZeroHolderSpace α n⦄,
        ContDiff ℝ 4 φ →
        (∀ x ∈ closedBall (0 : E) 1, |φ x| ≤ Mφ₀) →
        (∀ x ∈ closedBall (0 : E) 1, ‖_root_.fderiv ℝ φ x‖ ≤ Mφ₁) →
        (∀ x ∈ closedBall (0 : E) 1, ‖_root_.fderiv ℝ (_root_.fderiv ℝ φ) x‖ ≤ Mφ₂) →
        (∀ x ∈ closedBall (0 : E) 1,
          ‖_root_.fderiv ℝ (_root_.fderiv ℝ (_root_.fderiv ℝ φ)) x‖ ≤ Mφ₃) →
        (∀ x ∈ closedBall (0 : E) 1,
          ‖_root_.fderiv ℝ (_root_.fderiv ℝ (_root_.fderiv ℝ (_root_.fderiv ℝ φ))) x‖ ≤ Mφ₄) →
        ContDiffOn ℝ 3 g (ball (0 : E) 1) →
        ContinuousOn g (closedBall (0 : E) 1) →
        (∀ x ∈ ball (0 : E) 1, c_g ≤ g x) →
        (∀ x ∈ ball (0 : E) 1, |g x| ≤ M_g₀) →
        (∀ x ∈ ball (0 : E) 1, ‖_root_.fderiv ℝ g x‖ ≤ M_g₁) →
        (∀ x ∈ ball (0 : E) 1, ‖_root_.fderiv ℝ (_root_.fderiv ℝ g) x‖ ≤ M_g₂) →
        (∀ x : closedBall (0 : E) 1,
          _root_.fderiv ℝ (_root_.fderiv ℝ φ) x + w.toBallC2.secondFDeriv x ∈
            kHessianCone (n := n) k) →
        (∀ x : closedBall (0 : E) 1,
          kHessianRoot k (_root_.fderiv ℝ (_root_.fderiv ℝ φ) x + w.toBallC2.secondFDeriv x) =
            g x) →
        ‖w‖ ≤ M_tot := by
  obtain ⟨M₀, M₁, M₂, hM0, hM1, hM2, hc2_apriori⟩ := exists_ball_kHessian_apriori_c2 (n := n)
    hk1 hkN hcg hMg0 hMg1 hMg2 hMφ0 hMφ1 hMφ2 hMφ3 hMφ4
  set c₀ : ℝ := c_g / 2
  have hc₀ : 0 < c₀ := half_pos hcg
  set R₀ : ℝ := M₂ + 1
  have hR₀ : 0 < R₀ := by positivity
  obtain ⟨lam, Lam, hlam, hlamLam, hell⟩ :=
    exists_kHessianSubCone_uniformElliptic (n := n) hk1 hkN hc₀ hR₀
  obtain ⟨γ, cBEK, hγ0, hγ1, hcBEK, hBEK⟩ :=
    exists_ball_evansKrylov_holder (n := n) hlam hlamLam
  let α : ℝ≥0 := ⟨γ, hγ0.le⟩
  have hα : 0 < α := by exact_mod_cast hγ0
  have hα1 : α < 1 := by exact_mod_cast hγ1
  set K_ev : ℝ := cBEK * (M₁ + M₂ + M_g₁ + M_g₂ + Mφ₁ + Mφ₂ + Mφ₃)
  have hK_ev_nn : 0 ≤ K_ev := by dsimp only [K_ev]; positivity
  set M_tot : ℝ := max (M₀ + Mφ₀) (max (M₁ + Mφ₁) ((M₂ + Mφ₂) + (K_ev + 2 * Mφ₃)))
  have hM_tot_nn : 0 ≤ M_tot := le_trans (add_nonneg hM0 hMφ0) (le_max_left _ _)
  refine ⟨α, M_tot, hα, hα1, hM_tot_nn, ?_⟩
  intro φ g w hφ hφ_bd hDφ_bd hD2φ_bd hD3φ_bd hD4φ_bd hg_c3 hg_cont hg_low hg_bd hDg_bd hD2g_bd
    hcone hpde
  let v : E → ℝ := fun x => φ x + w.toBallC2.extend x
  let Dv : E → E →L[ℝ] ℝ := fun x => _root_.fderiv ℝ φ x + w.toBallC2.extendFDeriv x
  let D2v : E → Bilin := fun x => _root_.fderiv ℝ (_root_.fderiv ℝ φ) x +
    w.toBallC2.extendSecondFDeriv x
  have hv_c4 : ContDiffOn ℝ 4 v (ball (0 : E) 1) :=
    ball_kHessian_contDiffOn_four_of_holder hk1 hkN hα hα1 hφ hg_c3 hcone hpde
  have hv_cont : ContinuousOn v (closedBall (0 : E) 1) :=
    (hφ.continuous.add w.toBallC2.continuous_extend).continuousOn
  have hDv_cont : ContinuousOn Dv (closedBall (0 : E) 1) :=
    ((hφ.continuous_fderiv (by norm_num)).add w.toBallC2.continuous_extendFDeriv).continuousOn
  have hD2v_cont : ContinuousOn D2v (closedBall (0 : E) 1) :=
    ((((hφ.fderiv_right (m := 3) (by norm_num)).fderiv_right (m := 2) (by norm_num)).continuous).add
      w.toBallC2.continuous_extendSecondFDeriv).continuousOn
  have hDv_eq : ∀ x ∈ ball (0 : E) 1, HasFDerivAt v (Dv x) x := fun x hx => by
    simp only [Dv, w.toBallC2.extendFDeriv_of_mem (ball_subset_closedBall hx)]
    exact ((hφ.differentiable (by norm_num) x).hasFDerivAt).add (w.toBallC2.hasFDerivAt_extend hx)
  have hD2v_eq : ∀ x ∈ ball (0 : E) 1, HasFDerivAt Dv (D2v x) x := fun x hx => by
    simp only [D2v, w.toBallC2.extendSecondFDeriv_of_mem (ball_subset_closedBall hx)]
    exact ((hφ.fderiv_right (m := 3) (by norm_num)).differentiable (by norm_num) x).hasFDerivAt.add
      (w.toBallC2.hasFDerivAt_extendFDeriv hx)
  have hD2v_mem : ∀ (x : E) (hx : x ∈ closedBall (0 : E) 1),
      D2v x = _root_.fderiv ℝ (_root_.fderiv ℝ φ) x + w.toBallC2.secondFDeriv ⟨x, hx⟩ :=
    fun x hx => by simp only [D2v, w.toBallC2.extendSecondFDeriv_of_mem hx]
  have hbdry : ∀ q ∈ sphere (0 : E) 1, v q = φ q := fun q hq => by
    have hq_cl : q ∈ closedBall (0 : E) 1 := sphere_subset_closedBall hq
    have hq_n : ‖q‖ = 1 := mem_sphere_zero_iff_norm.1 hq
    have hw0 : w.toBallC2.extend q = 0 := by
      rw [w.toBallC2.extend_of_mem hq_cl]
      exact w.eq_zero_of_norm_eq_one ⟨q, hq_cl⟩ hq_n
    simp [v, hw0]
  obtain ⟨hv_c0, hv_c1, hv_c2, hv_cone_cl, hv_low_cl⟩ :=
    hc2_apriori hv_cont hDv_cont hD2v_cont hv_c4 hDv_eq hD2v_eq hφ hφ_bd hDφ_bd hD2φ_bd hD3φ_bd
      hD4φ_bd
    (fun x hx => by
      rw [hD2v_mem x (ball_subset_closedBall hx)]; exact hcone ⟨x, ball_subset_closedBall hx⟩)
    (hg_c3.of_le (by norm_num))
    (fun x hx => by
      rw [hD2v_mem x (ball_subset_closedBall hx)]; exact hpde ⟨x, ball_subset_closedBall hx⟩)
    hg_low hg_bd hDg_bd hD2g_bd hbdry
  have hD2v_sub : ∀ x ∈ closedBall (0 : E) 1, D2v x ∈ kHessianSubCone (n := n) k c₀ R₀ :=
    fun x hx => ⟨hv_cone_cl x hx, lt_of_lt_of_le (half_lt_self hcg) (hv_low_cl x hx),
      (hv_c2 x hx).trans_lt (by linarith)⟩
  have hD2v_hol := hBEK (isOpen_kHessianSubCone k c₀ R₀)
    (convex_kHessianSubCone hk1 hkN c₀ R₀)
    (((contDiffOn_kHessianRoot hk1).differentiableOn (by norm_num)).mono fun B hB => hB.1)
    ((concaveOn_kHessianRoot hk1 hkN).subset (fun B hB => hB.1)
      (convex_kHessianSubCone hk1 hkN c₀ R₀))
    (fun Q B _ _ => kHessianRoot_conjBilin k Q B) hell
    hM1 hM2 hMg1 hMg2 hMφ1 hMφ2 hMφ3 hv_cont hDv_cont hD2v_cont hv_c4
    (fun x hx => ⟨hDv_eq x hx, hD2v_eq x hx⟩) hv_c1 hv_c2 hD2v_sub
    (hφ.of_le (by norm_num)) hDφ_bd hD2φ_bd hD3φ_bd hbdry
    (hg_c3.of_le (by norm_num)) hg_cont hDg_bd hD2g_bd
    (fun x hx => by
      rw [hD2v_mem x (ball_subset_closedBall hx)]; exact hpde ⟨x, ball_subset_closedBall hx⟩)
  exact ballC2ZeroHolder_norm_le_of_bounds hα1 hM0 hM1 hM2 hMφ0 hMφ1 hMφ2 hMφ3 hK_ev_nn hφ
    hφ_bd hDφ_bd hD2φ_bd hD3φ_bd hv_c0 hv_c1 hv_c2 hD2v_hol

end BallKHessianBootstrap

/-! ### Section 4: Continuity Method and Classical Unit-Ball Solver -/

section BallKHessianClassicalSolver

variable {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin (n + 1))
local notation "Bilin" => (EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ]
  EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ)

/-- The standard inner-product bilinear form typed as `Bilin = E →L[ℝ] E →L[ℝ] ℝ`. -/
private noncomputable def idBilin (n : ℕ) :
    EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ :=
  innerSL ℝ

/-- The symmetrized coordinate matrix of `idBilin n` is the identity matrix. -/
private lemma symMat_idBilin :
    symMat (n := n) (idBilin n) = (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) := by
  ext i j
  have h1 : idBilin n (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) =
      if i = j then (1 : ℝ) else 0 := by
    change ⟪EuclideanSpace.single i (1 : ℝ), EuclideanSpace.single j (1 : ℝ)⟫_ℝ = _
    rw [EuclideanSpace.inner_single_left]
    by_cases hij : i = j <;> simp [hij, EuclideanSpace.single]
  have h2 : idBilin n (EuclideanSpace.single j 1) (EuclideanSpace.single i 1) =
      if i = j then (1 : ℝ) else 0 := by
    change ⟪EuclideanSpace.single j (1 : ℝ), EuclideanSpace.single i (1 : ℝ)⟫_ℝ = _
    rw [EuclideanSpace.inner_single_left]
    by_cases hij : i = j
    · subst hij; simp [EuclideanSpace.single]
    · simp [hij, Ne.symm hij, EuclideanSpace.single]
  simp only [symMat_apply, h1, h2, Matrix.one_apply]
  split_ifs <;> ring

/-- The inner-product bilinear form lies in the strict $k$-Hessian cone for `k ≤ n + 1`. -/
private lemma idBilin_mem_kHessianCone {k : ℕ} (hkN : k ≤ n + 1) :
    idBilin n ∈ kHessianCone (n := n) k := by
  change IsStrictKAdmPV k (symMat (idBilin n))
  rw [symMat_idBilin]
  exact pv_isStrictKAdm_one hkN

/-- Second Fréchet derivative of the quadratic barrier `y ↦ (A₀ / 2) * (‖y‖² - 1)`. -/
private lemma fderiv_fderiv_quad_ball (A₀ : ℝ) (x : E) :
    _root_.fderiv ℝ (_root_.fderiv ℝ (fun y : E => (A₀ / 2) * (‖y‖ ^ 2 - 1))) x =
      A₀ • idBilin n := by
  have h1 : ∀ y : E,
      HasFDerivAt (fun z : E => (A₀ / 2) * (‖z‖ ^ 2 - 1)) (A₀ • idBilin n y) y := by
    intro y
    have hnsq : HasFDerivAt (fun z : E => ‖z‖ ^ 2) ((2 : ℝ) • innerSL ℝ y) y := by
      have h := (hasFDerivAt_id (𝕜 := ℝ) y).inner ℝ (hasFDerivAt_id (𝕜 := ℝ) y)
      have hEq : (fun z : E => ‖z‖ ^ 2) = fun z : E => ⟪z, z⟫_ℝ :=
        funext fun z => (real_inner_self_eq_norm_sq z).symm
      rw [hEq]
      refine h.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
      simp only [FunLike.coe_smul, Pi.smul_apply, innerSL_apply_apply, smul_eq_mul,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, fderivInnerCLM_apply,
        ContinuousLinearMap.id_apply, id_eq]
      rw [real_inner_comm y v]; ring
    refine ((hnsq.sub_const (1 : ℝ)).const_mul (A₀ / 2)).congr_fderiv
      (ContinuousLinearMap.ext fun v => ?_)
    change (A₀ / 2) * ((2 : ℝ) * ⟪y, v⟫_ℝ) = A₀ * ⟪y, v⟫_ℝ; ring
  have hfd : _root_.fderiv ℝ (fun z : E => (A₀ / 2) * (‖z‖ ^ 2 - 1)) =
      fun y => (A₀ • idBilin n) y := funext fun y => (h1 y).fderiv
  rw [hfd]
  exact (A₀ • idBilin n).hasFDerivAt.fderiv

/-- Restrict a `C¹` function on `ball 0 2` to `HolderSpace α (closedBall 0 1) ℝ`. -/
private noncomputable def holderSpaceOfContDiffOnBallTwo {α : ℝ≥0} (hα1 : α ≤ 1)
    {f : E → ℝ} (hf : ContDiffOn ℝ 1 f (ball (0 : E) 2)) :
    HolderSpace α (closedBall (0 : E) 1) ℝ :=
  HolderSpace.ofBoundedContinuousFunction
    (BoundedContinuousFunction.mkOfCompact
      ⟨fun x => f x, hf.continuousOn.comp_continuous continuous_subtype_val fun x =>
        closedBall_subset_ball (by norm_num) x.2⟩)
    (by
      have hsub : closedBall (0 : E) 1 ⊆ ball (0 : E) 2 := closedBall_subset_ball (by norm_num)
      have hcont_fd : ContinuousOn (_root_.fderiv ℝ f) (closedBall (0 : E) 1) :=
        (hf.continuousOn_fderiv_of_isOpen isOpen_ball le_rfl).mono hsub
      obtain ⟨M₀, hM₀⟩ := (isCompact_closedBall (0 : E) 1).exists_bound_of_continuousOn hcont_fd
      set M : ℝ := max M₀ 0
      have hM_nn : 0 ≤ M := le_max_right M₀ 0
      refine ⟨(2 * M).toNNReal, holderWith_of_dist_le fun x y => ?_⟩
      rw [dist_eq_norm, Subtype.dist_eq, dist_eq_norm, Real.coe_toNNReal _ (by positivity)]
      have hdiff : ∀ z ∈ closedBall (0 : E) 1, DifferentiableAt ℝ f z := fun z hz =>
        (hf.contDiffAt (isOpen_ball.mem_nhds (hsub hz))).differentiableAt one_ne_zero
      have hlip : ‖f x - f y‖ ≤ M * ‖(x : E) - (y : E)‖ := by
        simpa [dist_eq_norm] using (convex_closedBall (0 : E) 1).norm_image_sub_le_of_norm_fderiv_le
          hdiff (fun z hz => (hM₀ z hz).trans (le_max_left M₀ 0)) y.2 x.2
      have hxy2 : ‖(x : E) - (y : E)‖ ≤ 2 := by
        calc ‖(x : E) - (y : E)‖ ≤ ‖(x : E)‖ + ‖(y : E)‖ := norm_sub_le _ _
          _ ≤ 1 + 1 := add_le_add (mem_closedBall_zero_iff.1 x.2) (mem_closedBall_zero_iff.1 y.2)
          _ = 2 := by norm_num
      calc ‖f x - f y‖ ≤ M * ‖(x : E) - (y : E)‖ := hlip
        _ ≤ M * (2 * ‖(x : E) - (y : E)‖ ^ (α : ℝ)) :=
            mul_le_mul_of_nonneg_left (le_two_mul_rpow_of_le_two hα1 (norm_nonneg _) hxy2) hM_nn
        _ = 2 * M * ‖(x : E) - (y : E)‖ ^ (α : ℝ) := by ring)

private lemma holderSpaceOfContDiffOnBallTwo_apply {α : ℝ≥0} (hα1 : α ≤ 1)
    {f : E → ℝ} (hf : ContDiffOn ℝ 1 f (ball (0 : E) 2)) (x : closedBall (0 : E) 1) :
    holderSpaceOfContDiffOnBallTwo hα1 hf x = f x :=
  HolderSpace.ofBoundedContinuousFunction_apply _ _ x

/-- Limit of a sequence in `kHessianCone k` with positive `kHessianRoot` remains in
`kHessianCone k`. -/
private lemma mem_kHessianCone_of_seq_tendsto {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ n + 1)
    {Bseq : ℕ → Bilin} {B : Bilin} (hcone : ∀ m, Bseq m ∈ kHessianCone (n := n) k)
    (hlim : Tendsto Bseq atTop (𝓝 B)) (hpos : 0 < kHessianRoot k B) :
    B ∈ kHessianCone (n := n) k := by
  have hsym_cont : Continuous (symMat (n := n)) :=
    continuous_matrix fun i j => by
      have hev : ∀ a b : E, Continuous (fun M : Bilin => M a b) := fun a b =>
        (ContinuousLinearMap.apply ℝ ℝ b).continuous.comp
          (ContinuousLinearMap.apply ℝ (E →L[ℝ] ℝ) a).continuous
      have heq : (fun M : Bilin => symMat M i j) =
          (fun _ : Bilin => (2 : ℝ)⁻¹) *
            ((fun M : Bilin => M (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) +
              (fun M : Bilin => M (EuclideanSpace.single j 1) (EuclideanSpace.single i 1))) := by
        ext M; simp [symMat_apply]
      rw [heq]
      exact continuous_const.mul ((hev _ _).add (hev _ _))
  have hadm : IsKAdmissibleMatrix k (symMat B) :=
    (isClosed_isKAdmissibleMatrix k).mem_of_tendsto ((hsym_cont.tendsto B).comp hlim)
      (Eventually.of_forall fun m => (hcone m).isKAdmissible)
  have hSk_pos : 0 < elemSymmMatrix k (symMat B) := by
    have hnn : 0 ≤ elemSymmMatrix k (symMat B) :=
      ((isKAdmissibleMatrix_iff k (symMat B)).1 hadm).2 k hk1 le_rfl
    by_contra hle
    have h0 : elemSymmMatrix k (symMat B) = 0 := le_antisymm (not_lt.1 hle) hnn
    have hk_ne : ((1 : ℝ) / k) ≠ 0 := by positivity
    rw [kHessianRoot_apply, h0, Real.zero_rpow hk_ne] at hpos
    exact lt_irrefl 0 hpos
  exact isStrictKAdmissibleMatrix_of_pos hkN hadm hSk_pos

private theorem homotopy_rhs_bounds {g₀ g : E → ℝ} {c_g M_g₀ M_g₁ M_g₂ s : ℝ}
    (hg₀_c3 : ContDiffOn ℝ 3 g₀ (ball (0 : E) 2)) (hg : ContDiff ℝ 3 g)
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (hg₀_low : ∀ x ∈ closedBall (0 : E) 1, c_g ≤ g₀ x)
    (hg_low : ∀ x ∈ closedBall (0 : E) 1, c_g ≤ g x)
    (hg₀_bd : ∀ x ∈ closedBall (0 : E) 1, |g₀ x| ≤ M_g₀)
    (hg_bd : ∀ x ∈ closedBall (0 : E) 1, |g x| ≤ M_g₀)
    (hDg₀_bd : ∀ x ∈ closedBall (0 : E) 1, ‖_root_.fderiv ℝ g₀ x‖ ≤ M_g₁)
    (hDg_bd : ∀ x ∈ closedBall (0 : E) 1, ‖_root_.fderiv ℝ g x‖ ≤ M_g₁)
    (hD2g₀_bd : ∀ x ∈ closedBall (0 : E) 1, ‖_root_.fderiv ℝ (_root_.fderiv ℝ g₀) x‖ ≤ M_g₂)
    (hD2g_bd : ∀ x ∈ closedBall (0 : E) 1, ‖_root_.fderiv ℝ (_root_.fderiv ℝ g) x‖ ≤ M_g₂) :
    let gs : E → ℝ := fun x => (1 - s) * g₀ x + s * g x
    ContDiffOn ℝ 3 gs (ball (0 : E) 1) ∧
    ContinuousOn gs (closedBall (0 : E) 1) ∧
    (∀ x ∈ ball (0 : E) 1, c_g ≤ gs x) ∧
    (∀ x ∈ ball (0 : E) 1, |gs x| ≤ M_g₀) ∧
    (∀ x ∈ ball (0 : E) 1, ‖_root_.fderiv ℝ gs x‖ ≤ M_g₁) ∧
    (∀ x ∈ ball (0 : E) 1, ‖_root_.fderiv ℝ (_root_.fderiv ℝ gs) x‖ ≤ M_g₂) := by
  intro gs
  have h1s : 0 ≤ 1 - s := sub_nonneg.2 hs1
  have hsub2 : closedBall (0 : E) 1 ⊆ ball (0 : E) 2 := closedBall_subset_ball (by norm_num)
  have hDg₀_c2 : ContDiffOn ℝ 2 (_root_.fderiv ℝ g₀) (ball (0 : E) 2) :=
    hg₀_c3.fderiv_of_isOpen isOpen_ball (m := 2) (by norm_num)
  have hDg_c2 : ContDiff ℝ 2 (_root_.fderiv ℝ g) := hg.fderiv_right (m := 2) (by norm_num)
  have hDgs : ∀ x ∈ ball (0 : E) 1,
      _root_.fderiv ℝ gs x = (1 - s) • _root_.fderiv ℝ g₀ x + s • _root_.fderiv ℝ g x :=
    fun x hx => by
      have hd0 := ((hg₀_c3.contDiffAt (isOpen_ball.mem_nhds
        (ball_subset_ball (by norm_num) hx))).differentiableAt (by norm_num)).hasFDerivAt
      have hd1 := (hg.differentiable (by norm_num) x).hasFDerivAt
      exact ((hd0.const_mul (1 - s)).add (hd1.const_mul s)).fderiv
  have hD2gs : ∀ x ∈ ball (0 : E) 1,
      _root_.fderiv ℝ (_root_.fderiv ℝ gs) x =
        (1 - s) • _root_.fderiv ℝ (_root_.fderiv ℝ g₀) x +
          s • _root_.fderiv ℝ (_root_.fderiv ℝ g) x := fun x hx => by
    have hev : _root_.fderiv ℝ gs =ᶠ[𝓝 x]
        fun y => (1 - s) • _root_.fderiv ℝ g₀ y + s • _root_.fderiv ℝ g y := by
      filter_upwards [isOpen_ball.mem_nhds hx] with y hy using hDgs y hy
    have hd0 := ((hDg₀_c2.contDiffAt (isOpen_ball.mem_nhds
      (ball_subset_ball (by norm_num) hx))).differentiableAt (by norm_num)).hasFDerivAt
    have hd1 := (hDg_c2.differentiable (by norm_num) x).hasFDerivAt
    rw [hev.fderiv_eq]
    exact ((hd0.const_smul (1 - s)).add (hd1.const_smul s)).fderiv
  refine ⟨(contDiffOn_const.mul (hg₀_c3.mono (ball_subset_ball (by norm_num)))).add
      (contDiffOn_const.mul hg.contDiffOn),
    (continuousOn_const.mul (hg₀_c3.continuousOn.mono hsub2)).add
      (continuousOn_const.mul hg.continuous.continuousOn),
    fun x hx => ?_, fun x hx => ?_, fun x hx => ?_, fun x hx => ?_⟩
  · have hx1 := ball_subset_closedBall hx
    have h0 := hg₀_low x hx1
    have h1 := hg_low x hx1
    simp only [gs]; nlinarith
  · have hx1 := ball_subset_closedBall hx
    calc |gs x| ≤ |(1 - s) * g₀ x| + |s * g x| := abs_add_le _ _
      _ = (1 - s) * |g₀ x| + s * |g x| := by
          rw [abs_mul, abs_mul, abs_of_nonneg h1s, abs_of_nonneg hs0]
      _ ≤ (1 - s) * M_g₀ + s * M_g₀ :=
          add_le_add (mul_le_mul_of_nonneg_left (hg₀_bd x hx1) h1s)
            (mul_le_mul_of_nonneg_left (hg_bd x hx1) hs0)
      _ = M_g₀ := by ring
  · have hx1 := ball_subset_closedBall hx
    rw [hDgs x hx]
    calc ‖(1 - s) • _root_.fderiv ℝ g₀ x + s • _root_.fderiv ℝ g x‖
        ≤ (1 - s) * ‖_root_.fderiv ℝ g₀ x‖ + s * ‖_root_.fderiv ℝ g x‖ := by
          refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
          · rw [norm_smul, Real.norm_of_nonneg h1s]
          · rw [norm_smul, Real.norm_of_nonneg hs0]
      _ ≤ (1 - s) * M_g₁ + s * M_g₁ :=
          add_le_add (mul_le_mul_of_nonneg_left (hDg₀_bd x hx1) h1s)
            (mul_le_mul_of_nonneg_left (hDg_bd x hx1) hs0)
      _ = M_g₁ := by ring
  · have hx1 := ball_subset_closedBall hx
    rw [hD2gs x hx]
    calc ‖(1 - s) • _root_.fderiv ℝ (_root_.fderiv ℝ g₀) x +
            s • _root_.fderiv ℝ (_root_.fderiv ℝ g) x‖
        ≤ (1 - s) * ‖_root_.fderiv ℝ (_root_.fderiv ℝ g₀) x‖ +
            s * ‖_root_.fderiv ℝ (_root_.fderiv ℝ g) x‖ := by
          refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
          · rw [norm_smul, Real.norm_of_nonneg h1s]
          · rw [norm_smul, Real.norm_of_nonneg hs0]
      _ ≤ (1 - s) * M_g₂ + s * M_g₂ :=
          add_le_add (mul_le_mul_of_nonneg_left (hD2g₀_bd x hx1) h1s)
            (mul_le_mul_of_nonneg_left (hD2g_bd x hx1) hs0)
      _ = M_g₂ := by ring

private theorem isClosed_kHessian_continuity_set {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ n + 1)
    {α : ℝ≥0} (hα : 0 < α) {c_g M_tot : ℝ} (hcg : 0 < c_g)
    (B₀ : HolderSpace α (closedBall (0 : E) 1) Bilin)
    (G_path : ℝ → HolderSpace α (closedBall (0 : E) 1) ℝ)
    (hG_path_cont : Continuous G_path)
    (hG_path_low : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x : closedBall (0 : E) 1, c_g ≤ G_path t x)
    (hw_apriori : ∀ t ∈ Icc (0 : ℝ) 1, ∀ w : BallC2ZeroHolderSpace α n,
      (∀ x : closedBall (0 : E) 1, B₀ x + w.toBallC2.secondFDeriv x ∈ kHessianCone (n := n) k) →
      (∀ x : closedBall (0 : E) 1,
        kHessianRoot k (B₀ x + w.toBallC2.secondFDeriv x) = G_path t x) →
      ‖w‖ ≤ M_tot) :
    IsClosed ({t : ℝ | ∃ w : BallC2ZeroHolderSpace α n,
      (∀ x : closedBall (0 : E) 1, B₀ x + w.toBallC2.secondFDeriv x ∈ kHessianCone (n := n) k) ∧
      (∀ x : closedBall (0 : E) 1,
        kHessianRoot k (B₀ x + w.toBallC2.secondFDeriv x) = G_path t x)} ∩ Icc (0 : ℝ) 1) := by
  rw [← isSeqClosed_iff_isClosed]
  intro tSeq t htSeq ht_lim
  have ht_Icc : t ∈ Icc (0 : ℝ) 1 :=
    isClosed_Icc.mem_of_tendsto ht_lim (Eventually.of_forall fun m => (htSeq m).2)
  choose wSeq hw_cone hw_pde using fun m => (htSeq m).1
  have hw_bd : ∀ m : ℕ, ‖wSeq m‖ ≤ M_tot :=
    fun m => hw_apriori (tSeq m) (htSeq m).2 (wSeq m) (hw_cone m) (hw_pde m)
  obtain ⟨sub, w, hsub_mono, _, _, _, ht2⟩ :=
    BallC2ZeroHolderSpace.exists_subseq_tendsto_of_norm_le hα hw_bd
  have hpt_lim : ∀ x : closedBall (0 : E) 1,
      Tendsto (fun j => B₀ x + (wSeq (sub j)).toBallC2.secondFDeriv x) atTop
        (𝓝 (B₀ x + w.toBallC2.secondFDeriv x)) := fun x =>
    tendsto_const_nhds.add (by
      simpa only [HolderSpace.toBoundedContinuousFunction_apply] using
        (BoundedContinuousFunction.tendsto_iff_tendstoUniformly.1 ht2).tendsto_at x)
  have hgt_lim : ∀ x : closedBall (0 : E) 1,
      Tendsto (fun j => G_path (tSeq (sub j)) x) atTop (𝓝 (G_path t x)) := fun x => by
    have hGlim := (hG_path_cont.tendsto t).comp (ht_lim.comp hsub_mono.tendsto_atTop)
    rw [tendsto_iff_norm_sub_tendsto_zero] at hGlim ⊢
    refine squeeze_zero (fun _ => norm_nonneg _) (fun j => ?_) hGlim
    have hsub : G_path (tSeq (sub j)) x - G_path t x =
        (G_path (tSeq (sub j)) - G_path t) x := (HolderSpace.sub_apply _ _ x).symm
    rw [hsub]
    exact HolderSpace.norm_apply_le _ x
  have hw_pde_lim : ∀ x : closedBall (0 : E) 1,
      kHessianRoot k (B₀ x + w.toBallC2.secondFDeriv x) = G_path t x := fun x => by
    have hL : Tendsto (fun j => kHessianRoot k (B₀ x + (wSeq (sub j)).toBallC2.secondFDeriv x))
        atTop (𝓝 (kHessianRoot k (B₀ x + w.toBallC2.secondFDeriv x))) :=
      ((continuous_kHessianRoot k).tendsto _).comp (hpt_lim x)
    have hEq : (fun j => kHessianRoot k (B₀ x + (wSeq (sub j)).toBallC2.secondFDeriv x)) =
        fun j => G_path (tSeq (sub j)) x := funext fun j => hw_pde (sub j) x
    rw [hEq] at hL
    exact tendsto_nhds_unique hL (hgt_lim x)
  have hw_cone_lim : ∀ x : closedBall (0 : E) 1,
      B₀ x + w.toBallC2.secondFDeriv x ∈ kHessianCone (n := n) k := fun x => by
    have hpos : 0 < kHessianRoot k (B₀ x + w.toBallC2.secondFDeriv x) := by
      rw [hw_pde_lim x]
      exact lt_of_lt_of_le hcg (hG_path_low t ht_Icc x)
    exact mem_kHessianCone_of_seq_tendsto hk1 hkN (fun j => hw_cone (sub j) x) (hpt_lim x) hpos
  exact ⟨⟨w, hw_cone_lim, hw_pde_lim⟩, ht_Icc⟩

private theorem extract_ball_kHessian_classical_sol {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ n + 1)
    {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1) {φ g : E → ℝ}
    (hφ : ContDiff ℝ 5 φ) (hg : ContDiff ℝ 3 g)
    (w : BallC2ZeroHolderSpace α n)
    (hw_cone : ∀ x : closedBall (0 : E) 1,
      _root_.fderiv ℝ (_root_.fderiv ℝ φ) x + w.toBallC2.secondFDeriv x ∈
        kHessianCone (n := n) k)
    (hw_pde : ∀ x : closedBall (0 : E) 1,
      kHessianRoot k (_root_.fderiv ℝ (_root_.fderiv ℝ φ) x + w.toBallC2.secondFDeriv x) = g x) :
    ∃ v : E → ℝ,
      ContinuousOn v (closedBall (0 : E) 1) ∧
      ContDiffOn ℝ 4 v (ball (0 : E) 1) ∧
      (∀ x ∈ ball (0 : E) 1, _root_.fderiv ℝ (_root_.fderiv ℝ v) x ∈ kHessianCone (n := n) k) ∧
      (∀ x ∈ ball (0 : E) 1, kHessianRoot k (_root_.fderiv ℝ (_root_.fderiv ℝ v) x) = g x) ∧
      (∀ q ∈ sphere (0 : E) 1, v q = φ q) := by
  have hφ4 : ContDiff ℝ 4 φ := hφ.of_le (by norm_num)
  have hDφ_c4 : ContDiff ℝ 4 (_root_.fderiv ℝ φ) := hφ.fderiv_right (m := 4) (by norm_num)
  let v : E → ℝ := fun x => φ x + w.toBallC2.extend x
  have hv_c4 : ContDiffOn ℝ 4 v (ball (0 : E) 1) :=
    ball_kHessian_contDiffOn_four_of_holder hk1 hkN hα hα1 hφ4 hg.contDiffOn hw_cone hw_pde
  have hD2v_eq : ∀ (x : E) (hx : x ∈ ball (0 : E) 1),
      _root_.fderiv ℝ (_root_.fderiv ℝ v) x =
        _root_.fderiv ℝ (_root_.fderiv ℝ φ) x +
          w.toBallC2.secondFDeriv ⟨x, ball_subset_closedBall hx⟩ := fun x hx => by
    have h1 : ∀ y ∈ ball (0 : E) 1,
        HasFDerivAt v (_root_.fderiv ℝ φ y + w.toBallC2.extendFDeriv y) y := fun y hy => by
      rw [w.toBallC2.extendFDeriv_of_mem (ball_subset_closedBall hy)]
      exact ((hφ.differentiable (by norm_num) y).hasFDerivAt).add (w.toBallC2.hasFDerivAt_extend hy)
    have hev : _root_.fderiv ℝ v =ᶠ[𝓝 x]
        fun y => _root_.fderiv ℝ φ y + w.toBallC2.extendFDeriv y := by
      filter_upwards [isOpen_ball.mem_nhds hx] with y hy using (h1 y hy).fderiv
    have h2 : HasFDerivAt (fun y => _root_.fderiv ℝ φ y + w.toBallC2.extendFDeriv y)
        (_root_.fderiv ℝ (_root_.fderiv ℝ φ) x +
          w.toBallC2.secondFDeriv ⟨x, ball_subset_closedBall hx⟩) x :=
      ((hDφ_c4.differentiable (by norm_num) x).hasFDerivAt).add
        (w.toBallC2.hasFDerivAt_extendFDeriv hx)
    rw [hev.fderiv_eq, h2.fderiv]
  refine ⟨v, (hφ.continuous.add w.toBallC2.continuous_extend).continuousOn, hv_c4,
    fun x hx => by rw [hD2v_eq x hx]; exact hw_cone ⟨x, ball_subset_closedBall hx⟩,
    fun x hx => by rw [hD2v_eq x hx]; exact hw_pde ⟨x, ball_subset_closedBall hx⟩,
    fun q hq => by
      have hq_cl : q ∈ closedBall (0 : E) 1 := sphere_subset_closedBall hq
      have hq_n : ‖q‖ = 1 := mem_sphere_zero_iff_norm.1 hq
      have hw0 : w.toBallC2.extend q = 0 := by
        rw [w.toBallC2.extend_of_mem hq_cl]
        exact w.eq_zero_of_norm_eq_one ⟨q, hq_cl⟩ hq_n
      simp [v, hw0]⟩

private theorem exists_starting_rhs_on_ball {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ n + 1)
    {φ : E → ℝ} (hφ : ContDiff ℝ 5 φ) :
    ∃ A₀ : ℝ, 0 < A₀ ∧
      (∀ x ∈ ball (0 : E) 2,
        _root_.fderiv ℝ (_root_.fderiv ℝ φ) x + A₀ • idBilin n ∈ kHessianCone (n := n) k) ∧
      ContDiffOn ℝ 3 (fun x => kHessianRoot k (_root_.fderiv ℝ (_root_.fderiv ℝ φ) x +
        A₀ • idBilin n)) (ball (0 : E) 2) ∧
      ∀ x ∈ closedBall (0 : E) 1,
        0 < kHessianRoot k (_root_.fderiv ℝ (_root_.fderiv ℝ φ) x + A₀ • idBilin n) := by
  have hDφ_c4 : ContDiff ℝ 4 (_root_.fderiv ℝ φ) := hφ.fderiv_right (m := 4) (by norm_num)
  have hD2φ_c3 : ContDiff ℝ 3 (_root_.fderiv ℝ (_root_.fderiv ℝ φ)) :=
    hDφ_c4.fderiv_right (m := 3) (by norm_num)
  obtain ⟨r_cone, hr_cone, hr_sub⟩ :=
    Metric.isOpen_iff.1 (isOpen_kHessianCone (n := n) k) (idBilin n) (idBilin_mem_kHessianCone hkN)
  obtain ⟨B2₀, hB2₀⟩ := (isCompact_closedBall (0 : E) 2).exists_bound_of_continuousOn
    hD2φ_c3.continuous.continuousOn
  set B2 : ℝ := max B2₀ 0
  set A₀ : ℝ := max 1 (2 * B2 / r_cone + 1)
  have hA₀_pos : 0 < A₀ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let D2v₀ : E → Bilin := fun x => _root_.fderiv ℝ (_root_.fderiv ℝ φ) x + A₀ • idBilin n
  have hD2v₀_cone : ∀ x ∈ ball (0 : E) 2, D2v₀ x ∈ kHessianCone (n := n) k := fun x hx => by
    have hdist : ‖(A₀⁻¹ • D2v₀ x) - idBilin n‖ < r_cone := by
      have hEq : (A₀⁻¹ • D2v₀ x) - idBilin n =
          A₀⁻¹ • _root_.fderiv ℝ (_root_.fderiv ℝ φ) x := by
        simp only [D2v₀, smul_add, smul_smul, inv_mul_cancel₀ hA₀_pos.ne', one_smul,
          add_sub_cancel_right]
      rw [hEq, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hA₀_pos.le)]
      have hbd : ‖_root_.fderiv ℝ (_root_.fderiv ℝ φ) x‖ ≤ B2 :=
        (hB2₀ x (ball_subset_closedBall hx)).trans (le_max_left B2₀ 0)
      have hA_gt : 2 * B2 / r_cone < A₀ := lt_of_lt_of_le (by linarith) (le_max_right _ _)
      have hB2_nn : 0 ≤ B2 := le_max_right B2₀ 0
      rw [inv_mul_eq_div, div_lt_iff₀ hA₀_pos]
      have : 2 * B2 < A₀ * r_cone := (div_lt_iff₀ hr_cone).1 hA_gt
      linarith
    have hmem : A₀⁻¹ • D2v₀ x ∈ kHessianCone (n := n) k :=
      hr_sub (by rwa [mem_ball, dist_eq_norm])
    have hres : A₀ • (A₀⁻¹ • D2v₀ x) ∈ kHessianCone (n := n) k := by
      change IsStrictKAdmPV k (symMat (A₀ • (A₀⁻¹ • D2v₀ x)))
      rw [symMat_smul]
      exact hmem.smul hA₀_pos
    simpa [smul_smul, mul_inv_cancel₀ hA₀_pos.ne', one_smul] using hres
  have hg₀_c3 : ContDiffOn ℝ 3 (fun x => kHessianRoot k (D2v₀ x)) (ball (0 : E) 2) :=
    ((contDiffOn_kHessianRoot hk1).of_le (by norm_num)).comp
      (hD2φ_c3.add contDiff_const).contDiffOn hD2v₀_cone
  refine ⟨A₀, hA₀_pos, hD2v₀_cone, hg₀_c3, fun x hx =>
    Real.rpow_pos_of_pos ((hD2v₀_cone x (closedBall_subset_ball (by norm_num) hx)).2 k hk1 le_rfl)
      _⟩

private theorem exists_fderiv012_bounds_on_closedBall {φ : E → ℝ} (hφ : ContDiff ℝ 5 φ) :
    ∃ (Mφ₀ Mφ₁ Mφ₂ : ℝ),
      0 ≤ Mφ₀ ∧ 0 ≤ Mφ₁ ∧ 0 ≤ Mφ₂ ∧
      (∀ x ∈ closedBall (0 : E) 1, |φ x| ≤ Mφ₀) ∧
      (∀ x ∈ closedBall (0 : E) 1, ‖_root_.fderiv ℝ φ x‖ ≤ Mφ₁) ∧
      (∀ x ∈ closedBall (0 : E) 1, ‖_root_.fderiv ℝ (_root_.fderiv ℝ φ) x‖ ≤ Mφ₂) := by
  have hDφ : ContDiff ℝ 4 (_root_.fderiv ℝ φ) := hφ.fderiv_right (m := 4) (by norm_num)
  have hD2φ : ContDiff ℝ 3 (_root_.fderiv ℝ (_root_.fderiv ℝ φ)) :=
    hDφ.fderiv_right (m := 3) (by norm_num)
  have hcomp1 : IsCompact (closedBall (0 : E) 1) := isCompact_closedBall 0 1
  obtain ⟨M0, hM0⟩ := hcomp1.exists_bound_of_continuousOn hφ.continuous.continuousOn
  obtain ⟨M1, hM1⟩ := hcomp1.exists_bound_of_continuousOn hDφ.continuous.continuousOn
  obtain ⟨M2, hM2⟩ := hcomp1.exists_bound_of_continuousOn hD2φ.continuous.continuousOn
  refine ⟨max M0 0, max M1 0, max M2 0,
    le_max_right _ 0, le_max_right _ 0, le_max_right _ 0,
    fun x hx => by simpa [Real.norm_eq_abs] using (hM0 x hx).trans (le_max_left _ 0),
    fun x hx => (hM1 x hx).trans (le_max_left _ 0),
    fun x hx => (hM2 x hx).trans (le_max_left _ 0)⟩

private theorem exists_fderiv_bound_on_closedBall {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {f : E → F} {m : ℕ} (hf : ContDiff ℝ (m + 1 : ℕ) f) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ closedBall (0 : E) 1, ‖_root_.fderiv ℝ f x‖ ≤ M := by
  have hDf : ContDiff ℝ m (_root_.fderiv ℝ f) := hf.fderiv_right (m := m) (by norm_cast)
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : E) 1).exists_bound_of_continuousOn
    hDf.continuous.continuousOn
  exact ⟨max M 0, le_max_right _ 0, fun x hx => (hM x hx).trans (le_max_left _ 0)⟩

private theorem exists_fderiv34_bounds_on_closedBall {φ : E → ℝ} (hφ : ContDiff ℝ 5 φ) :
    ∃ (Mφ₃ Mφ₄ : ℝ),
      0 ≤ Mφ₃ ∧ 0 ≤ Mφ₄ ∧
      (∀ x ∈ closedBall (0 : E) 1,
        ‖_root_.fderiv ℝ (_root_.fderiv ℝ (_root_.fderiv ℝ φ)) x‖ ≤ Mφ₃) ∧
      (∀ x ∈ closedBall (0 : E) 1,
        ‖_root_.fderiv ℝ (_root_.fderiv ℝ (_root_.fderiv ℝ (_root_.fderiv ℝ φ))) x‖ ≤ Mφ₄) := by
  have hD1φ : ContDiff ℝ 4 (_root_.fderiv ℝ φ) := hφ.fderiv_right (m := 4) (by norm_num)
  have hD2φ : ContDiff ℝ 3 (_root_.fderiv ℝ (_root_.fderiv ℝ φ)) :=
    hD1φ.fderiv_right (m := 3) (by norm_num)
  have hD3φ : ContDiff ℝ 2 (_root_.fderiv ℝ (_root_.fderiv ℝ (_root_.fderiv ℝ φ))) :=
    hD2φ.fderiv_right (m := 2) (by norm_num)
  obtain ⟨M3, hM3_nn, hM3⟩ := exists_fderiv_bound_on_closedBall (m := 2) hD2φ
  obtain ⟨M4, hM4_nn, hM4⟩ := exists_fderiv_bound_on_closedBall (m := 1) hD3φ
  exact ⟨M3, M4, hM3_nn, hM4_nn, hM3, hM4⟩

private theorem exists_c2_bounds_pair_on_closedBall {g₀ g : E → ℝ}
    (hg₀_c3 : ContDiffOn ℝ 3 g₀ (ball (0 : E) 2)) (hg : ContDiff ℝ 3 g)
    (hg₀_pos : ∀ x ∈ closedBall (0 : E) 1, 0 < g₀ x)
    (hg_pos : ∀ x ∈ closedBall (0 : E) 1, 0 < g x) :
    ∃ (c_g Mg₀ Mg₁ Mg₂ : ℝ),
      0 < c_g ∧ 0 ≤ Mg₀ ∧ 0 ≤ Mg₁ ∧ 0 ≤ Mg₂ ∧
      (∀ x ∈ closedBall (0 : E) 1, c_g ≤ g₀ x) ∧
      (∀ x ∈ closedBall (0 : E) 1, c_g ≤ g x) ∧
      (∀ x ∈ closedBall (0 : E) 1, |g₀ x| ≤ Mg₀) ∧
      (∀ x ∈ closedBall (0 : E) 1, |g x| ≤ Mg₀) ∧
      (∀ x ∈ closedBall (0 : E) 1, ‖_root_.fderiv ℝ g₀ x‖ ≤ Mg₁) ∧
      (∀ x ∈ closedBall (0 : E) 1, ‖_root_.fderiv ℝ g x‖ ≤ Mg₁) ∧
      (∀ x ∈ closedBall (0 : E) 1, ‖_root_.fderiv ℝ (_root_.fderiv ℝ g₀) x‖ ≤ Mg₂) ∧
      (∀ x ∈ closedBall (0 : E) 1, ‖_root_.fderiv ℝ (_root_.fderiv ℝ g) x‖ ≤ Mg₂) := by
  have hsub2 : closedBall (0 : E) 1 ⊆ ball (0 : E) 2 := closedBall_subset_ball (by norm_num)
  have hcomp1 : IsCompact (closedBall (0 : E) 1) := isCompact_closedBall 0 1
  have hne1 : (closedBall (0 : E) 1).Nonempty := ⟨0, mem_closedBall_self zero_le_one⟩
  obtain ⟨x0, hx0, hx0_min⟩ := hcomp1.exists_isMinOn hne1 (hg₀_c3.continuousOn.mono hsub2)
  obtain ⟨x1, hx1, hx1_min⟩ := hcomp1.exists_isMinOn hne1 hg.continuous.continuousOn
  have hDg₀ : ContDiffOn ℝ 2 (_root_.fderiv ℝ g₀) (ball (0 : E) 2) :=
    hg₀_c3.fderiv_of_isOpen isOpen_ball (m := 2) (by norm_num)
  have hD2g₀ : ContDiffOn ℝ 1 (_root_.fderiv ℝ (_root_.fderiv ℝ g₀)) (ball (0 : E) 2) :=
    hDg₀.fderiv_of_isOpen isOpen_ball (m := 1) (by norm_num)
  have hDg : ContDiff ℝ 2 (_root_.fderiv ℝ g) := hg.fderiv_right (m := 2) (by norm_num)
  have hD2g : ContDiff ℝ 1 (_root_.fderiv ℝ (_root_.fderiv ℝ g)) :=
    hDg.fderiv_right (m := 1) (by norm_num)
  obtain ⟨A0, hA0⟩ := hcomp1.exists_bound_of_continuousOn (hg₀_c3.continuousOn.mono hsub2)
  obtain ⟨B0, hB0⟩ := hcomp1.exists_bound_of_continuousOn hg.continuous.continuousOn
  obtain ⟨A1, hA1⟩ := hcomp1.exists_bound_of_continuousOn (hDg₀.continuousOn.mono hsub2)
  obtain ⟨B1, hB1⟩ := hcomp1.exists_bound_of_continuousOn hDg.continuous.continuousOn
  obtain ⟨A2, hA2⟩ := hcomp1.exists_bound_of_continuousOn (hD2g₀.continuousOn.mono hsub2)
  obtain ⟨B2, hB2⟩ := hcomp1.exists_bound_of_continuousOn hD2g.continuous.continuousOn
  refine ⟨min (g₀ x0) (g x1), max (max A0 B0) 0, max (max A1 B1) 0, max (max A2 B2) 0,
    lt_min (hg₀_pos x0 hx0) (hg_pos x1 hx1), le_max_right _ 0, le_max_right _ 0, le_max_right _ 0,
    fun x hx => (min_le_left _ _).trans (hx0_min hx),
    fun x hx => (min_le_right _ _).trans (hx1_min hx),
    fun x hx => by
      simpa [Real.norm_eq_abs] using (hA0 x hx).trans ((le_max_left _ _).trans (le_max_left _ 0)),
    fun x hx => by
      simpa [Real.norm_eq_abs] using (hB0 x hx).trans ((le_max_right _ _).trans (le_max_left _ 0)),
    fun x hx => (hA1 x hx).trans ((le_max_left _ _).trans (le_max_left _ 0)),
    fun x hx => (hB1 x hx).trans ((le_max_right _ _).trans (le_max_left _ 0)),
    fun x hx => (hA2 x hx).trans ((le_max_left _ _).trans (le_max_left _ 0)),
    fun x hx => (hB2 x hx).trans ((le_max_right _ _).trans (le_max_left _ 0))⟩

private theorem exists_homotopy_apriori_bound {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ n + 1)
    {φ g₀ g : E → ℝ} (hφ : ContDiff ℝ 5 φ)
    (hg₀_c3 : ContDiffOn ℝ 3 g₀ (ball (0 : E) 2)) (hg : ContDiff ℝ 3 g)
    (hg₀_pos : ∀ x ∈ closedBall (0 : E) 1, 0 < g₀ x)
    (hg_pos : ∀ x ∈ closedBall (0 : E) 1, 0 < g x) :
    ∃ (c_g : ℝ) (α : ℝ≥0) (M_tot : ℝ),
      0 < c_g ∧ 0 < α ∧ α < 1 ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ closedBall (0 : E) 1, c_g ≤ (1 - t) * g₀ x + t * g x) ∧
      ∀ s ∈ Icc (0 : ℝ) 1, ∀ w : BallC2ZeroHolderSpace α n,
        (∀ x : closedBall (0 : E) 1,
          _root_.fderiv ℝ (_root_.fderiv ℝ φ) x + w.toBallC2.secondFDeriv x ∈
            kHessianCone (n := n) k) →
        (∀ x : closedBall (0 : E) 1,
          kHessianRoot k (_root_.fderiv ℝ (_root_.fderiv ℝ φ) x + w.toBallC2.secondFDeriv x) =
            (1 - s) * g₀ x + s * g x) →
        ‖w‖ ≤ M_tot := by
  have hφ4 : ContDiff ℝ 4 φ := hφ.of_le (by norm_num)
  obtain ⟨Mφ₀, Mφ₁, Mφ₂, hMφ₀, hMφ₁, hMφ₂, hφ₀, hφ₁, hφ₂⟩ :=
    exists_fderiv012_bounds_on_closedBall hφ
  obtain ⟨Mφ₃, Mφ₄, hMφ₃, hMφ₄, hφ₃, hφ₄⟩ := exists_fderiv34_bounds_on_closedBall hφ
  obtain ⟨c_g, Mg₀, Mg₁, Mg₂, hcg, hMg₀, hMg₁, hMg₂,
    hlow0, hlow1, hbd0, hbd1, hDbd0, hDbd1, hD2bd0, hD2bd1⟩ :=
    exists_c2_bounds_pair_on_closedBall hg₀_c3 hg hg₀_pos hg_pos
  obtain ⟨α, M_tot, hα, hα1, _, hapriori⟩ := exists_ball_kHessian_holder_apriori (n := n)
    hk1 hkN hcg hMg₀ hMg₁ hMg₂ hMφ₀ hMφ₁ hMφ₂ hMφ₃ hMφ₄
  refine ⟨c_g, α, M_tot, hcg, hα, hα1, fun t ht x hx => ?_, fun s hs w hw_cone hw_pde => ?_⟩
  · have h0 : c_g ≤ g₀ x := hlow0 x hx
    have h1 : c_g ≤ g x := hlow1 x hx
    have h1t : 0 ≤ 1 - t := sub_nonneg.2 ht.2
    have ht0 : 0 ≤ t := ht.1
    nlinarith
  · obtain ⟨hgs_c3, hgs_cont, hgs_low, hgs_bd, hDgs_bd, hD2gs_bd⟩ := homotopy_rhs_bounds
      hg₀_c3 hg hs.1 hs.2 hlow0 hlow1 hbd0 hbd1 hDbd0 hDbd1 hD2bd0 hD2bd1
    exact hapriori hφ4 hφ₀ hφ₁ hφ₂ hφ₃ hφ₄
      hgs_c3 hgs_cont hgs_low hgs_bd hDgs_bd hD2gs_bd hw_cone hw_pde

/-- **Classical Dirichlet solver for the $k$-Hessian equation on the unit ball.**
For `1 ≤ k ≤ n + 1`, smooth boundary data `φ ∈ C⁵(E)`, and smooth positive right-hand side
`g ∈ C³(E)` with `g > 0` on `closedBall 0 1`, there exists a classical admissible solution
`v ∈ C⁴(ball 0 1) ∩ C(closedBall 0 1)` of `kHessianRoot k (D²v) = g` in `ball 0 1` with
`v = φ` on `sphere 0 1`. -/
theorem exists_ball_kHessian_classical_sol {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ n + 1)
    {φ g : E → ℝ} (hφ : ContDiff ℝ 5 φ) (hg : ContDiff ℝ 3 g)
    (hg_pos : ∀ x ∈ closedBall (0 : E) 1, 0 < g x) :
    ∃ v : E → ℝ,
      ContinuousOn v (closedBall (0 : E) 1) ∧
      ContDiffOn ℝ 4 v (ball (0 : E) 1) ∧
      (∀ x ∈ ball (0 : E) 1, _root_.fderiv ℝ (_root_.fderiv ℝ v) x ∈ kHessianCone (n := n) k) ∧
      (∀ x ∈ ball (0 : E) 1, kHessianRoot k (_root_.fderiv ℝ (_root_.fderiv ℝ v) x) = g x) ∧
      (∀ q ∈ sphere (0 : E) 1, v q = φ q) := by
  obtain ⟨A₀, _, hD2v₀_cone, hg₀_c3, hg₀_pos⟩ := exists_starting_rhs_on_ball hk1 hkN hφ
  let g₀ : E → ℝ := fun x =>
    kHessianRoot k (_root_.fderiv ℝ (_root_.fderiv ℝ φ) x + A₀ • idBilin n)
  obtain ⟨c_g, α, M_tot, hcg, hα, hα1, hlow, hapriori⟩ :=
    exists_homotopy_apriori_bound hk1 hkN hφ hg₀_c3 hg hg₀_pos hg_pos
  let B₀ : HolderSpace α (closedBall (0 : E) 1) Bilin :=
    (BallC2HolderSpace.ofContDiff (hφ.of_le (by norm_num)) hα1.le).secondFDeriv
  have hB₀_eq : ∀ x : closedBall (0 : E) 1, B₀ x = _root_.fderiv ℝ (_root_.fderiv ℝ φ) x :=
    fun x => BallC2HolderSpace.ofContDiff_secondFDeriv _ hα1.le x
  let G₀ : HolderSpace α (closedBall (0 : E) 1) ℝ :=
    holderSpaceOfContDiffOnBallTwo hα1.le (hg₀_c3.of_le (by norm_num))
  let G₁ : HolderSpace α (closedBall (0 : E) 1) ℝ :=
    holderSpaceOfContDiffOnBallTwo hα1.le ((hg.of_le (by norm_num)).contDiffOn)
  let G_path : ℝ → HolderSpace α (closedBall (0 : E) 1) ℝ := fun t => (1 - t) • G₀ + t • G₁
  have hG_path_cont : Continuous G_path :=
    ((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const)
  have hG_path_eq : ∀ (t : ℝ) (x : closedBall (0 : E) 1),
      G_path t x = (1 - t) * g₀ x + t * g x := fun t x => by
    simp only [G_path, HolderSpace.add_apply, HolderSpace.smul_apply, smul_eq_mul,
      G₀, G₁, holderSpaceOfContDiffOnBallTwo_apply]
    rfl
  let S : Set ℝ := {t | ∃ w : BallC2ZeroHolderSpace α n,
    (∀ x : closedBall (0 : E) 1, B₀ x + w.toBallC2.secondFDeriv x ∈ kHessianCone (n := n) k) ∧
    (∀ x : closedBall (0 : E) 1,
      kHessianRoot k (B₀ x + w.toBallC2.secondFDeriv x) = G_path t x)}
  have h0_mem : (0 : ℝ) ∈ S := by
    let q₀ : E → ℝ := fun x => (A₀ / 2) * (‖x‖ ^ 2 - 1)
    have hq₀_c3 : ContDiff ℝ 3 q₀ :=
      (contDiff_const.mul ((contDiff_norm_sq ℝ).sub contDiff_const)).of_le (by norm_cast)
    let w₀ : BallC2ZeroHolderSpace α n := BallC2ZeroHolderSpace.ofContDiff hq₀_c3 hα1.le
      fun x hx => by simp [q₀, hx]
    have hw₀_D2 : ∀ x : closedBall (0 : E) 1,
        B₀ x + w₀.toBallC2.secondFDeriv x =
          _root_.fderiv ℝ (_root_.fderiv ℝ φ) x + A₀ • idBilin n := fun x => by
      rw [hB₀_eq x, BallC2ZeroHolderSpace.ofContDiff_toBallC2,
        BallC2HolderSpace.ofContDiff_secondFDeriv, fderiv_fderiv_quad_ball]
    refine ⟨w₀, fun x => by
      rw [hw₀_D2 x]; exact hD2v₀_cone x (closedBall_subset_ball (by norm_num) x.2),
      fun x => by rw [hw₀_D2 x, hG_path_eq]; simp [g₀]⟩
  have hS_open : IsOpen S := by
    rw [Metric.isOpen_iff]
    intro t ht
    obtain ⟨w, hw_cone, hw_pde⟩ := ht
    obtain ⟨ε, hε, hsol⟩ := kHessianHolderOp_eventually_solvable hk1 hkN hα hα1 B₀ w hw_cone
    have hop_eq : kHessianHolderOp k B₀ w = G_path t := HolderSpace.ext fun x => by
      rw [kHessianHolderOp_apply_of_cone hk1 hw_cone x, hw_pde x]
    obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.1 hG_path_cont.continuousAt ε hε
    refine ⟨δ, hδ, fun s hs => ?_⟩
    have hdist : ‖G_path s - kHessianHolderOp k B₀ w‖ < ε := by
      rw [hop_eq, ← dist_eq_norm]; exact hball hs
    exact hsol (G_path s) hdist
  have hSI_closed : IsClosed (S ∩ Icc (0 : ℝ) 1) :=
    isClosed_kHessian_continuity_set hk1 hkN hα hcg B₀ G_path hG_path_cont
      (fun t ht x => by rw [hG_path_eq]; exact hlow t ht x x.2)
      (fun s hs w hw_cone hw_pde => hapriori s hs w
        (fun x => by rw [← hB₀_eq x]; exact hw_cone x)
        (fun x => by
          have hx := hw_pde x
          rw [hB₀_eq x, hG_path_eq] at hx
          exact hx))
  have h1_mem : (1 : ℝ) ∈ S := by
    by_contra h1_not
    have hcov : Icc (0 : ℝ) 1 ⊆ S ∪ (S ∩ Icc (0 : ℝ) 1)ᶜ := fun t _ => by
      by_cases ht : t ∈ S
      · exact Or.inl ht
      · exact Or.inr fun h => ht h.1
    have hneL : (Icc (0 : ℝ) 1 ∩ S).Nonempty := ⟨0, left_mem_Icc.2 zero_le_one, h0_mem⟩
    have hneR : (Icc (0 : ℝ) 1 ∩ (S ∩ Icc (0 : ℝ) 1)ᶜ).Nonempty :=
      ⟨1, right_mem_Icc.2 zero_le_one, fun h => h1_not h.1⟩
    obtain ⟨t, htI, htS, htNot⟩ :=
      isPreconnected_Icc S (S ∩ Icc (0 : ℝ) 1)ᶜ hS_open hSI_closed.isOpen_compl hcov hneL hneR
    exact htNot ⟨htS, htI⟩
  obtain ⟨w, hw_cone, hw_pde⟩ := h1_mem
  exact extract_ball_kHessian_classical_sol hk1 hkN hα hα1 hφ hg w
    (fun x => by rw [← hB₀_eq x]; exact hw_cone x)
    (fun x => by rw [← hB₀_eq x, hw_pde x, hG_path_eq]; ring)

end BallKHessianClassicalSolver

end TauCeti.PDE
