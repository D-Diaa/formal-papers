/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.NonlinearPotentialPDE.BallHessianSolver
public import PaperLib.Analysis.NonlinearPotentialPDE.KHessianApprox
public import PaperLib.Analysis.NonlinearPotentialPDE.KHessianBarrier
public import PaperLib.Analysis.NonlinearPotentialPDE.KHessianMeasure.Classical
public import PaperLib.Analysis.NonlinearPotentialPDE.KHessianMeasure.Measure
public import PaperLib.Analysis.NonlinearPotentialPDE.KHessianMeasure.Subharmonic

import PaperLib.Analysis.NonlinearPotentialPDE.HessianConeAlgebra
import PaperLib.Analysis.NonlinearPotentialPDE.HessianGardingCone
import PaperLib.Analysis.NonlinearPotentialPDE.KHessianSubharmonic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Measure.Restrict
import Mathlib.Topology.Bases

/-!
# Global Perron Solver for the Continuous $k$-Hessian Dirichlet Problem

Constructs the global continuous viscosity solution `TauCeti.PDE.perronSol` of
$$F_k[W] = h \quad \text{in } \Omega, \qquad W = 0 \quad \text{on } \partial\Omega$$
for any uniformly $(k-1)$-convex bounded domain $\Omega \subset \mathbb{R}^{n+1}$ and any
continuous nonnegative density $h \in C(\overline{\Omega})$, and identifies its Trudinger–Wang
Hessian measure on $\Omega$ with $h\,dx$:

1. Quadratic perturbation bound `TauCeti.PDE.ballKHessianSol_add_quad_le` and general local
   comparison `TauCeti.PDE.local_subsol_le_classical` between ball subsolutions and classical
   $C^2$ $k$-admissible supersolutions.
2. Perron family `TauCeti.PDE.IsKHessianSubsol`, global strict barrier, finite maxima, and
   ball-lifting invariance.
3. Global uniform continuity of `TauCeti.PDE.perronSol` on $\overline{\Omega}$ via Walsh's
   translation method, showing that `perronSol` is itself a Perron subsolution and solves the
   Dirichlet problem on every closed ball $\overline{B(x_0, R)} \subset \Omega$.
4. Countable open-ball patching and local quadratic gluing proving
   `(μOp (perronSol k Ω h)).restrict Ω = (volume.withDensity (ENNReal.ofReal ∘ h)).restrict Ω`
   on `Ω`.
-/

public section

noncomputable section

open Filter Matrix MeasureTheory Metric Set Topology
open scoped ENNReal NNReal

namespace TauCeti.PDE

section KHessianPerron

variable {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin (n + 1))

private lemma quad_contDiff (c d : ℝ) (x₀ : E) :
    ContDiff ℝ 2 (fun y : E => (c / 2) * ‖y - x₀‖ ^ 2 + d) :=
  (contDiff_const.mul (((contDiff_norm_sq ℝ).of_le (by norm_cast)).comp
    (contDiff_id.sub contDiff_const))).add contDiff_const

private lemma isKAdmissible_of_strict {k : ℕ} {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (h : IsStrictKAdmPV k A) : IsKAdmissibleMatrix k A := by
  rw [isKAdmissibleMatrix_iff]; rw [pv_isStrictKAdm_iff] at h
  exact ⟨h.1, fun j hj1 hjk => (h.2 j hj1 hjk).le⟩

private lemma not_mem_of_mem_frontier_open {U : Set E} (hUo : IsOpen U) {x : E}
    (hx : x ∈ frontier U) : x ∉ U := by
  rw [frontier_eq_closure_inter_closure] at hx
  have h2 := hx.2; rw [hUo.isClosed_compl.closure_eq] at h2; exact h2

private lemma mem_frontier_of_closure_not_mem {U : Set E} (hUo : IsOpen U) {x : E}
    (hcl : x ∈ closure U) (hnot : x ∉ U) : x ∈ frontier U := by
  rw [frontier_eq_closure_inter_closure]
  exact ⟨hcl, by rw [hUo.isClosed_compl.closure_eq]; exact hnot⟩

private lemma ereal_coe_max (a b : ℝ) : ((max a b : ℝ) : EReal) = max (a : EReal) (b : EReal) :=
  Monotone.map_max EReal.coe_strictMono.monotone

private lemma rpow_half_R_sq_le {k : ℕ} (hk1 : 1 ≤ k) {C R η δ : ℝ}
    (hC : 0 < C) (hη : 0 < η) (hδ0 : 0 ≤ δ) (hδ : δ ≤ C * (η / (R ^ 2 + 1)) ^ k) :
    (1 / 2 : ℝ) * (δ / C) ^ ((1 : ℝ) / k) * R ^ 2 ≤ η / 2 := by
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hR2 : 0 < R ^ 2 + 1 := by positivity
  have hdiv : δ / C ≤ (η / (R ^ 2 + 1)) ^ k := by rwa [div_le_iff₀ hC, mul_comm]
  have hrp : (δ / C) ^ ((1 : ℝ) / k) ≤ η / (R ^ 2 + 1) :=
    calc (δ / C) ^ ((1 : ℝ) / k)
        ≤ ((η / (R ^ 2 + 1)) ^ k) ^ ((1 : ℝ) / k) :=
          Real.rpow_le_rpow (div_nonneg hδ0 hC.le) hdiv (by positivity)
      _ = η / (R ^ 2 + 1) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (div_pos hη hR2).le,
            mul_one_div_cancel hk_ne, Real.rpow_one]
  have h1 : (1 / 2 : ℝ) * (δ / C) ^ ((1 : ℝ) / k) * R ^ 2 ≤
      (1 / 2 : ℝ) * (η / (R ^ 2 + 1)) * R ^ 2 := by nlinarith [sq_nonneg R]
  have h2 : (1 / 2 : ℝ) * (η / (R ^ 2 + 1)) * R ^ 2 ≤ η / 2 := by
    rw [show (1 / 2 : ℝ) * (η / (R ^ 2 + 1)) * R ^ 2 = (η / 2) * (R ^ 2 / (R ^ 2 + 1)) by ring]
    have hfrac : R ^ 2 / (R ^ 2 + 1) ≤ 1 := (div_le_one hR2).mpr (by linarith)
    nlinarith
  exact h1.trans h2

/-! ### 1. Perron Subsolutions, Quadratic Perturbation, and Local Classical Comparison -/

/-- A continuous function `w` on `closure Ω` is a Perron subsolution for `F_k[W] = h` on `Ω` with
nonpositive boundary data if `w ≤ 0` on `frontier Ω` and `w ≤ ballKHessianSol k x₀ R w h` on
every closed ball `closedBall x₀ R ⊆ Ω`. -/
def IsKHessianSubsol (k : ℕ) (Ω : Set E) (h w : E → ℝ) : Prop :=
  ContinuousOn w (closure Ω) ∧
  (∀ x ∈ frontier Ω, w x ≤ 0) ∧
  ∀ x₀ : E, ∀ R : ℝ, 0 < R → closedBall x₀ R ⊆ Ω →
    ∀ x ∈ closedBall x₀ R, w x ≤ ballKHessianSol k x₀ R w h x

/-- Specification equivalence for `IsKHessianSubsol`. -/
theorem isKHessianSubsol_iff (k : ℕ) (Ω : Set E) (h w : E → ℝ) :
    IsKHessianSubsol k Ω h w ↔
      ContinuousOn w (closure Ω) ∧
      (∀ x ∈ frontier Ω, w x ≤ 0) ∧
      ∀ x₀ : E, ∀ R : ℝ, 0 < R → closedBall x₀ R ⊆ Ω →
        ∀ x ∈ closedBall x₀ R, w x ≤ ballKHessianSol k x₀ R w h x := Iff.rfl

/-- Adding a convex quadratic `(c / 2) * ‖y - c₀‖ ^ 2 + d` (`c ≥ 0`) to a ball solution
yields a subsolution for `f + c ^ k * C(n + 1, k)`. -/
theorem ballKHessianSol_add_quad_le {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ n + 1)
    {x₀ c₀ : E} {R c d : ℝ} (hR : 0 < R) (hc : 0 ≤ c) {φ f : E → ℝ}
    (hφ : ContinuousOn φ (closedBall x₀ R)) (hf : ContinuousOn f (closedBall x₀ R))
    (hf_nn : ∀ x ∈ closedBall x₀ R, 0 ≤ f x) :
    ∀ x ∈ closedBall x₀ R,
      ballKHessianSol k x₀ R φ f x + ((c / 2) * ‖x - c₀‖ ^ 2 + d) ≤
        ballKHessianSol k x₀ R
          (fun y => φ y + ((c / 2) * ‖y - c₀‖ ^ 2 + d))
          (fun y => f y + c ^ k * (Nat.choose (n + 1) k : ℝ)) x := by
  let q : E → ℝ := fun y => (c / 2) * ‖y - c₀‖ ^ 2 + d
  have hq_c2 : ContDiff ℝ 2 q := quad_contDiff c d c₀
  have hch_pos : (0 : ℝ) < (Nat.choose (n + 1) k : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hkN)
  have hck_nn : 0 ≤ c ^ k * (Nat.choose (n + 1) k : ℝ) :=
    mul_nonneg (pow_nonneg hc k) hch_pos.le
  let v₁ : E → ℝ := ballKHessianSol k x₀ R φ f
  let v₂ : E → ℝ := ballKHessianSol k x₀ R (fun y => φ y + q y)
    (fun y => f y + c ^ k * (Nat.choose (n + 1) k : ℝ))
  have hv₁ : IsBallKHessianSol k x₀ R φ f v₁ :=
    isBallKHessianSol_ballKHessianSol hk1 hkN hR hφ hf hf_nn
  have hv₂ : IsBallKHessianSol k x₀ R (fun y => φ y + q y)
      (fun y => f y + c ^ k * (Nat.choose (n + 1) k : ℝ)) v₂ :=
    isBallKHessianSol_ballKHessianSol hk1 hkN hR
      (hφ.add hq_c2.continuous.continuousOn) (hf.add continuousOn_const)
      (fun y hy => add_nonneg (hf_nn y hy) hck_nn)
  intro x hx
  refine le_of_forall_pos_le_add fun η hη => ?_
  set ε : ℝ := min (η / 4) ((Nat.choose (n + 1) k : ℝ) * (η / (R ^ 2 + 1)) ^ k)
  have hε_pos : 0 < ε :=
    lt_min (by linarith) (mul_pos hch_pos (pow_pos (div_pos hη (by positivity)) k))
  obtain ⟨φ', g', w, _, _, _, hw_cont, hw_c4, hw_adm, hw_op, hw_bdry, hw_close⟩ :=
    (isBallKHessianSol_iff.mp hv₁).2.2 ε hε_pos
  have hw_c2 : ContDiffOn ℝ 2 w (ball x₀ R) := hw_c4.of_le (by norm_num)
  set a : ℝ := (ε / (Nat.choose (n + 1) k : ℝ)) ^ ((1 : ℝ) / k)
  have ha_nn : 0 ≤ a := Real.rpow_nonneg (div_nonneg hε_pos.le hch_pos.le) _
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have ha_pow : a ^ k * (Nat.choose (n + 1) k : ℝ) = ε := by
    have hrp : a ^ k = ε / (Nat.choose (n + 1) k : ℝ) := by
      dsimp only [a]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (div_nonneg hε_pos.le hch_pos.le),
        one_div_mul_cancel hk_ne, Real.rpow_one]
    rw [hrp, div_mul_cancel₀ _ hch_pos.ne']
  let p : E → ℝ := fun y => (a / 2) * ‖y - x₀‖ ^ 2 + (-(a / 2) * R ^ 2)
  have hp_c2 : ContDiff ℝ 2 p := quad_contDiff a (-(a / 2) * R ^ 2) x₀
  let u : E → ℝ := fun y => (w y + q y) + p y + (-ε)
  have hq_adm : ∀ y, IsKAdmissibleMatrix k (euclidHessian q y) := fun y => by
    rw [hessianMatrix_quad_sub]; exact (isKAdmissibleMatrix_one_matrix k).smulPV hc
  have hp_adm : ∀ y, IsKAdmissibleMatrix k (euclidHessian p y) := fun y => by
    rw [hessianMatrix_quad_sub]; exact (isKAdmissibleMatrix_one_matrix k).smulPV ha_nn
  have hq_op : ∀ y, kHessianOp k q y = c ^ k * (Nat.choose (n + 1) k : ℝ) := fun y => by
    rw [kHessianOp_def, hessianMatrix_quad_sub, pvElemSymm_smul, elemSymmMatrix_one_matrix]
  have hp_op : ∀ y, kHessianOp k p y = ε := fun y => by
    rw [kHessianOp_def, hessianMatrix_quad_sub, pvElemSymm_smul, elemSymmMatrix_one_matrix,
      ha_pow]
  have hu_le_v₂ : ∀ y ∈ closedBall x₀ R, u y ≤ v₂ y :=
    classical_le_isBallKHessianSol hk1 hkN hR hv₂
      (((hw_c2.add hq_c2.contDiffOn).add hp_c2.contDiffOn).add contDiffOn_const)
      (((hw_cont.add hq_c2.continuous.continuousOn).add hp_c2.continuous.continuousOn).add
        continuousOn_const)
      (fun y hy => by
        rw [euclidHessian_add_const,
          hessianMatrix_add_on isOpen_ball hy (hw_c2.add hq_c2.contDiffOn) hp_c2.contDiffOn,
          hessianMatrix_add_on isOpen_ball hy hw_c2 hq_c2.contDiffOn]
        exact ((isKAdmissible_of_strict (hw_adm y hy)).addPV hkN (hq_adm y)).addPV hkN (hp_adm y))
      (fun y hy => by
        rw [kHessianOp_add_const]
        have h1 := kHessianOp_add_ge hk1 hkN isOpen_ball hy hw_c2 hq_c2.contDiffOn
          (isKAdmissible_of_strict (hw_adm y hy)) (hq_adm y)
        have h2 := kHessianOp_add_ge hk1 hkN isOpen_ball hy (hw_c2.add hq_c2.contDiffOn)
          hp_c2.contDiffOn h1.1 (hp_adm y)
        have hclose := (abs_lt.mp (hw_close y (ball_subset_closedBall hy)).2.1).1
        rw [hw_op y hy, hq_op y] at h1; rw [hp_op y] at h2
        linarith [h1.2, h2.2])
      (fun y hy => by
        have hdist : ‖y - x₀‖ = R := by simpa [mem_sphere, dist_eq_norm] using hy
        have hp0 : p y = 0 := by dsimp only [p]; rw [hdist]; ring
        have hclose := (abs_lt.mp (hw_close y (sphere_subset_closedBall hy)).1).2
        dsimp only [u]; rw [hw_bdry y hy, hp0]; linarith)
  have hux := hu_le_v₂ x hx
  have hwx := (abs_lt.mp (hw_close x hx).2.2).1
  have hp_ge : -(a / 2) * R ^ 2 ≤ p x := by dsimp only [p]; nlinarith [sq_nonneg ‖x - x₀‖]
  have hε_le : 2 * ε ≤ η / 2 := by
    linarith [min_le_left (η / 4) ((Nat.choose (n + 1) k : ℝ) * (η / (R ^ 2 + 1)) ^ k)]
  have haR_le : (a / 2) * R ^ 2 ≤ η / 2 := by
    simpa [a, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using
      rpow_half_R_sq_le hk1 hch_pos hη hε_pos.le (min_le_right _ _)
  dsimp only [u, v₂, q] at hux
  dsimp only [v₁] at hwx
  linarith

/-- Local comparison between a continuous ball subsolution `w` for `h` on a bounded open set `U`
and a `C²` `k`-admissible supersolution `φ` (`F_k[φ] ≤ h` in `U`, `w ≤ φ` on `∂U`). -/
theorem local_subsol_le_classical {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ n + 1)
    {U : Set E} (hUo : IsOpen U) (hUb : Bornology.IsBounded U) {h w φ : E → ℝ}
    (hh_cont : ContinuousOn h (closure U)) (hh_nn : ∀ x ∈ closure U, 0 ≤ h x)
    (hw_cont : ContinuousOn w (closure U))
    (hw_sub : ∀ x₀ : E, ∀ R : ℝ, 0 < R → closedBall x₀ R ⊆ U →
      ∀ x ∈ closedBall x₀ R, w x ≤ ballKHessianSol k x₀ R w h x)
    (hφ_c2 : ContDiffOn ℝ 2 φ U) (hφ_cont : ContinuousOn φ (closure U))
    (hφ_adm : ∀ x ∈ U, IsKAdmissibleMatrix k (euclidHessian φ x))
    (hφ_op : ∀ x ∈ U, kHessianOp k φ x ≤ h x)
    (hbdry : ∀ x ∈ frontier U, w x ≤ φ x) :
    ∀ x ∈ closure U, w x ≤ φ x := by
  intro y₀ hy₀
  by_contra hlt
  push Not at hlt
  obtain ⟨R₀, hR₀⟩ := hUb.subset_closedBall (0 : E)
  set R_U : ℝ := max R₀ 1
  have hR_U_pos : 0 < R_U := lt_of_lt_of_le one_pos (le_max_right R₀ 1)
  have hU_ball : closure U ⊆ closedBall (0 : E) R_U :=
    closure_minimal (hR₀.trans (closedBall_subset_closedBall (le_max_left R₀ 1)))
      isClosed_closedBall
  let q : E → ℝ := fun y => (1 / 2 : ℝ) * ‖y - (0 : E)‖ ^ 2 + (-(1 / 2 : ℝ) * R_U ^ 2)
  have hq_bounds :
      ∀ y ∈ closure U, -(1 / 2 : ℝ) * R_U ^ 2 ≤ q y ∧ q y ≤ 0 := fun y hy => by
    have hnorm : ‖y - (0 : E)‖ ≤ R_U := by
      simpa [mem_closedBall, dist_eq_norm] using hU_ball hy
    have hsq : ‖y - (0 : E)‖ ^ 2 ≤ R_U ^ 2 :=
      sq_le_sq' (by linarith [norm_nonneg (y - (0 : E))]) hnorm
    dsimp only [q]; constructor <;> nlinarith [sq_nonneg ‖y - (0 : E)‖]
  set ε : ℝ := (w y₀ - φ y₀) / (R_U ^ 2 + 1)
  have hε_pos : 0 < ε := div_pos (sub_pos.mpr hlt) (by positivity)
  have hch_pos : (0 : ℝ) < (Nat.choose (n + 1) k : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hkN)
  set η : ℝ := ε ^ k * (Nat.choose (n + 1) k : ℝ)
  have hη_pos : 0 < η := mul_pos (pow_pos hε_pos k) hch_pos
  let q_ε : E → ℝ := fun y => (ε / 2) * ‖y - (0 : E)‖ ^ 2 + (-(ε / 2) * R_U ^ 2)
  have hqε_eq : ∀ y, q_ε y = ε * q y := fun y => by dsimp only [q_ε, q]; ring
  let w_ε : E → ℝ := fun y => w y + q_ε y
  have hwε_cont : ContinuousOn w_ε (closure U) :=
    hw_cont.add (quad_contDiff ε (-(ε / 2) * R_U ^ 2) 0).continuous.continuousOn
  obtain ⟨xStar, hxStar_cl, hxStar_max⟩ :=
    hUb.isCompact_closure.exists_isMaxOn ⟨y₀, hy₀⟩ (hwε_cont.sub hφ_cont)
  set M : ℝ := w_ε xStar - φ xStar
  have hM_pos : 0 < M := by
    have h1 : w_ε y₀ - φ y₀ ≤ M := hxStar_max hy₀
    have h2 : -(1 / 2 : ℝ) * R_U ^ 2 ≤ q y₀ := (hq_bounds y₀ hy₀).1
    have h3 : ε * ((1 / 2 : ℝ) * R_U ^ 2) < w y₀ - φ y₀ := by
      dsimp only [ε]; rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]; nlinarith
    dsimp only [w_ε] at h1; rw [hqε_eq y₀] at h1; nlinarith
  have hxStar_U : xStar ∈ U := by
    by_contra hnotU
    have hle_fr : w xStar ≤ φ xStar :=
      hbdry xStar (mem_frontier_of_closure_not_mem hUo hxStar_cl hnotU)
    have hq_le : q xStar ≤ 0 := (hq_bounds xStar hxStar_cl).2
    have hM_le : M ≤ 0 := by dsimp only [M, w_ε]; rw [hqε_eq xStar]; nlinarith
    linarith
  obtain ⟨R₁, hR₁_pos, hR₁_sub⟩ := Metric.isOpen_iff.mp hUo xStar hxStar_U
  set R : ℝ := R₁ / 2
  have hR_pos : 0 < R := half_pos hR₁_pos
  have hball_sub : closedBall xStar R ⊆ U :=
    (closedBall_subset_ball (half_lt_self hR₁_pos)).trans hR₁_sub
  have hHφ_cont : ContinuousOn (euclidHessian φ) (closedBall xStar R) :=
    (continuousOn_hessianMatrix_of_contDiffOn hUo hφ_c2).mono hball_sub
  have hex_B : ∀ r ∈ Finset.range k, ∃ B : ℝ, 0 ≤ B ∧
      ∀ y ∈ closedBall xStar R, |elemSymmMatrix r (euclidHessian φ y)| ≤ B := fun r _ => by
    obtain ⟨B, hB⟩ := (isCompact_closedBall xStar R).exists_bound_of_continuousOn
      ((cont_pvElemSymm r).comp_continuousOn hHφ_cont)
    exact ⟨max B 0, le_max_right B 0, fun y hy =>
      (by simpa [Real.norm_eq_abs] using hB y hy :
        |elemSymmMatrix r (euclidHessian φ y)| ≤ B).trans (le_max_left B 0)⟩
  choose B_fn hB_nn hB_bd using hex_B
  set S_coeff : ℝ := ∑ r ∈ (Finset.range k).attach,
    B_fn r.1 r.2 * (Nat.choose (n + 1 - r.1) (n + 1 - k) : ℝ)
  have hS_nn : 0 ≤ S_coeff := Finset.sum_nonneg fun r _ =>
    mul_nonneg (hB_nn r.1 r.2) (Nat.cast_nonneg _)
  set γ : ℝ := min 1 (η / (S_coeff + 1))
  have hγ_pos : 0 < γ := lt_min one_pos (div_pos hη_pos (by linarith))
  have hγ_le1 : γ ≤ 1 := min_le_left _ _
  have hγ_S : γ * S_coeff ≤ η := by
    have h2 : γ * (S_coeff + 1) ≤ η := (le_div_iff₀ (by linarith)).mp (min_le_right _ _)
    nlinarith
  let quad_γ : E → ℝ := fun y => (γ / 2) * ‖y - xStar‖ ^ 2 + (-(γ / 2) * R ^ 2)
  have hquad_c2 : ContDiff ℝ 2 quad_γ := quad_contDiff γ (-(γ / 2) * R ^ 2) xStar
  let ψ : E → ℝ := fun y => (φ y + quad_γ y) + M
  have hψ_hess : ∀ y ∈ ball xStar R, euclidHessian ψ y =
      euclidHessian φ y + γ • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :=
    fun y hy => by
      rw [euclidHessian_add_const,
        hessianMatrix_add_on isOpen_ball hy (hφ_c2.mono (ball_subset_closedBall.trans hball_sub))
          hquad_c2.contDiffOn,
        hessianMatrix_quad_sub]
  have hψ_op : ∀ y ∈ ball xStar R, kHessianOp k ψ y ≤ h y + η := fun y hy => by
    rw [kHessianOp_def, hψ_hess y hy, pvElemSymm_add_smul_one hkN, Finset.sum_range_succ]
    have htop : elemSymmMatrix k (euclidHessian φ y) *
        (Nat.choose (n + 1 - k) (n + 1 - k) : ℝ) * γ ^ (k - k) = kHessianOp k φ y := by
      rw [Nat.choose_self, Nat.sub_self, Nat.cast_one, pow_zero, mul_one, mul_one, kHessianOp_def]
    rw [htop]
    have hrem : ∑ r ∈ Finset.range k,
        elemSymmMatrix r (euclidHessian φ y) *
          (Nat.choose (n + 1 - r) (n + 1 - k) : ℝ) * γ ^ (k - r) ≤ γ * S_coeff := by
      rw [← Finset.sum_attach (Finset.range k), Finset.mul_sum]
      refine Finset.sum_le_sum fun r _ => ?_
      have hpow : γ ^ (k - r.1) ≤ γ := by
        have hkr : 1 ≤ k - r.1 := by have := Finset.mem_range.mp r.2; omega
        exact (pow_le_pow_of_le_one hγ_pos.le hγ_le1 hkr).trans_eq (pow_one γ)
      have hBr : elemSymmMatrix r.1 (euclidHessian φ y) ≤ B_fn r.1 r.2 :=
        (le_abs_self _).trans (hB_bd r.1 r.2 y (ball_subset_closedBall hy))
      have hch_nn : (0 : ℝ) ≤ (Nat.choose (n + 1 - r.1) (n + 1 - k) : ℝ) := Nat.cast_nonneg _
      calc elemSymmMatrix r.1 (euclidHessian φ y) *
              (Nat.choose (n + 1 - r.1) (n + 1 - k) : ℝ) * γ ^ (k - r.1)
          ≤ B_fn r.1 r.2 * (Nat.choose (n + 1 - r.1) (n + 1 - k) : ℝ) * γ ^ (k - r.1) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hBr hch_nn) (pow_nonneg hγ_pos.le _)
        _ ≤ B_fn r.1 r.2 * (Nat.choose (n + 1 - r.1) (n + 1 - k) : ℝ) * γ :=
            mul_le_mul_of_nonneg_left hpow (mul_nonneg (hB_nn r.1 r.2) hch_nn)
        _ = γ * (B_fn r.1 r.2 * (Nat.choose (n + 1 - r.1) (n + 1 - k) : ℝ)) := by ring
    linarith [hφ_op y (hball_sub (ball_subset_closedBall hy)), hrem, hγ_S]
  have hv_sol := isBallKHessianSol_ballKHessianSol hk1 hkN hR_pos
    (hwε_cont.mono (hball_sub.trans subset_closure))
    ((hh_cont.mono (hball_sub.trans subset_closure)).add continuousOn_const)
    (fun y hy => add_nonneg (hh_nn y (subset_closure (hball_sub hy))) hη_pos.le)
  have hle_ψ : ∀ y ∈ closedBall xStar R,
      ballKHessianSol k xStar R w_ε (fun y => h y + η) y ≤ ψ y :=
    isBallKHessianSol_le_classical hk1 hkN hR_pos hv_sol
      (((hφ_c2.mono (ball_subset_closedBall.trans hball_sub)).add hquad_c2.contDiffOn).add
        contDiffOn_const)
      (((hφ_cont.mono (hball_sub.trans subset_closure)).add hquad_c2.continuous.continuousOn).add
        continuousOn_const)
      (fun y hy => by
        rw [hψ_hess y hy]
        exact (hφ_adm y (hball_sub (ball_subset_closedBall hy))).addPV hkN
          ((isKAdmissibleMatrix_one_matrix k).smulPV hγ_pos.le))
      hψ_op
      (fun y hy => by
        have hdist : ‖y - xStar‖ = R := by simpa [mem_sphere, dist_eq_norm] using hy
        have hq0 : quad_γ y = 0 := by dsimp only [quad_γ]; rw [hdist]; ring
        have hmax : w_ε y - φ y ≤ M :=
          hxStar_max (subset_closure (hball_sub (sphere_subset_closedBall hy)))
        dsimp only [ψ]; rw [hq0]; linarith)
  have hwε_le_v : w_ε xStar ≤ ballKHessianSol k xStar R w_ε (fun y => h y + η) xStar := by
    have h1 := hw_sub xStar R hR_pos hball_sub xStar (mem_closedBall_self hR_pos.le)
    have h2 := ballKHessianSol_add_quad_le hk1 hkN hR_pos hε_pos.le
      (c₀ := (0 : E)) (d := -(ε / 2) * R_U ^ 2)
      (hw_cont.mono (hball_sub.trans subset_closure))
      (hh_cont.mono (hball_sub.trans subset_closure))
      (fun y hy => hh_nn y (subset_closure (hball_sub hy)))
      xStar (mem_closedBall_self hR_pos.le)
    dsimp only [w_ε, q_ε, η] at h2 ⊢
    linarith
  have hv_le_ψ : ballKHessianSol k xStar R w_ε (fun y => h y + η) xStar ≤ ψ xStar :=
    hle_ψ xStar (mem_closedBall_self hR_pos.le)
  have hψ_at : ψ xStar = w_ε xStar - (γ / 2) * R ^ 2 := by
    dsimp only [ψ, quad_γ, M]; rw [sub_self, norm_zero]; ring
  have hpos_term : 0 < (γ / 2) * R ^ 2 := by positivity
  linarith

/-! ### 2. Structural Properties of the Perron Family -/

/-- Any classical `C²` `k`-admissible function `b` on `Ω`, continuous on `closure Ω`, with
`b ≤ 0` on `frontier Ω` and `h ≤ F_k[b]` on `Ω`, is a Perron subsolution. -/
theorem isKHessianSubsol_of_classical {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ n + 1)
    {Ω : Set E} {h b : E → ℝ}
    (hh_cont : ContinuousOn h (closure Ω)) (hh_nn : ∀ x ∈ closure Ω, 0 ≤ h x)
    (hb_c2 : ContDiffOn ℝ 2 b Ω) (hb_cont : ContinuousOn b (closure Ω))
    (hb_adm : ∀ x ∈ Ω, IsKAdmissibleMatrix k (euclidHessian b x))
    (hb_op : ∀ x ∈ Ω, h x ≤ kHessianOp k b x)
    (hb_fr : ∀ x ∈ frontier Ω, b x ≤ 0) :
    IsKHessianSubsol k Ω h b := by
  refine ⟨hb_cont, hb_fr, fun x₀ R hR hball x hx => ?_⟩
  have hv := isBallKHessianSol_ballKHessianSol hk1 hkN hR
    (hb_cont.mono (hball.trans subset_closure)) (hh_cont.mono (hball.trans subset_closure))
    (fun y hy => hh_nn y (subset_closure (hball hy)))
  exact classical_le_isBallKHessianSol hk1 hkN hR hv
    (hb_c2.mono (ball_subset_closedBall.trans hball)) (hb_cont.mono (hball.trans subset_closure))
    (fun y hy => hb_adm y (hball (ball_subset_closedBall hy)))
    (fun y hy => hb_op y (hball (ball_subset_closedBall hy)))
    (fun _ _ => le_rfl) x hx

/-- Existence of a global smooth strict Perron subsolution `A₀ * Ψ` vanishing on `∂Ω`. -/
theorem exists_perron_barrier {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ n + 1)
    {Ω W : Set E} (hΩ : IsUniformlyKMinusOneConvexDomain k Ω)
    {Ψ : E → ℝ} (hW_open : IsOpen W) (hW_sub : closure Ω ⊆ W) (hΨ_c2 : ContDiff ℝ 2 Ψ)
    (hΨ_zero : ∀ x ∈ frontier Ω, Ψ x = 0)
    (hΨ_adm : ∀ x ∈ W, IsStrictKAdmPV k (euclidHessian Ψ x))
    {h : E → ℝ} (hh_cont : ContinuousOn h (closure Ω))
    (hh_nn : ∀ x ∈ closure Ω, 0 ≤ h x) :
    ∃ A₀ : ℝ, 0 < A₀ ∧ IsKHessianSubsol k Ω h (fun x => A₀ * Ψ x) := by
  have hcl_comp : IsCompact (closure Ω) := hΩ.isBounded.isCompact_closure
  have hFΨ_cont : ContinuousOn (kHessianOp k Ψ) (closure Ω) :=
    (((cont_pvElemSymm k).comp_continuousOn
      (continuousOn_hessianMatrix_of_contDiffOn hW_open hΨ_c2.contDiffOn)).mono hW_sub).congr
      fun _ _ => kHessianOp_def k Ψ _
  obtain ⟨x_min, hx_min, hx_min_le⟩ :=
    hcl_comp.exists_isMinOn (hΩ.nonempty.mono subset_closure) hFΨ_cont
  set m_Ψ : ℝ := kHessianOp k Ψ x_min
  have hm_pos : 0 < m_Ψ := by
    dsimp only [m_Ψ]; rw [kHessianOp_def]
    exact ((pv_isStrictKAdm_iff k _).mp (hΨ_adm x_min (hW_sub hx_min))).2 k hk1 le_rfl
  obtain ⟨M_h, hM_h⟩ := hcl_comp.exists_bound_of_continuousOn hh_cont
  set t : ℝ := ((max M_h 0 + 1) / m_Ψ) ^ ((1 : ℝ) / k)
  have ht_nn : 0 ≤ t := Real.rpow_nonneg (by positivity) _
  set A₀ : ℝ := t + 1
  have hA₀_pos : 0 < A₀ := by dsimp only [A₀]; linarith
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hA₀_pow : (max M_h 0 + 1) / m_Ψ ≤ A₀ ^ k := by
    have ht_pow : t ^ k = (max M_h 0 + 1) / m_Ψ := by
      dsimp only [t]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), one_div_mul_cancel hk_ne,
        Real.rpow_one]
    exact ht_pow.symm.le.trans (pow_le_pow_left₀ ht_nn (by linarith) k)
  refine ⟨A₀, hA₀_pos, isKHessianSubsol_of_classical hk1 hkN hh_cont hh_nn
    (contDiff_const.mul hΨ_c2).contDiffOn (continuous_const.mul hΨ_c2.continuous).continuousOn
    (fun x hx => by
      rw [hessianMatrix_const_mul_on hΩ.isOpen hx hΨ_c2.contDiffOn A₀]
      exact (isKAdmissible_of_strict (hΨ_adm x (hW_sub (subset_closure hx)))).smulPV hA₀_pos.le)
    (fun x hx => by
      rw [kHessianOp_def, hessianMatrix_const_mul_on hΩ.isOpen hx hΨ_c2.contDiffOn A₀,
        pvElemSymm_smul, ← kHessianOp_def]
      have hhx : h x ≤ max M_h 0 :=
        ((le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hM_h x (subset_closure hx))).trans
          (le_max_left M_h 0)
      have hFge : m_Ψ ≤ kHessianOp k Ψ x := hx_min_le (subset_closure hx)
      have h1 : max M_h 0 + 1 ≤ A₀ ^ k * m_Ψ := (div_le_iff₀ hm_pos).mp hA₀_pow
      nlinarith [pow_nonneg hA₀_pos.le k])
    (fun x hx => by rw [hΨ_zero x hx, mul_zero])⟩

/-- Every Perron subsolution is nonpositive on `closure Ω`. -/
theorem isKHessianSubsol_le_zero {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ n + 1)
    {Ω : Set E} (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) {h w : E → ℝ}
    (hh_cont : ContinuousOn h (closure Ω)) (hh_nn : ∀ x ∈ closure Ω, 0 ≤ h x)
    (hw : IsKHessianSubsol k Ω h w) :
    ∀ x ∈ closure Ω, w x ≤ 0 := by
  have hzero_hess : ∀ x : E, euclidHessian (fun _ : E => (0 : ℝ)) x = 0 := fun x => by
    have h1 := hessianMatrix_quad_sub (n := n) 0 0 0 x
    simp only [zero_div, zero_mul, add_zero, zero_smul] at h1
    exact h1
  have hzero_op : ∀ x : E, kHessianOp k (fun _ : E => (0 : ℝ)) x = 0 := fun x => by
    rw [kHessianOp_def, hzero_hess x]
    have h1 := pvElemSymm_smul k (0 : ℝ) (0 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    rw [zero_smul, zero_pow (by omega)] at h1; simpa using h1
  exact local_subsol_le_classical hk1 hkN hΩo hΩb hh_cont hh_nn hw.1 hw.2.2
    contDiffOn_const continuousOn_const
    (fun x _ => by rw [hzero_hess x]; exact isKAdmissibleMatrix_zero k)
    (fun x hx => by rw [hzero_op x]; exact hh_nn x (subset_closure hx))
    hw.2.1

/-- Pointwise maximum of two Perron subsolutions is a Perron subsolution. -/
theorem isKHessianSubsol_max {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ n + 1)
    {Ω : Set E} {h w₁ w₂ : E → ℝ}
    (hh_cont : ContinuousOn h (closure Ω)) (hh_nn : ∀ x ∈ closure Ω, 0 ≤ h x)
    (hw₁ : IsKHessianSubsol k Ω h w₁) (hw₂ : IsKHessianSubsol k Ω h w₂) :
    IsKHessianSubsol k Ω h (fun x => max (w₁ x) (w₂ x)) := by
  refine ⟨hw₁.1.sup hw₂.1, fun x hx => max_le (hw₁.2.1 x hx) (hw₂.2.1 x hx),
    fun x₀ R hR hball x hx => ?_⟩
  have hv₁ := isBallKHessianSol_ballKHessianSol hk1 hkN hR
    (hw₁.1.mono (hball.trans subset_closure)) (hh_cont.mono (hball.trans subset_closure))
    (fun y hy => hh_nn y (subset_closure (hball hy)))
  have hv₂ := isBallKHessianSol_ballKHessianSol hk1 hkN hR
    (hw₂.1.mono (hball.trans subset_closure)) (hh_cont.mono (hball.trans subset_closure))
    (fun y hy => hh_nn y (subset_closure (hball hy)))
  have hvm := isBallKHessianSol_ballKHessianSol hk1 hkN hR
    ((hw₁.1.sup hw₂.1).mono (hball.trans subset_closure))
    (hh_cont.mono (hball.trans subset_closure))
    (fun y hy => hh_nn y (subset_closure (hball hy)))
  exact max_le
    ((hw₁.2.2 x₀ R hR hball x hx).trans
      (isBallKHessianSol_mono hk1 hkN hR hv₁ hvm (fun _ _ => le_rfl)
        (fun q _ => le_max_left _ _) x hx))
    ((hw₂.2.2 x₀ R hR hball x hx).trans
      (isBallKHessianSol_mono hk1 hkN hR hv₂ hvm (fun _ _ => le_rfl)
        (fun q _ => le_max_right _ _) x hx))

private lemma exists_ballLift_isKHessianSubsol {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ n + 1)
    {Ω : Set E} (hΩo : IsOpen Ω) {h w : E → ℝ}
    (hh_cont : ContinuousOn h (closure Ω)) (hh_nn : ∀ x ∈ closure Ω, 0 ≤ h x)
    (hw : IsKHessianSubsol k Ω h w) {x₀ : E} {R : ℝ}
    (hR : 0 < R) (hball : closedBall x₀ R ⊆ Ω) :
    ∃ wL : E → ℝ, IsKHessianSubsol k Ω h wL ∧
      ∀ x ∈ closedBall x₀ R, wL x = ballKHessianSol k x₀ R w h x := by
  classical
  let v : E → ℝ := ballKHessianSol k x₀ R w h
  have hv : IsBallKHessianSol k x₀ R w h v :=
    isBallKHessianSol_ballKHessianSol hk1 hkN hR
      (hw.1.mono (hball.trans subset_closure)) (hh_cont.mono (hball.trans subset_closure))
      (fun y hy => hh_nn y (subset_closure (hball hy)))
  have hv_spec := isBallKHessianSol_iff.mp hv
  let wL : E → ℝ := fun x => if x ∈ closedBall x₀ R then v x else w x
  have hw_le_wL : ∀ x ∈ closure Ω, w x ≤ wL x := fun x _ => by
    dsimp only [wL]
    split_ifs with hx
    · exact hw.2.2 x₀ R hR hball x hx
    · exact le_rfl
  have hwL_eq_w_out : ∀ x ∈ closure Ω \ ball x₀ R, wL x = w x := fun x hx => by
    dsimp only [wL]
    split_ifs with hcl
    · exact hv_spec.2.1 x (by rw [← closedBall_sdiff_ball]; exact ⟨hcl, hx.2⟩)
    · rfl
  have hwL_cont : ContinuousOn wL (closure Ω) := by
    have hunion : closedBall x₀ R ∪ (closure Ω \ ball x₀ R) = closure Ω := by
      ext x; constructor
      · exact fun h => h.elim (fun h => subset_closure (hball h)) (fun h => h.1)
      · intro hx; by_cases hb : x ∈ ball x₀ R
        · exact Or.inl (ball_subset_closedBall hb)
        · exact Or.inr ⟨hx, hb⟩
    rw [← hunion]
    refine ContinuousOn.union_of_isClosed
      (hv_spec.1.congr fun x hx => by dsimp only [wL]; simp only [hx, ↓reduceIte])
      ((hw.1.mono sdiff_subset).congr hwL_eq_w_out)
      isClosed_closedBall (isClosed_closure.sdiff isOpen_ball)
  have hwL_fr : ∀ x ∈ frontier Ω, wL x ≤ 0 := fun x hx => by
    have hnot : x ∉ closedBall x₀ R := fun h => not_mem_of_mem_frontier_open hΩo hx (hball h)
    dsimp only [wL]; simp only [hnot, ↓reduceIte]; exact hw.2.1 x hx
  refine ⟨wL, ⟨hwL_cont, hwL_fr, fun y₀ r hr hball_y x hx => ?_⟩,
    fun x hx => by dsimp only [wL]; simp only [hx, ↓reduceIte]; rfl⟩
  let v_y : E → ℝ := ballKHessianSol k y₀ r wL h
  have hvy := isBallKHessianSol_ballKHessianSol hk1 hkN hr
    (hwL_cont.mono (hball_y.trans subset_closure)) (hh_cont.mono (hball_y.trans subset_closure))
    (fun y hy => hh_nn y (subset_closure (hball_y hy)))
  have hvy_spec := isBallKHessianSol_iff.mp hvy
  have hvy_w := isBallKHessianSol_ballKHessianSol hk1 hkN hr
    (hw.1.mono (hball_y.trans subset_closure)) (hh_cont.mono (hball_y.trans subset_closure))
    (fun y hy => hh_nn y (subset_closure (hball_y hy)))
  have hw_le_vy : ∀ z ∈ closedBall y₀ r, w z ≤ v_y z := fun z hz =>
    (hw.2.2 y₀ r hr hball_y z hz).trans
      (isBallKHessianSol_mono hk1 hkN hr hvy_w hvy (fun _ _ => le_rfl)
        (fun q hq => hw_le_wL q (subset_closure (hball_y (sphere_subset_closedBall hq)))) z hz)
  by_cases hxb : x ∈ ball x₀ R
  · by_cases hxy : x ∈ ball y₀ r
    · have hch_pos : (0 : ℝ) < (Nat.choose (n + 1) k : ℝ) :=
        Nat.cast_pos.mpr (Nat.choose_pos hkN)
      let U : Set E := ball x₀ R ∩ ball y₀ r
      have hUo : IsOpen U := isOpen_ball.inter isOpen_ball
      have hclU_sub : closure U ⊆ closedBall x₀ R ∩ closedBall y₀ r :=
        closure_minimal (inter_subset_inter ball_subset_closedBall ball_subset_closedBall)
          (isClosed_closedBall.inter isClosed_closedBall)
      have hfr_le : ∀ z ∈ frontier U, v z ≤ v_y z := fun z hz => by
        have hz_cl := hclU_sub (frontier_subset_closure hz)
        have hz_not := not_mem_of_mem_frontier_open hUo hz
        by_cases hzb : z ∈ ball x₀ R
        · have hz_sphy : z ∈ sphere y₀ r := by
            rw [← closedBall_sdiff_ball]; exact ⟨hz_cl.2, fun h => hz_not ⟨hzb, h⟩⟩
          dsimp only [v_y]; rw [hvy_spec.2.1 z hz_sphy]
          dsimp only [wL]; simp only [hz_cl.1, ↓reduceIte]; exact le_rfl
        · rw [hv_spec.2.1 z (by rw [← closedBall_sdiff_ball]; exact ⟨hz_cl.1, hzb⟩)]
          exact hw_le_vy z hz_cl.2
      have hwx_eq : wL x = v x := by
        dsimp only [wL]; simp only [ball_subset_closedBall hxb, ↓reduceIte]
      rw [hwx_eq]
      refine le_of_forall_pos_le_add fun η hη => ?_
      set ε : ℝ := min (η / 8) ((Nat.choose (n + 1) k : ℝ) * (η / (R ^ 2 + 1)) ^ k / 2)
      have hε_pos : 0 < ε :=
        lt_min (by linarith) (half_pos (mul_pos hch_pos (pow_pos (div_pos hη (by positivity)) k)))
      obtain ⟨_, g₁, w₁, _, _, _, hw₁_cont, hw₁_c4, hw₁_adm, hw₁_op, _,
        hw₁_close⟩ := hv_spec.2.2 ε hε_pos
      obtain ⟨_, g₂, w₂, _, _, _, hw₂_cont, hw₂_c4, hw₂_adm, hw₂_op, _,
        hw₂_close⟩ := hvy_spec.2.2 ε hε_pos
      have hstab := kHessian_classical_stability hk1 hkN hR hUo
        (hclU_sub.trans inter_subset_left)
        ((hw₁_c4.of_le (by norm_num)).mono inter_subset_left)
        (hw₁_cont.mono (hclU_sub.trans inter_subset_left))
        ((hw₂_c4.of_le (by norm_num)).mono inter_subset_right)
        (hw₂_cont.mono (hclU_sub.trans inter_subset_right))
        (fun z hz => isKAdmissible_of_strict (hw₁_adm z hz.1))
        (fun z hz => isKAdmissible_of_strict (hw₂_adm z hz.2))
        (C := 2 * ε) (δ := 2 * ε) (by linarith)
        (fun z hz => by
          rw [hw₁_op z hz.1, hw₂_op z hz.2]
          have h1 := (abs_lt.mp (hw₁_close z (ball_subset_closedBall hz.1)).2.1).1
          have h2 := (abs_lt.mp (hw₂_close z (ball_subset_closedBall hz.2)).2.1).2
          linarith)
        (fun z hz => by
          have hz_cl := hclU_sub (frontier_subset_closure hz)
          have h1 := (abs_lt.mp (hw₁_close z hz_cl.1).2.2).2
          have h2 := (abs_lt.mp (hw₂_close z hz_cl.2).2.2).1
          linarith [hfr_le z hz])
        x (subset_closure ⟨hxb, hxy⟩)
      have h1 := (abs_lt.mp (hw₁_close x (ball_subset_closedBall hxb)).2.2).1
      have h2 := (abs_lt.mp (hw₂_close x (ball_subset_closedBall hxy)).2.2).2
      have h4ε : 4 * ε ≤ η / 2 := by
        linarith [min_le_left (η / 8) ((Nat.choose (n + 1) k : ℝ) * (η / (R ^ 2 + 1)) ^ k / 2)]
      have h2ε : 2 * ε ≤ (Nat.choose (n + 1) k : ℝ) * (η / (R ^ 2 + 1)) ^ k := by
        have hmin := min_le_right (η / 8)
          ((Nat.choose (n + 1) k : ℝ) * (η / (R ^ 2 + 1)) ^ k / 2)
        linarith
      have hR_term := rpow_half_R_sq_le hk1 hch_pos hη (δ := 2 * ε) (R := R) (by linarith) h2ε
      linarith
    · rw [hvy_spec.2.1 x (by rw [← closedBall_sdiff_ball]; exact ⟨hx, hxy⟩)]
  · rw [hwL_eq_w_out x ⟨subset_closure (hball_y hx), hxb⟩]; exact hw_le_vy x hx

/-! ### 3. The Global Perron Envelope and Walsh Continuity -/

/-- The Perron upper envelope for `F_k[W] = h` in `Ω` with zero boundary data. -/
def perronSol (k : ℕ) (Ω : Set E) (h : E → ℝ) (x : E) : ℝ :=
  sSup {y : ℝ | ∃ w : E → ℝ, IsKHessianSubsol k Ω h w ∧ w x = y}

/-- Definitional unfolding of `perronSol`. -/
theorem perronSol_def (k : ℕ) (Ω : Set E) (h : E → ℝ) (x : E) :
    perronSol k Ω h x =
      sSup {y : ℝ | ∃ w : E → ℝ, IsKHessianSubsol k Ω h w ∧ w x = y} := by
  rfl

/-- Any Perron subsolution lies below `perronSol` on `closure Ω`. -/
theorem le_perronSol_of_isKHessianSubsol {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ n + 1)
    {Ω : Set E} (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) {h w : E → ℝ}
    (hh_cont : ContinuousOn h (closure Ω)) (hh_nn : ∀ x ∈ closure Ω, 0 ≤ h x)
    (hw : IsKHessianSubsol k Ω h w) {x : E} (hx : x ∈ closure Ω) :
    w x ≤ perronSol k Ω h x := by
  rw [perronSol_def]
  refine le_csSup ⟨0, ?_⟩ ⟨w, hw, rfl⟩
  rintro _ ⟨w', hw', rfl⟩
  exact isKHessianSubsol_le_zero hk1 hkN hΩo hΩb hh_cont hh_nn hw' x hx

/-- `perronSol` is nonpositive on `closure Ω`. -/
theorem perronSol_nonpos {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ n + 1)
    {Ω : Set E} (hΩ : IsUniformlyKMinusOneConvexDomain k Ω) {h : E → ℝ}
    (hh_cont : ContinuousOn h (closure Ω)) (hh_nn : ∀ x ∈ closure Ω, 0 ≤ h x)
    {x : E} (hx : x ∈ closure Ω) :
    perronSol k Ω h x ≤ 0 := by
  obtain ⟨W, Ψ, hW_open, hW_sub, hΨ_c2, _, hΨ_zero, hΨ_adm⟩ :=
    exists_strict_kSubharmonic_defining hk1 hkN hΩ
  obtain ⟨A₀, _, hbar⟩ :=
    exists_perron_barrier hk1 hkN hΩ hW_open hW_sub hΨ_c2 hΨ_zero hΨ_adm hh_cont hh_nn
  rw [perronSol_def]
  refine csSup_le ⟨A₀ * Ψ x, fun y => A₀ * Ψ y, hbar, rfl⟩ ?_
  rintro _ ⟨w, hw, rfl⟩
  exact isKHessianSubsol_le_zero hk1 hkN hΩ.isOpen hΩ.isBounded hh_cont hh_nn hw x hx

/-- `perronSol` vanishes on `frontier Ω`. -/
theorem perronSol_eq_zero_frontier {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ n + 1)
    {Ω : Set E} (hΩ : IsUniformlyKMinusOneConvexDomain k Ω) {h : E → ℝ}
    (hh_cont : ContinuousOn h (closure Ω)) (hh_nn : ∀ x ∈ closure Ω, 0 ≤ h x)
    {x : E} (hx : x ∈ frontier Ω) :
    perronSol k Ω h x = 0 := by
  obtain ⟨W, Ψ, hW_open, hW_sub, hΨ_c2, _, hΨ_zero, hΨ_adm⟩ :=
    exists_strict_kSubharmonic_defining hk1 hkN hΩ
  obtain ⟨A₀, _, hbar⟩ :=
    exists_perron_barrier hk1 hkN hΩ hW_open hW_sub hΨ_c2 hΨ_zero hΨ_adm hh_cont hh_nn
  refine le_antisymm (perronSol_nonpos hk1 hkN hΩ hh_cont hh_nn (frontier_subset_closure hx)) ?_
  rw [show (0 : ℝ) = A₀ * Ψ x by rw [hΨ_zero x hx, mul_zero]]
  exact le_perronSol_of_isKHessianSubsol hk1 hkN hΩ.isOpen hΩ.isBounded hh_cont hh_nn hbar
    (frontier_subset_closure hx)

/-- Global continuity of `perronSol` on `closure Ω` via Walsh's translation method. -/
theorem continuousOn_perronSol {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ n + 1)
    {Ω : Set E} (hΩ : IsUniformlyKMinusOneConvexDomain k Ω) {h : E → ℝ}
    (hh_cont : ContinuousOn h (closure Ω)) (hh_nn : ∀ x ∈ closure Ω, 0 ≤ h x) :
    ContinuousOn (perronSol k Ω h) (closure Ω) := by
  classical
  obtain ⟨W, Ψ, hW_open, hW_sub, hΨ_c2, _, hΨ_zero, hΨ_adm⟩ :=
    exists_strict_kSubharmonic_defining hk1 hkN hΩ
  obtain ⟨A₀, _, hbar⟩ :=
    exists_perron_barrier hk1 hkN hΩ hW_open hW_sub hΨ_c2 hΨ_zero hΨ_adm hh_cont hh_nn
  let b : E → ℝ := fun x => A₀ * Ψ x
  have hb_cont : Continuous b := continuous_const.mul hΨ_c2.continuous
  have hb_zero : ∀ x ∈ frontier Ω, b x = 0 := fun x hx => by
    dsimp only [b]; rw [hΨ_zero x hx, mul_zero]
  have hcl_comp : IsCompact (closure Ω) := hΩ.isBounded.isCompact_closure
  obtain ⟨R₀, hR₀⟩ := hΩ.isBounded.subset_closedBall (0 : E)
  set R_Ω : ℝ := max R₀ 1
  have hR_Ω_pos : 0 < R_Ω := lt_of_lt_of_le one_pos (le_max_right R₀ 1)
  have hΩ_ball : closure Ω ⊆ closedBall (0 : E) R_Ω :=
    closure_minimal (hR₀.trans (closedBall_subset_closedBall (le_max_left R₀ 1)))
      isClosed_closedBall
  have hch_pos : (0 : ℝ) < (Nat.choose (n + 1) k : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hkN)
  have hh_uc := hcl_comp.uniformContinuousOn_of_continuous hh_cont
  have hb_uc := hcl_comp.uniformContinuousOn_of_continuous hb_cont.continuousOn
  refine UniformContinuousOn.continuousOn ?_
  rw [Metric.uniformContinuousOn_iff]
  intro ε hε
  set c : ℝ := ε / (4 * R_Ω ^ 2)
  have hc_pos : 0 < c := div_pos hε (by positivity)
  set η : ℝ := (2 * c) ^ k * (Nat.choose (n + 1) k : ℝ)
  have hη_pos : 0 < η := mul_pos (pow_pos (by linarith) k) hch_pos
  obtain ⟨δ₁, hδ₁_pos, hδ₁_uc⟩ :=
    Metric.uniformContinuousOn_iff.mp hh_uc (η / 2) (half_pos hη_pos)
  obtain ⟨δ₂, hδ₂_pos, hδ₂_uc⟩ :=
    Metric.uniformContinuousOn_iff.mp hb_uc (ε / 4) (by linarith)
  refine ⟨min δ₁ δ₂, lt_min hδ₁_pos hδ₂_pos, fun x hx y hy hxy => ?_⟩
  have hone_side : ∀ p ∈ closure Ω, ∀ q ∈ closure Ω, dist p q < min δ₁ δ₂ →
      perronSol k Ω h q - (3 / 4 : ℝ) * ε ≤ perronSol k Ω h p := fun p hp q hq hpq => by
    set τ : E := q - p
    have hτ_norm : ‖τ‖ < min δ₁ δ₂ := by
      simpa [τ, dist_eq_norm, norm_sub_rev] using hpq
    have hτ_δ₁ : ‖τ‖ < δ₁ := lt_of_lt_of_le hτ_norm (min_le_left _ _)
    have hτ_δ₂ : ‖τ‖ < δ₂ := lt_of_lt_of_le hτ_norm (min_le_right _ _)
    rw [perronSol_def]
    have hle_sup : sSup {y : ℝ | ∃ w : E → ℝ, IsKHessianSubsol k Ω h w ∧ w q = y} ≤
        perronSol k Ω h p + (3 / 4 : ℝ) * ε := by
      refine csSup_le ⟨b q, b, hbar, rfl⟩ ?_
      rintro _ ⟨w, hw, rfl⟩
      let w_c : E → ℝ := fun z => w z + c * (‖z - τ‖ ^ 2 - R_Ω ^ 2) - ε / 2
      let wT : E → ℝ := fun z => if z + τ ∈ closure Ω then max (b z) (w_c (z + τ)) else b z
      have hquad_bd : ∀ z ∈ closure Ω, -(ε / 4) ≤ c * (‖z‖ ^ 2 - R_Ω ^ 2) ∧
          c * (‖z‖ ^ 2 - R_Ω ^ 2) ≤ 0 := fun z hz => by
        have hnorm : ‖z‖ ≤ R_Ω := by simpa [mem_closedBall, dist_eq_norm] using hΩ_ball hz
        have hsq : ‖z‖ ^ 2 ≤ R_Ω ^ 2 := sq_le_sq' (by linarith [norm_nonneg z]) hnorm
        have hcR : c * R_Ω ^ 2 = ε / 4 := by dsimp only [c]; field_simp [hR_Ω_pos.ne']
        constructor <;> nlinarith [sq_nonneg ‖z‖]
      have hwc_lt_b : ∀ z ∈ closure Ω, z + τ ∈ frontier Ω → w_c (z + τ) < b z :=
        fun z hz hzt_fr => by
          have hwc_le : w_c (z + τ) ≤ -(ε / 2) := by
            dsimp only [w_c]; rw [add_sub_cancel_right]
            linarith [hw.2.1 (z + τ) hzt_fr, (hquad_bd z hz).2]
          have hb_dist : |b z - b (z + τ)| < ε / 4 := by
            rw [← Real.dist_eq]
            exact hδ₂_uc z hz (z + τ) (frontier_subset_closure hzt_fr) (by
              rw [dist_eq_norm, sub_add_cancel_left, norm_neg]; exact hτ_δ₂)
          rw [hb_zero (z + τ) hzt_fr, sub_zero] at hb_dist
          linarith [(abs_lt.mp hb_dist).1]
      have hwT_sub : IsKHessianSubsol k Ω h wT := by
        have hwT_cont : ContinuousOn wT (closure Ω) := by
          let S₁ : Set E := closure Ω ∩ {z : E | z + τ ∈ closure Ω}
          let S₂ : Set E := closure Ω ∩ {z : E | z + τ ∉ Ω}
          have hunion : S₁ ∪ S₂ = closure Ω := by
            ext z; constructor
            · rintro (h | h) <;> exact h.1
            · intro hz; by_cases hmem : z + τ ∈ Ω
              · exact Or.inl ⟨hz, subset_closure hmem⟩
              · exact Or.inr ⟨hz, hmem⟩
          rw [← hunion]
          have hshift : Continuous (fun z : E => z + τ) := continuous_id.add continuous_const
          refine ContinuousOn.union_of_isClosed ?_ ?_
            (isClosed_closure.inter (isClosed_closure.preimage hshift))
            (isClosed_closure.inter (hΩ.isOpen.isClosed_compl.preimage hshift))
          · have hwc_cont : ContinuousOn (fun z => w_c (z + τ)) S₁ := by
              have hq_cont : Continuous (fun z : E => c * (‖z‖ ^ 2 - R_Ω ^ 2) - ε / 2) :=
                (continuous_const.mul ((continuous_norm.pow 2).sub continuous_const)).sub
                  continuous_const
              exact ((hw.1.comp (s := S₁) hshift.continuousOn (fun _ hz => hz.2)).add
                hq_cont.continuousOn).congr fun z _ => by
                  dsimp only [w_c, Function.comp_apply, Pi.add_apply]
                  rw [add_sub_cancel_right]; ring
            exact (hb_cont.continuousOn.sup hwc_cont).congr fun z hz => by
              have hmem : z + τ ∈ closure Ω := hz.2
              dsimp only [wT]; simp only [hmem, ↓reduceIte]
          · refine hb_cont.continuousOn.congr fun z hz => ?_
            dsimp only [wT]
            split_ifs with hcl
            · exact max_eq_left
                (hwc_lt_b z hz.1 (mem_frontier_of_closure_not_mem hΩ.isOpen hcl hz.2)).le
            · rfl
        have hwT_fr : ∀ z ∈ frontier Ω, wT z ≤ 0 := fun z hz => by
          dsimp only [wT]
          split_ifs with hcl
          · refine max_le (by rw [hb_zero z hz]) ?_
            have hw_le := isKHessianSubsol_le_zero hk1 hkN hΩ.isOpen hΩ.isBounded hh_cont hh_nn
              hw (z + τ) hcl
            dsimp only [w_c]; rw [add_sub_cancel_right]
            linarith [(hquad_bd z (frontier_subset_closure hz)).2]
          · rw [hb_zero z hz]
        refine ⟨hwT_cont, hwT_fr, fun x₀ R hR hball z hz => ?_⟩
        let v := ballKHessianSol k x₀ R wT h
        have hv := isBallKHessianSol_ballKHessianSol hk1 hkN hR
          (hwT_cont.mono (hball.trans subset_closure)) (hh_cont.mono (hball.trans subset_closure))
          (fun y hy => hh_nn y (subset_closure (hball hy)))
        have hv_spec := isBallKHessianSol_iff.mp hv
        have hb_le_wT : ∀ y, b y ≤ wT y := fun y => by
          dsimp only [wT]; split_ifs
          · exact le_max_left _ _
          · exact le_rfl
        have hb_le_v : ∀ y ∈ closedBall x₀ R, b y ≤ v y := fun y hy => by
          have hvb := isBallKHessianSol_ballKHessianSol hk1 hkN hR
            (hb_cont.continuousOn.mono (hball.trans subset_closure))
            (hh_cont.mono (hball.trans subset_closure))
            (fun u hu => hh_nn u (subset_closure (hball hu)))
          exact (hbar.2.2 x₀ R hR hball y hy).trans
            (isBallKHessianSol_mono hk1 hkN hR hvb hv (fun _ _ => le_rfl)
              (fun r _ => hb_le_wT r) y hy)
        dsimp only [wT]
        split_ifs with hzt_cl
        · refine max_le (hb_le_v z hz) ?_
          by_cases hzt_Ω : z + τ ∈ Ω
          · by_cases hz_ball : z ∈ ball x₀ R
            · let U' : Set E := ball (x₀ + τ) R ∩ Ω
              have hU'o : IsOpen U' := isOpen_ball.inter hΩ.isOpen
              have hU'b : Bornology.IsBounded U' := isBounded_ball.subset inter_subset_left
              have hclU'_sub : closure U' ⊆ closedBall (x₀ + τ) R ∩ closure Ω :=
                closure_minimal (inter_subset_inter ball_subset_closedBall subset_closure)
                  (isClosed_closedBall.inter isClosed_closure)
              have hsub_clΩ : closure U' ⊆ closure Ω := hclU'_sub.trans inter_subset_right
              have hshift_cl : ∀ s ∈ closure U', s - τ ∈ closedBall x₀ R := fun s hs => by
                have h1 := (hclU'_sub hs).1
                rw [mem_closedBall, dist_eq_norm] at h1 ⊢
                rwa [show s - τ - x₀ = s - (x₀ + τ) by abel]
              have hshift_open : ∀ s ∈ U', s - τ ∈ ball x₀ R := fun s hs => by
                have h1 := hs.1
                rw [mem_ball, dist_eq_norm] at h1 ⊢
                rwa [show s - τ - x₀ = s - (x₀ + τ) by abel]
              have hwc_sub_U' : ∀ y₀ r, 0 < r → closedBall y₀ r ⊆ U' →
                  ∀ s ∈ closedBall y₀ r,
                    w_c s ≤ ballKHessianSol k y₀ r w_c (fun u => h u + η) s :=
                fun y₀ r hr hby s hs => by
                  have hby_Ω : closedBall y₀ r ⊆ Ω := hby.trans inter_subset_right
                  have h2 := ballKHessianSol_add_quad_le hk1 hkN hr (c := 2 * c)
                    (d := -(c * R_Ω ^ 2) - ε / 2) (c₀ := τ) (by linarith)
                    (hw.1.mono (hby_Ω.trans subset_closure))
                    (hh_cont.mono (hby_Ω.trans subset_closure))
                    (fun u hu => hh_nn u (subset_closure (hby_Ω hu))) s hs
                  have hwc_eq : (fun u => w u + ((2 * c / 2) * ‖u - τ‖ ^ 2 +
                      (-(c * R_Ω ^ 2) - ε / 2))) = w_c :=
                    funext fun u => by dsimp only [w_c]; ring
                  rw [hwc_eq] at h2
                  exact (show w_c s ≤ ballKHessianSol k y₀ r w h s +
                    ((2 * c / 2) * ‖s - τ‖ ^ 2 + (-(c * R_Ω ^ 2) - ε / 2)) by
                      dsimp only [w_c]; linarith [hw.2.2 y₀ r hr hby_Ω s hs]).trans h2
              have hwc_cont_U' : ContinuousOn w_c (closure U') :=
                ((hw.1.mono hsub_clΩ).add (quad_contDiff (2 * c)
                  (-(c * R_Ω ^ 2) - ε / 2) τ).continuous.continuousOn).congr
                  fun s _ => by dsimp only [w_c, Pi.add_apply]; ring
              refine le_of_forall_pos_le_add fun α hα => ?_
              set γ : ℝ := min (α / 2) (η / 2)
              have hγ_pos : 0 < γ := lt_min (half_pos hα) (half_pos hη_pos)
              obtain ⟨_, g_γ, v_γ, _, _, _, hvγ_cont, hvγ_c4, hvγ_adm, hvγ_op, _,
                hvγ_close⟩ := hv_spec.2.2 γ hγ_pos
              let φ : E → ℝ := fun s => v_γ (s - τ) + γ
              have hφ_hess : ∀ s ∈ U', euclidHessian φ s = euclidHessian v_γ (s - τ) :=
                fun s hs => by
                  have h1 : φ = fun u => v_γ (-τ + (1 : ℝ) • u) + γ :=
                    funext fun u => by dsimp only [φ]; rw [one_smul, neg_add_eq_sub]
                  rw [h1, euclidHessian_add_const,
                    pv_hessian_comp_aff isOpen_ball
                      (by simpa [neg_add_eq_sub] using hshift_open s hs)
                      (hvγ_c4.of_le (by norm_num))]
                  simp [neg_add_eq_sub]
              have hle_φ : ∀ s ∈ closure U', w_c s ≤ φ s :=
                local_subsol_le_classical hk1 hkN hU'o hU'b
                  ((hh_cont.mono hsub_clΩ).add continuousOn_const)
                  (fun s hs => add_nonneg (hh_nn s (hsub_clΩ hs)) hη_pos.le)
                  hwc_cont_U' hwc_sub_U'
                  (((hvγ_c4.of_le (by norm_num)).comp
                    (contDiff_id.sub contDiff_const).contDiffOn hshift_open).add contDiffOn_const)
                  ((hvγ_cont.comp (continuous_id.sub continuous_const).continuousOn hshift_cl).add
                    continuousOn_const)
                  (fun s hs => by
                    rw [hφ_hess s hs]
                    exact isKAdmissible_of_strict (hvγ_adm (s - τ) (hshift_open s hs)))
                  (fun s hs => by
                    rw [kHessianOp_def, hφ_hess s hs, ← kHessianOp_def,
                      hvγ_op (s - τ) (hshift_open s hs)]
                    have hcl := hvγ_close (s - τ) (ball_subset_closedBall (hshift_open s hs))
                    have hclose := (abs_lt.mp hcl.2.1).2
                    have hdist_h : |h (s - τ) - h s| < η / 2 := by
                      rw [← Real.dist_eq]
                      exact hδ₁_uc (s - τ)
                        (subset_closure (hball (ball_subset_closedBall (hshift_open s hs))))
                        s (subset_closure hs.2) (by
                          rw [dist_eq_norm, sub_sub_cancel_left, norm_neg]; exact hτ_δ₁)
                    change g_γ (s - τ) ^ k ≤ h s + η
                    linarith [(abs_lt.mp hdist_h).2, min_le_right (α / 2) (η / 2)])
                  (fun s hs => by
                    have hs_cl := hclU'_sub (frontier_subset_closure hs)
                    have hs_not := not_mem_of_mem_frontier_open hU'o hs
                    have hs_shift := hshift_cl s (frontier_subset_closure hs)
                    have hvγ_gt : v (s - τ) < φ s := by
                      have hclose := (abs_lt.mp (hvγ_close (s - τ) hs_shift).2.2).1
                      dsimp only [φ]; linarith
                    by_cases hs_ball : s ∈ ball (x₀ + τ) R
                    · have hs_fr := mem_frontier_of_closure_not_mem hΩ.isOpen hs_cl.2
                        (fun h => hs_not ⟨hs_ball, h⟩)
                      have hlt_b : w_c s < b (s - τ) := by
                        simpa [sub_add_cancel] using
                          hwc_lt_b (s - τ) (subset_closure (hball hs_shift))
                            (by simpa [sub_add_cancel] using hs_fr)
                      exact hlt_b.le.trans ((hb_le_v (s - τ) hs_shift).trans hvγ_gt.le)
                    · have hs_sph : s - τ ∈ sphere x₀ R := by
                        rw [← closedBall_sdiff_ball]
                        refine ⟨hs_shift, fun h => hs_ball ?_⟩
                        rw [mem_ball, dist_eq_norm] at h ⊢
                        rwa [show s - (x₀ + τ) = s - τ - x₀ by abel]
                      have hwc_le_wT : w_c s ≤ wT (s - τ) := by
                        dsimp only [wT]; rw [sub_add_cancel]; simp only [hs_cl.2, ↓reduceIte]
                        exact le_max_right _ _
                      exact hwc_le_wT.trans ((hv_spec.2.1 (s - τ) hs_sph) ▸ hvγ_gt.le))
              have hle_z := hle_φ (z + τ) (subset_closure ⟨by
                rw [mem_ball, dist_eq_norm] at hz_ball ⊢
                rwa [show z + τ - (x₀ + τ) = z - x₀ by abel], hzt_Ω⟩)
              have hvγ_z := (abs_lt.mp (hvγ_close z hz).2.2).2
              dsimp only [φ] at hle_z; rw [add_sub_cancel_right] at hle_z
              linarith [min_le_left (α / 2) (η / 2)]
            · rw [hv_spec.2.1 z (by rw [← closedBall_sdiff_ball]; exact ⟨hz, hz_ball⟩)]
              dsimp only [wT]; simp only [hzt_cl, ↓reduceIte]; exact le_max_right _ _
          · exact (hwc_lt_b z (subset_closure (hball hz))
              (mem_frontier_of_closure_not_mem hΩ.isOpen hzt_cl hzt_Ω)).le.trans (hb_le_v z hz)
        · exact hb_le_v z hz
      have hle_p := le_perronSol_of_isKHessianSubsol hk1 hkN hΩ.isOpen hΩ.isBounded hh_cont hh_nn
        hwT_sub hp
      have hwp : w q - (3 / 4 : ℝ) * ε ≤ wT p := by
        dsimp only [wT]
        have hptau : p + τ = q := by dsimp only [τ]; abel
        rw [hptau]; simp only [hq, ↓reduceIte]
        refine le_trans ?_ (le_max_right _ _)
        dsimp only [w_c]
        rw [show q - τ = p by dsimp only [τ]; abel]
        linarith [(hquad_bd p hp).1]
      linarith
    linarith
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith [hone_side x hx y hy hxy, hone_side y hy x hx (by rwa [dist_comm])]

/-- The global Perron envelope is itself a Perron subsolution. -/
theorem isKHessianSubsol_perronSol {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ n + 1)
    {Ω : Set E} (hΩ : IsUniformlyKMinusOneConvexDomain k Ω) {h : E → ℝ}
    (hh_cont : ContinuousOn h (closure Ω)) (hh_nn : ∀ x ∈ closure Ω, 0 ≤ h x) :
    IsKHessianSubsol k Ω h (perronSol k Ω h) := by
  have hW_cont := continuousOn_perronSol hk1 hkN hΩ hh_cont hh_nn
  obtain ⟨W₀, Ψ, hW₀_open, hW₀_sub, hΨ_c2, _, hΨ_zero, hΨ_adm⟩ :=
    exists_strict_kSubharmonic_defining hk1 hkN hΩ
  obtain ⟨A₀, _, hbar⟩ :=
    exists_perron_barrier hk1 hkN hΩ hW₀_open hW₀_sub hΨ_c2 hΨ_zero hΨ_adm hh_cont hh_nn
  refine ⟨hW_cont, fun x hx => (perronSol_eq_zero_frontier hk1 hkN hΩ hh_cont hh_nn hx).le,
    fun x₀ R hR hball x hx => ?_⟩
  have hvW := isBallKHessianSol_ballKHessianSol hk1 hkN hR
    (hW_cont.mono (hball.trans subset_closure)) (hh_cont.mono (hball.trans subset_closure))
    (fun y hy => hh_nn y (subset_closure (hball hy)))
  rw [perronSol_def]
  refine csSup_le ⟨A₀ * Ψ x, fun y => A₀ * Ψ y, hbar, rfl⟩ ?_
  rintro _ ⟨w, hw, rfl⟩
  have hvw := isBallKHessianSol_ballKHessianSol hk1 hkN hR
    (hw.1.mono (hball.trans subset_closure)) (hh_cont.mono (hball.trans subset_closure))
    (fun y hy => hh_nn y (subset_closure (hball hy)))
  exact (hw.2.2 x₀ R hR hball x hx).trans
    (isBallKHessianSol_mono hk1 hkN hR hvw hvW (fun _ _ => le_rfl)
      (fun q hq => le_perronSol_of_isKHessianSubsol hk1 hkN hΩ.isOpen hΩ.isBounded
        hh_cont hh_nn hw (subset_closure (hball (sphere_subset_closedBall hq)))) x hx)

/-- `perronSol k Ω h` solves the ball Dirichlet problem `IsBallKHessianSol k x₀ R W h W` on
every closed ball `closedBall x₀ R ⊆ Ω`. -/
theorem isBallKHessianSol_perronSol {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ n + 1)
    {Ω : Set E} (hΩ : IsUniformlyKMinusOneConvexDomain k Ω) {h : E → ℝ}
    (hh_cont : ContinuousOn h (closure Ω)) (hh_nn : ∀ x ∈ closure Ω, 0 ≤ h x)
    {x₀ : E} {R : ℝ} (hR : 0 < R) (hball : closedBall x₀ R ⊆ Ω) :
    IsBallKHessianSol k x₀ R (perronSol k Ω h) h (perronSol k Ω h) := by
  have hW_sub := isKHessianSubsol_perronSol hk1 hkN hΩ hh_cont hh_nn
  obtain ⟨wL, hwL_sub, hwL_eq⟩ :=
    exists_ballLift_isKHessianSubsol hk1 hkN hΩ.isOpen hh_cont hh_nn hW_sub hR hball
  have hv := isBallKHessianSol_ballKHessianSol hk1 hkN hR
    (hW_sub.1.mono (hball.trans subset_closure)) (hh_cont.mono (hball.trans subset_closure))
    (fun y hy => hh_nn y (subset_closure (hball hy)))
  have heq : ∀ x ∈ closedBall x₀ R,
      perronSol k Ω h x = ballKHessianSol k x₀ R (perronSol k Ω h) h x := fun x hx =>
    le_antisymm (hW_sub.2.2 x₀ R hR hball x hx)
      (hwL_eq x hx ▸ le_perronSol_of_isKHessianSubsol hk1 hkN hΩ.isOpen hΩ.isBounded
        hh_cont hh_nn hwL_sub (subset_closure (hball hx)))
  refine isBallKHessianSol_iff.mpr ⟨hW_sub.1.mono (hball.trans subset_closure), fun _ _ => rfl,
    fun ε hε => ?_⟩
  obtain ⟨φ', g', w, hφ', hg', hg'_pos, hw_cont, hw_c4, hw_adm, hw_op, hw_bdry, hw_close⟩ :=
    (isBallKHessianSol_iff.mp hv).2.2 ε hε
  exact ⟨φ', g', w, hφ', hg', hg'_pos, hw_cont, hw_c4, hw_adm, hw_op, hw_bdry,
    fun x hx => let hc := hw_close x hx; ⟨hc.1, hc.2.1, by rw [heq x hx]; exact hc.2.2⟩⟩

/-- `perronSol k Ω h` belongs to `PhiKSubharmonic k Ω`. -/
theorem perronSol_mem_phiKSubharmonic {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ n + 1)
    {Ω : Set E} (hΩ : IsUniformlyKMinusOneConvexDomain k Ω) {h : E → ℝ}
    (hh_cont : ContinuousOn h (closure Ω)) (hh_nn : ∀ x ∈ closure Ω, 0 ≤ h x) :
    (fun x => (perronSol k Ω h x : EReal)) ∈ PhiKSubharmonic k Ω := by
  refine (mem_phiKSubharmonic_iff _).mpr
    ⟨?_, let ⟨x, hx⟩ := hΩ.nonempty; ⟨x, hx, EReal.coe_ne_bot _⟩⟩
  refine isKSubharmonicOn_of_open_cover hk1 hkN fun x hx => ?_
  obtain ⟨R₁, hR₁_pos, hR₁_sub⟩ := Metric.isOpen_iff.mp hΩ.isOpen x hx
  have hball : closedBall x (R₁ / 2) ⊆ Ω :=
    (closedBall_subset_ball (half_lt_self hR₁_pos)).trans hR₁_sub
  exact ⟨ball x (R₁ / 2), isOpen_ball, mem_ball_self (half_pos hR₁_pos),
    ball_subset_closedBall.trans hball,
    isKSubharmonicOn_of_isBallKHessianSol hk1 hkN
      (isBallKHessianSol_perronSol hk1 hkN hΩ hh_cont hh_nn (half_pos hR₁_pos) hball)⟩

/-- `-perronSol k Ω h` is continuous up to `frontier Ω` and vanishes there. -/
theorem continuousNearBoundaryZero_neg_perronSol {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ n + 1)
    {Ω : Set E} (hΩ : IsUniformlyKMinusOneConvexDomain k Ω) {h : E → ℝ}
    (hh_cont : ContinuousOn h (closure Ω)) (hh_nn : ∀ x ∈ closure Ω, 0 ≤ h x) :
    ContinuousNearBoundaryZero Ω (-(fun x => (perronSol k Ω h x : EReal))) := by
  rw [continuousNearBoundaryZero_iff]
  refine ⟨univ, isOpen_univ, subset_univ _, fun x _ => ⟨?_, ?_⟩, ?_, fun x hx => ?_⟩
  · change -(perronSol k Ω h x : EReal) ≠ ⊥; rw [← EReal.coe_neg]; exact EReal.coe_ne_bot _
  · change -(perronSol k Ω h x : EReal) ≠ ⊤; rw [← EReal.coe_neg]; exact EReal.coe_ne_top _
  · rw [univ_inter]
    exact ((EReal.continuous_coe_iff.mpr continuous_id).comp_continuousOn
      (continuousOn_perronSol hk1 hkN hΩ hh_cont hh_nn).neg).congr
      fun x _ => (EReal.coe_neg _).symm
  · change -(perronSol k Ω h x : EReal) = 0
    rw [perronSol_eq_zero_frontier hk1 hkN hΩ hh_cont hh_nn hx, EReal.coe_zero, neg_zero]

/-- Upper comparison: any classical `C²` `k`-admissible supersolution `φ` with `F_k[φ] ≤ h` in
`Ω` and `0 ≤ φ` on `frontier Ω` dominates `perronSol k Ω h` on `closure Ω`. -/
theorem perronSol_le_classical {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ n + 1)
    {Ω : Set E} (hΩ : IsUniformlyKMinusOneConvexDomain k Ω) {h φ : E → ℝ}
    (hh_cont : ContinuousOn h (closure Ω)) (hh_nn : ∀ x ∈ closure Ω, 0 ≤ h x)
    (hφ_c2 : ContDiffOn ℝ 2 φ Ω) (hφ_cont : ContinuousOn φ (closure Ω))
    (hφ_adm : ∀ x ∈ Ω, IsKAdmissibleMatrix k (euclidHessian φ x))
    (hφ_op : ∀ x ∈ Ω, kHessianOp k φ x ≤ h x)
    (hφ_fr : ∀ x ∈ frontier Ω, 0 ≤ φ x) :
    ∀ x ∈ closure Ω, perronSol k Ω h x ≤ φ x := by
  have hW_sub := isKHessianSubsol_perronSol hk1 hkN hΩ hh_cont hh_nn
  exact local_subsol_le_classical hk1 hkN hΩ.isOpen hΩ.isBounded hh_cont hh_nn hW_sub.1 hW_sub.2.2
    hφ_c2 hφ_cont hφ_adm hφ_op (fun x hx => (hW_sub.2.1 x hx).trans (hφ_fr x hx))

/-- Lower comparison: any classical `C²` `k`-admissible subsolution `b` with `h ≤ F_k[b]` in `Ω`
and `b ≤ 0` on `frontier Ω` lies below `perronSol k Ω h` on `closure Ω`. -/
theorem classical_le_perronSol {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ n + 1)
    {Ω : Set E} (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) {h b : E → ℝ}
    (hh_cont : ContinuousOn h (closure Ω)) (hh_nn : ∀ x ∈ closure Ω, 0 ≤ h x)
    (hb_c2 : ContDiffOn ℝ 2 b Ω) (hb_cont : ContinuousOn b (closure Ω))
    (hb_adm : ∀ x ∈ Ω, IsKAdmissibleMatrix k (euclidHessian b x))
    (hb_op : ∀ x ∈ Ω, h x ≤ kHessianOp k b x)
    (hb_fr : ∀ x ∈ frontier Ω, b x ≤ 0) :
    ∀ x ∈ closure Ω, b x ≤ perronSol k Ω h x := fun _ hx =>
  le_perronSol_of_isKHessianSubsol hk1 hkN hΩo hΩb hh_cont hh_nn
    (isKHessianSubsol_of_classical hk1 hkN hh_cont hh_nn hb_c2 hb_cont hb_adm hb_op hb_fr) hx

/-! ### 4. Countable Open-Ball Patching and Trudinger–Wang Measure Identification -/

/-- Two measures on `E` whose restrictions agree on every half-ball `ball x₀ (R / 2)` with
`closedBall x₀ R ⊆ Ω` have identical restrictions to the open set `Ω`. -/
theorem measure_restrict_eq_of_ball_restrict_eq {Ω : Set E} (hΩ : IsOpen Ω)
    {μ₁ μ₂ : Measure E}
    (hlocal : ∀ x₀ : E, ∀ R : ℝ, 0 < R → closedBall x₀ R ⊆ Ω →
      μ₁.restrict (ball x₀ (R / 2)) = μ₂.restrict (ball x₀ (R / 2))) :
    μ₁.restrict Ω = μ₂.restrict Ω := by
  let ℱ : Set (Set E) :=
    {U | ∃ (x₀ : E) (R : ℝ), 0 < R ∧ closedBall x₀ R ⊆ Ω ∧ U = ball x₀ (R / 2)}
  have hℱ_open : ∀ U ∈ ℱ, IsOpen U := by rintro _ ⟨_, _, _, _, rfl⟩; exact isOpen_ball
  have hℱ_union : ⋃₀ ℱ = Ω := by
    ext x; constructor
    · rintro ⟨U, ⟨x₀, R, _, hball, rfl⟩, hx⟩
      exact hball (closedBall_subset_closedBall (by linarith) (ball_subset_closedBall hx))
    · intro hx
      obtain ⟨R₁, hR₁_pos, hR₁_sub⟩ := Metric.isOpen_iff.mp hΩ x hx
      exact ⟨ball x ((R₁ / 2) / 2),
        ⟨x, R₁ / 2, half_pos hR₁_pos,
          (closedBall_subset_ball (half_lt_self hR₁_pos)).trans hR₁_sub, rfl⟩,
        mem_ball_self (half_pos (half_pos hR₁_pos))⟩
  obtain ⟨𝒢, h𝒢_cnt, h𝒢_sub, h𝒢_union⟩ :=
    TopologicalSpace.isOpen_sUnion_countable ℱ hℱ_open
  rw [hℱ_union] at h𝒢_union
  rcases 𝒢.eq_empty_or_nonempty with h𝒢_emp | h𝒢_ne
  · have hΩ_emp : Ω = ∅ := by rw [← h𝒢_union, h𝒢_emp, sUnion_empty]
    rw [hΩ_emp, Measure.restrict_empty, Measure.restrict_empty]
  · obtain ⟨B, hB_range⟩ := h𝒢_cnt.exists_eq_range h𝒢_ne
    have hB_open : ∀ i : ℕ, IsOpen (B i) := fun i =>
      hℱ_open (B i) (h𝒢_sub (hB_range ▸ mem_range_self i))
    have hB_eq : ∀ i : ℕ, μ₁.restrict (B i) = μ₂.restrict (B i) := fun i => by
      obtain ⟨x₀, R, hR, hball, hU⟩ := h𝒢_sub (hB_range ▸ mem_range_self i)
      rw [hU]; exact hlocal x₀ R hR hball
    have hB_union : ⋃ i : ℕ, B i = Ω := by rw [← sUnion_range, ← hB_range, h𝒢_union]
    let D : ℕ → Set E := fun i => B i \ ⋃ j < i, B j
    have hD_meas : ∀ i : ℕ, MeasurableSet (D i) := fun i =>
      (hB_open i).measurableSet.diff
        (MeasurableSet.biUnion (to_countable _) fun j _ => (hB_open j).measurableSet)
    have hD_disj : Pairwise (Function.onFun Disjoint D) := fun i j hij => by
      rw [Function.onFun, Set.disjoint_left]
      intro x hxi hxj
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · exact hxj.2 (mem_iUnion₂.mpr ⟨i, hlt, hxi.1⟩)
      · exact hxi.2 (mem_iUnion₂.mpr ⟨j, hgt, hxj.1⟩)
    have hD_union : ⋃ i : ℕ, D i = Ω := by
      rw [← hB_union]; ext x; constructor
      · rintro ⟨_, ⟨i, rfl⟩, hx⟩; exact mem_iUnion.mpr ⟨i, hx.1⟩
      · intro hx; classical
        have hex : ∃ i : ℕ, x ∈ B i := mem_iUnion.mp hx
        refine mem_iUnion.mpr ⟨Nat.find hex, Nat.find_spec hex, ?_⟩
        simp only [mem_iUnion, not_exists]
        exact fun j hji => Nat.find_min hex hji
    refine Measure.ext fun s hs => ?_
    rw [Measure.restrict_apply hs, Measure.restrict_apply hs, ← hD_union, inter_iUnion]
    have hdisj_s : Pairwise (Function.onFun Disjoint fun i => s ∩ D i) := fun i j hij =>
      (hD_disj hij).mono inter_subset_right inter_subset_right
    rw [measure_iUnion hdisj_s (fun i => hs.inter (hD_meas i)),
      measure_iUnion hdisj_s (fun i => hs.inter (hD_meas i))]
    refine tsum_congr fun i => ?_
    have hsub_Bi : s ∩ D i ⊆ B i := inter_subset_right.trans sdiff_subset
    have h1 : μ₁ (s ∩ D i) = (μ₁.restrict (B i)) (s ∩ D i) := by
      rw [Measure.restrict_apply (hs.inter (hD_meas i)), inter_eq_left.mpr hsub_Bi]
    have h2 : μ₂ (s ∩ D i) = (μ₂.restrict (B i)) (s ∩ D i) := by
      rw [Measure.restrict_apply (hs.inter (hD_meas i)), inter_eq_left.mpr hsub_Bi]
    rw [h1, h2, hB_eq i]

/-- Trudinger–Wang measure identification for `perronSol k Ω h`:
`(μOp (perronSol k Ω h)).restrict Ω = (volume.withDensity (ENNReal.ofReal ∘ h)).restrict Ω`.
-/
theorem IsTrudingerWangMeasureOp.restrict_perronSol_eq {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ n + 1)
    {Ω : Set E} (hΩ : IsUniformlyKMinusOneConvexDomain k Ω)
    {μOp : (E → EReal) → Measure E} (hTW : IsTrudingerWangMeasureOp k Ω μOp)
    {h : E → ℝ} (hh_cont : ContinuousOn h (closure Ω))
    (hh_nn : ∀ x ∈ closure Ω, 0 ≤ h x) :
    (μOp (fun x => (perronSol k Ω h x : EReal))).restrict Ω =
      (volume.withDensity fun x => ENNReal.ofReal (h x)).restrict Ω := by
  classical
  let W : E → ℝ := perronSol k Ω h
  have hW_cont := continuousOn_perronSol hk1 hkN hΩ hh_cont hh_nn
  have hW_phi := perronSol_mem_phiKSubharmonic hk1 hkN hΩ hh_cont hh_nn
  have hW_sub : IsKSubharmonicOn k Ω (fun x => (W x : EReal)) :=
    ((mem_phiKSubharmonic_iff _).mp hW_phi).1
  have hW_nonpos : ∀ x ∈ closure Ω, W x ≤ 0 := fun _ hx =>
    perronSol_nonpos hk1 hkN hΩ hh_cont hh_nn hx
  obtain ⟨W₀, Ψ, hW₀_open, hW₀_sub, hΨ_c2, hΨ_neg, hΨ_zero, hΨ_adm⟩ :=
    exists_strict_kSubharmonic_defining hk1 hkN hΩ
  obtain ⟨A₀, hA₀_pos, hbar⟩ :=
    exists_perron_barrier hk1 hkN hΩ hW₀_open hW₀_sub hΨ_c2 hΨ_zero hΨ_adm hh_cont hh_nn
  have hbar_le_W : ∀ y ∈ closure Ω, A₀ * Ψ y ≤ W y := fun _ hy =>
    le_perronSol_of_isKHessianSubsol hk1 hkN hΩ.isOpen hΩ.isBounded hh_cont hh_nn hbar hy
  have hΨ_nonpos_cl : ∀ y ∈ closure Ω, Ψ y ≤ 0 := fun y hy => by
    by_cases hyΩ : y ∈ Ω
    · exact (hΨ_neg y hyΩ).le
    · exact (hΨ_zero y (mem_frontier_of_closure_not_mem hΩ.isOpen hy hyΩ)).le
  refine measure_restrict_eq_of_ball_restrict_eq hΩ.isOpen fun x₀ R hR hball => ?_
  have hW_ball := isBallKHessianSol_perronSol hk1 hkN hΩ hh_cont hh_nn hR hball
  obtain ⟨M_W0, hM_W0⟩ := (isCompact_closedBall x₀ R).exists_bound_of_continuousOn
    (hW_cont.mono (hball.trans subset_closure))
  set M_W : ℝ := max M_W0 0
  have hW_ge : ∀ y ∈ closedBall x₀ R, -M_W ≤ W y := fun y hy => by
    have habs : |W y| ≤ M_W0 := by simpa [Real.norm_eq_abs] using hM_W0 y hy
    linarith [(abs_le.mp habs).1, le_max_left M_W0 0]
  obtain ⟨c₀, hc₀_pos, hc₀_le⟩ :=
    exists_sublevel_le_of_compact (isCompact_closedBall x₀ R) hball hΨ_c2.continuous hΨ_neg
  set B : ℝ := max A₀ ((M_W + 2) / c₀)
  have hB_pos : 0 < B := lt_of_lt_of_le hA₀_pos (le_max_left _ _)
  have hB_le_W : ∀ y ∈ closure Ω, B * Ψ y ≤ W y := fun y hy =>
    (mul_le_mul_of_nonpos_right (le_max_left _ _) (hΨ_nonpos_cl y hy)).trans (hbar_le_W y hy)
  have hB_ball : ∀ y ∈ closedBall x₀ R, B * Ψ y ≤ -(M_W + 2) := fun y hy =>
    calc B * Ψ y ≤ B * (-c₀) := mul_le_mul_of_nonneg_left (hc₀_le y hy) hB_pos.le
      _ = -(B * c₀) := by ring
      _ ≤ -((M_W + 2) / c₀ * c₀) :=
          neg_le_neg (mul_le_mul_of_nonneg_right (le_max_right _ _) hc₀_pos.le)
      _ = -(M_W + 2) := by rw [div_mul_cancel₀ _ hc₀_pos.ne']
  obtain ⟨R_Ω0, hR_Ω0⟩ := hΩ.isBounded.subset_closedBall x₀
  set R_Ω : ℝ := max R_Ω0 R
  have hR_le_RΩ : R ≤ R_Ω := le_max_right R_Ω0 R
  have hclΩ_sub : closure Ω ⊆ closedBall x₀ R_Ω :=
    closure_minimal (hR_Ω0.trans (closedBall_subset_closedBall (le_max_left R_Ω0 R)))
      isClosed_closedBall
  let εSeq : ℕ → ℝ := fun m =>
    min (1 / (4 * ((m : ℝ) + 1))) (5 * R ^ 2 / (128 * R_Ω ^ 2 + 1))
  have hε_pos : ∀ m : ℕ, 0 < εSeq m := fun m => lt_min (by positivity) (by positivity)
  have hε_tendsto : Tendsto εSeq atTop (𝓝 0) :=
    squeeze_zero (fun m => (hε_pos m).le) (fun m => min_le_left _ _) <| by
      have h1 : Tendsto (fun m : ℕ => ((m : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat.congr fun m => by simp [one_div]
      simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using h1.const_mul (1 / 4 : ℝ)
  have hε_lt_half : ∀ m : ℕ, εSeq m < 1 / 2 := fun m => by
    have h1 : εSeq m ≤ 1 / (4 * ((m : ℝ) + 1)) := min_le_left _ _
    have h3 : 1 / (4 * ((m : ℝ) + 1)) ≤ 1 / 4 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith [Nat.cast_nonneg (α := ℝ) m]
    linarith
  let cSeq : ℕ → ℝ := fun m => 64 * εSeq m / (5 * R ^ 2)
  have hc_pos : ∀ m : ℕ, 0 < cSeq m := fun m => by dsimp only [cSeq]; positivity
  let CSeq : ℕ → ℝ := fun m => (cSeq m / 2) * R_Ω ^ 2
  have hC_lt_half : ∀ m : ℕ, CSeq m < 1 / 2 := fun m => by
    rw [show CSeq m = (32 * R_Ω ^ 2 / (5 * R ^ 2)) * εSeq m by dsimp only [CSeq, cSeq]; ring]
    calc (32 * R_Ω ^ 2 / (5 * R ^ 2)) * εSeq m
        ≤ (32 * R_Ω ^ 2 / (5 * R ^ 2)) * (5 * R ^ 2 / (128 * R_Ω ^ 2 + 1)) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
      _ = 32 * R_Ω ^ 2 / (128 * R_Ω ^ 2 + 1) := by field_simp [hR.ne']
      _ < 1 / 2 := by rw [div_lt_iff₀ (by positivity)]; nlinarith
  have hε_lt_C : ∀ m : ℕ, εSeq m < CSeq m := fun m => by
    have hsq : R ^ 2 ≤ R_Ω ^ 2 := sq_le_sq' (by linarith) hR_le_RΩ
    have h1 : CSeq m = (32 / 5 : ℝ) * (R_Ω ^ 2 / R ^ 2) * εSeq m := by
      dsimp only [CSeq, cSeq]; field_simp [hR.ne']; ring
    have h2 : 1 ≤ R_Ω ^ 2 / R ^ 2 := (one_le_div (sq_pos_of_pos hR)).mpr hsq
    rw [h1]; nlinarith [hε_pos m]
  have hC_tendsto : Tendsto CSeq atTop (𝓝 0) := by
    rw [show CSeq = fun m => (32 * R_Ω ^ 2 / (5 * R ^ 2)) * εSeq m from
      funext fun m => by dsimp only [CSeq, cSeq]; ring]
    simpa using hε_tendsto.const_mul (32 * R_Ω ^ 2 / (5 * R ^ 2))
  have hex_w : ∀ m : ℕ, ∃ (g' w : E → ℝ),
      ContDiff ℝ 3 g' ∧ (∀ x ∈ closedBall x₀ R, 0 < g' x) ∧
      ContinuousOn w (closedBall x₀ R) ∧ ContDiffOn ℝ 4 w (ball x₀ R) ∧
      (∀ x ∈ ball x₀ R, IsStrictKAdmPV k (euclidHessian w x)) ∧
      (∀ x ∈ ball x₀ R, kHessianOp k w x = (g' x) ^ k) ∧
      (∀ x ∈ closedBall x₀ R,
        |(g' x) ^ k - h x| < εSeq m ∧ |w x - W x| < εSeq m) := fun m => by
    obtain ⟨_, g', w, _, hg', hg'_pos, hw_cont, hw_c4, hw_adm, hw_op, _, hw_close⟩ :=
      (isBallKHessianSol_iff.mp hW_ball).2.2 (εSeq m) (hε_pos m)
    exact ⟨g', w, hg', hg'_pos, hw_cont, hw_c4, hw_adm, hw_op,
      fun x hx => ⟨(hw_close x hx).2.1, (hw_close x hx).2.2⟩⟩
  choose gSeq wSeq hg_c3 hg_pos hw_cont hw_c4 hw_adm hw_op hw_close using hex_w
  set r₁ : ℝ := (3 / 4 : ℝ) * R
  set r₂ : ℝ := (7 / 8 : ℝ) * R
  let qSeq : ℕ → E → ℝ := fun m y => (cSeq m / 2) * (‖y - x₀‖ ^ 2 - r₁ ^ 2)
  let Wtilde : ℕ → E → ℝ := fun m y => W y + qSeq m y - CSeq m
  let wtilde : ℕ → E → ℝ := fun m y => wSeq m y - CSeq m
  let VSeq : ℕ → E → ℝ := fun m y =>
    if y ∈ closedBall x₀ R then max (Wtilde m y) (wtilde m y) else Wtilde m y
  let USeq : ℕ → E → ℝ := fun m y => max (VSeq m y) (B * Ψ y)
  have hq_sub_C_nonpos : ∀ m, ∀ y ∈ closure Ω, qSeq m y - CSeq m ≤ 0 := fun m y hy => by
    have hnorm : ‖y - x₀‖ ≤ R_Ω := by
      simpa [mem_closedBall, dist_eq_norm] using hclΩ_sub hy
    have hsq : ‖y - x₀‖ ^ 2 ≤ R_Ω ^ 2 :=
      sq_le_sq' (by linarith [norm_nonneg (y - x₀)]) hnorm
    dsimp only [qSeq, CSeq]; nlinarith [hc_pos m, sq_nonneg r₁]
  have hV_nonpos : ∀ m, ∀ y ∈ closure Ω, VSeq m y ≤ 0 := fun m y hy => by
    dsimp only [VSeq]; split_ifs with hyb
    · refine max_le (by dsimp only [Wtilde]; linarith [hW_nonpos y hy, hq_sub_C_nonpos m y hy]) ?_
      dsimp only [wtilde]; linarith [(abs_lt.mp (hw_close m y hyb).2).2, hW_nonpos y hy, hε_lt_C m]
    · dsimp only [Wtilde]; linarith [hW_nonpos y hy, hq_sub_C_nonpos m y hy]
  have hV_eq_Wtilde_ann : ∀ m, ∀ y ∈ closedBall x₀ R, r₂ ≤ ‖y - x₀‖ →
      VSeq m y = Wtilde m y := fun m y hy hnorm => by
    dsimp only [VSeq]; simp only [hy, ↓reduceIte]; refine max_eq_left ?_
    have hsq : r₂ ^ 2 ≤ ‖y - x₀‖ ^ 2 :=
      sq_le_sq' (by dsimp only [r₂]; linarith [norm_nonneg (y - x₀)]) hnorm
    have hq_ge : (13 / 10 : ℝ) * εSeq m ≤ qSeq m y := by
      dsimp only [qSeq, cSeq, r₁, r₂]
      have h1 : (7 / 8 * R) ^ 2 - (3 / 4 * R) ^ 2 = (13 / 64 : ℝ) * R ^ 2 := by ring
      have h2 : 64 * εSeq m / (5 * R ^ 2) / 2 * ((13 / 64 : ℝ) * R ^ 2) =
          (13 / 10 : ℝ) * εSeq m := by field_simp [hR.ne']; ring
      have h3 : (64 * εSeq m / (5 * R ^ 2) / 2) * ((7 / 8 * R) ^ 2 - (3 / 4 * R) ^ 2) ≤
          (64 * εSeq m / (5 * R ^ 2) / 2) * (‖y - x₀‖ ^ 2 - (3 / 4 * R) ^ 2) :=
        mul_le_mul_of_nonneg_left (by dsimp only [r₂] at hsq; linarith) (by positivity)
      rwa [h1, h2] at h3
    dsimp only [Wtilde, wtilde]; linarith [(abs_lt.mp (hw_close m y hy).2).2, hε_pos m]
  have hU_eq_wtilde_half : ∀ m, ∀ y ∈ ball x₀ (R / 2),
      USeq m y = wtilde m y := fun m y hy => by
    have hnorm : ‖y - x₀‖ < R / 2 := by simpa [mem_ball, dist_eq_norm] using hy
    have hy_cl : y ∈ closedBall x₀ R :=
      ball_subset_closedBall (ball_subset_ball (half_lt_self hR).le hy)
    have hsq : ‖y - x₀‖ ^ 2 < (R / 2) ^ 2 :=
      sq_lt_sq' (by linarith [norm_nonneg (y - x₀)]) hnorm
    have hq_lt : qSeq m y < -2 * εSeq m := by
      dsimp only [qSeq, cSeq, r₁]
      have h1 : (R / 2) ^ 2 - (3 / 4 * R) ^ 2 = -(5 / 16 : ℝ) * R ^ 2 := by ring
      have h2 : 64 * εSeq m / (5 * R ^ 2) / 2 * (-(5 / 16 : ℝ) * R ^ 2) = -2 * εSeq m := by
        field_simp [hR.ne']; ring
      have h3 : (64 * εSeq m / (5 * R ^ 2) / 2) * (‖y - x₀‖ ^ 2 - (3 / 4 * R) ^ 2) <
          (64 * εSeq m / (5 * R ^ 2) / 2) * ((R / 2) ^ 2 - (3 / 4 * R) ^ 2) :=
        mul_lt_mul_of_pos_left (by linarith) (by positivity)
      rwa [h1, h2] at h3
    have hV_eq : VSeq m y = wtilde m y := by
      dsimp only [VSeq]; simp only [hy_cl, ↓reduceIte]
      exact max_eq_right (by
        dsimp only [Wtilde, wtilde]
        linarith [hq_lt, hε_pos m, (abs_lt.mp (hw_close m y hy_cl).2).1])
    dsimp only [USeq]; rw [hV_eq]; refine max_eq_left ?_
    dsimp only [wtilde]; linarith [hB_ball y hy_cl, hW_ge y hy_cl, hε_lt_half m, hC_lt_half m,
      (abs_lt.mp (hw_close m y hy_cl).2).1]
  have hU_cont : ∀ m, ContinuousOn (USeq m) (closure Ω) := fun m => by
    have hWt_cont : ContinuousOn (Wtilde m) (closure Ω) :=
      (hW_cont.add (continuous_const.mul
        (((continuous_id.sub continuous_const).norm.pow 2).sub continuous_const)).continuousOn).sub
        continuousOn_const
    have hV_cont : ContinuousOn (VSeq m) (closure Ω) := by
      have hunion : closedBall x₀ r₂ ∪ (closure Ω \ ball x₀ r₂) = closure Ω := by
        ext y; constructor
        · rintro (h | h)
          · exact subset_closure
              (hball (closedBall_subset_closedBall (by dsimp only [r₂]; linarith) h))
          · exact h.1
        · intro hy; by_cases hb : y ∈ ball x₀ r₂
          · exact Or.inl (ball_subset_closedBall hb)
          · exact Or.inr ⟨hy, hb⟩
      rw [← hunion]
      refine ContinuousOn.union_of_isClosed ?_ ?_ isClosed_closedBall
        (isClosed_closure.sdiff isOpen_ball)
      · have hr2_sub : closedBall x₀ r₂ ⊆ closedBall x₀ R :=
          closedBall_subset_closedBall (by dsimp only [r₂]; linarith)
        exact ((hWt_cont.mono (hr2_sub.trans (hball.trans subset_closure))).sup
          ((hw_cont m).mono hr2_sub |>.sub continuousOn_const)).congr fun y hy => by
            dsimp only [VSeq]; simp only [hr2_sub hy, ↓reduceIte]; rfl
      · refine (hWt_cont.mono sdiff_subset).congr fun y hy => ?_
        by_cases hyR : y ∈ closedBall x₀ R
        · exact hV_eq_Wtilde_ann m y hyR (by simpa [mem_ball, dist_eq_norm, not_lt] using hy.2)
        · dsimp only [VSeq]; simp only [hyR, ↓reduceIte]
    exact hV_cont.sup (continuous_const.mul hΨ_c2.continuous).continuousOn
  have hU_nonpos : ∀ m, ∀ y ∈ Ω, USeq m y ≤ 0 := fun m y hy =>
    max_le (hV_nonpos m y (subset_closure hy))
      (mul_nonpos_of_nonneg_of_nonpos hB_pos.le (hΨ_neg y hy).le)
  have hU_fr : ∀ m, ∀ y ∈ frontier Ω, USeq m y = 0 := fun m y hy => by
    dsimp only [USeq]; rw [hΨ_zero y hy, mul_zero]
    exact max_eq_right (hV_nonpos m y (frontier_subset_closure hy))
  have hU_phi : ∀ m, (fun y => (USeq m y : EReal)) ∈ PhiKSubharmonic k Ω := fun m => by
    refine (mem_phiKSubharmonic_iff _).mpr
      ⟨?_, let ⟨x, hx⟩ := hΩ.nonempty; ⟨x, hx, EReal.coe_ne_bot _⟩⟩
    have hWt_sub : IsKSubharmonicOn k Ω (fun y => (Wtilde m y : EReal)) := by
      let qC : E → ℝ := fun y =>
        (cSeq m / 2) * ‖y - x₀‖ ^ 2 + (-(cSeq m / 2) * r₁ ^ 2 - CSeq m)
      have hadd := isKSubharmonicOn_add_c2 hk1 hkN hΩ.isOpen hW_sub
        (quad_contDiff (cSeq m) (-(cSeq m / 2) * r₁ ^ 2 - CSeq m) x₀).contDiffOn
        (fun y _ => by
          rw [hessianMatrix_quad_sub]
          exact (isKAdmissibleMatrix_one_matrix k).smulPV (hc_pos m).le)
      exact (isKSubharmonicOn_congr fun y _ => by
        rw [← EReal.coe_add]; congr 1; dsimp only [Wtilde, qSeq, qC]; ring).mp hadd
    have hV_sub : IsKSubharmonicOn k Ω (fun y => (VSeq m y : EReal)) := by
      refine isKSubharmonicOn_of_open_cover hk1 hkN fun y hy => ?_
      by_cases hyb : y ∈ ball x₀ R
      · refine ⟨ball x₀ R, isOpen_ball, hyb, ball_subset_closedBall.trans hball, ?_⟩
        have hwt_sub : IsKSubharmonicOn k (ball x₀ R) (fun z => (wtilde m z : EReal)) :=
          isKSubharmonicOn_of_contDiffOn_isKAdmissible hk1 hkN isOpen_ball
            ((hw_c4 m).of_le (by norm_num) |>.sub contDiffOn_const)
            (fun z hz => by
              rw [show wtilde m = fun u => wSeq m u + (-CSeq m) from
                funext fun _ => by dsimp only [wtilde]; ring, euclidHessian_add_const]
              exact isKAdmissible_of_strict (hw_adm m z hz))
        exact (isKSubharmonicOn_congr fun z hz => by
          dsimp only [VSeq]; simp only [ball_subset_closedBall hz, ↓reduceIte]
          exact ereal_coe_max _ _).mp
          (isKSubharmonicOn_max
            (isKSubharmonicOn_mono_set (ball_subset_closedBall.trans hball) hWt_sub) hwt_sub)
      · refine ⟨Ω \ closedBall x₀ r₂, hΩ.isOpen.sdiff isClosed_closedBall,
          ⟨hy, fun h => hyb (closedBall_subset_ball (by dsimp only [r₂]; linarith) h)⟩,
          sdiff_subset, ?_⟩
        refine (isKSubharmonicOn_congr fun z hz => ?_).mp
          (isKSubharmonicOn_mono_set sdiff_subset hWt_sub)
        congr 1
        by_cases hzR : z ∈ closedBall x₀ R
        · exact (hV_eq_Wtilde_ann m z hzR
            (le_of_lt (by simpa [mem_closedBall, dist_eq_norm, not_le] using hz.2))).symm
        · dsimp only [VSeq]; simp only [hzR, ↓reduceIte]
    have hBΨ_sub : IsKSubharmonicOn k Ω (fun y => (B * Ψ y : EReal)) :=
      isKSubharmonicOn_of_contDiffOn_isKAdmissible hk1 hkN hΩ.isOpen
        (contDiff_const.mul hΨ_c2).contDiffOn fun y hy => by
          rw [hessianMatrix_const_mul_on hΩ.isOpen hy hΨ_c2.contDiffOn B]
          exact (isKAdmissible_of_strict (hΨ_adm y (hW₀_sub (subset_closure hy)))).smulPV hB_pos.le
    exact (isKSubharmonicOn_congr fun y _ => (ereal_coe_max _ _).symm).mp
      (isKSubharmonicOn_max hV_sub hBΨ_sub)
  have hU_bdry : ∀ m, ContinuousNearBoundaryZero Ω (-(fun y => (USeq m y : EReal))) :=
    fun m => by
      rw [continuousNearBoundaryZero_iff]
      refine ⟨univ, isOpen_univ, subset_univ _, fun x _ => ⟨?_, ?_⟩, ?_, fun x hx => ?_⟩
      · change -(USeq m x : EReal) ≠ ⊥; rw [← EReal.coe_neg]; exact EReal.coe_ne_bot _
      · change -(USeq m x : EReal) ≠ ⊤; rw [← EReal.coe_neg]; exact EReal.coe_ne_top _
      · rw [univ_inter]
        exact ((EReal.continuous_coe_iff.mpr continuous_id).comp_continuousOn
          (hU_cont m).neg).congr fun x _ => (EReal.coe_neg _).symm
      · change -(USeq m x : EReal) = 0; rw [hU_fr m x hx, EReal.coe_zero, neg_zero]
  have hU_pt : ∀ y ∈ Ω, Tendsto (fun m => (USeq m y : EReal)) atTop (𝓝 (W y : EReal)) :=
    fun y hy => by
      refine (EReal.continuous_coe_iff.mpr continuous_id).continuousAt.tendsto.comp ?_
      have hq_tend : Tendsto (fun m => qSeq m y) atTop (𝓝 0) := by
        rw [show (fun m => qSeq m y) =
          fun m => (32 * (‖y - x₀‖ ^ 2 - r₁ ^ 2) / (5 * R ^ 2)) * εSeq m from
          funext fun m => by dsimp only [qSeq, cSeq]; ring]
        simpa using hε_tendsto.const_mul _
      have hWt_tend : Tendsto (fun m => Wtilde m y) atTop (𝓝 (W y)) := by
        simpa using (tendsto_const_nhds.add hq_tend).sub hC_tendsto
      have hV_tend : Tendsto (fun m => VSeq m y) atTop (𝓝 (W y)) := by
        by_cases hyb : y ∈ closedBall x₀ R
        · have hwt_tend : Tendsto (fun m => wtilde m y) atTop (𝓝 (W y)) := by
            have hw_t : Tendsto (fun m => wSeq m y) atTop (𝓝 (W y)) := by
              rw [Metric.tendsto_atTop]; intro δ hδ
              obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hε_tendsto) δ hδ
              refine ⟨N, fun m hm => ?_⟩
              have h2 := hN m hm; rw [Real.dist_eq, sub_zero, abs_of_pos (hε_pos m)] at h2
              rw [Real.dist_eq]; linarith [(hw_close m y hyb).2]
            simpa using hw_t.sub hC_tendsto
          rw [← max_self (W y)]
          exact (hWt_tend.max hwt_tend).congr fun m => by
            dsimp only [VSeq]; simp only [hyb, ↓reduceIte]
        · exact hWt_tend.congr fun m => by dsimp only [VSeq]; simp only [hyb, ↓reduceIte]
      change Tendsto (fun m => max (VSeq m y) (B * Ψ y)) atTop (𝓝 (W y))
      rw [← max_eq_left (hB_le_W y (subset_closure hy))]
      exact hV_tend.max tendsto_const_nhds
  have hhalf_sub_R : ball x₀ (R / 2) ⊆ ball x₀ R := ball_subset_ball (half_lt_self hR).le
  have hhalf_sub_Ω : ball x₀ (R / 2) ⊆ Ω :=
    (hhalf_sub_R.trans ball_subset_closedBall).trans hball
  have hU_local : ∀ m, (μOp (fun y => (USeq m y : EReal))).restrict (ball x₀ (R / 2)) =
      (volume.withDensity fun y => ENNReal.ofReal ((gSeq m y) ^ k)).restrict (ball x₀ (R / 2)) :=
    fun m => by
      have heq1 := hTW.restrict_eq_of_eqOn_ball_contDiffOn hk1 hkN hΩ (hU_phi m)
        (fun y hy => EReal.coe_le_coe_iff.mpr (hU_nonpos m y hy)) (hU_bdry m)
        (half_pos hR) hhalf_sub_Ω
        (((hw_c4 m).of_le (by norm_num)).mono hhalf_sub_R |>.sub contDiffOn_const)
        (fun y hy => by rw [hU_eq_wtilde_half m y hy])
      rw [heq1, restrict_withDensity measurableSet_ball, restrict_withDensity measurableSet_ball]
      refine withDensity_congr_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
      rw [show (fun x => wSeq m x - CSeq m) = fun u => wSeq m u + (-CSeq m) from
        funext fun _ => by ring, kHessianOp_add_const, hw_op m y (hhalf_sub_R hy)]
  have hU_vague_Ω : TendstoVaguelyOn Ω (fun m => μOp (fun y => (USeq m y : EReal)))
      (μOp (fun y => (W y : EReal))) :=
    hTW.tendstoVaguelyOn hU_phi hW_phi
      (fun K _ hKΩ => ⟨0, fun m y hy => EReal.coe_le_coe_iff.mpr (hU_nonpos m y (hKΩ hy))⟩)
      ((ae_restrict_iff' hΩ.isOpen.measurableSet).mpr (Filter.Eventually.of_forall hU_pt))
  refine eq_restrict_of_tendstoVaguelyOn isOpen_ball
    (μSeq := fun m => μOp (fun y => (USeq m y : EReal)))
    (fun K hK hKsub => hTW.measure_compact_lt_top hW_phi hK (hKsub.trans hhalf_sub_Ω))
    (fun K hK hKsub => ?_) ?_ ?_
  · obtain ⟨Mh, hMh⟩ := hK.exists_bound_of_continuousOn
      (hh_cont.mono ((hKsub.trans hhalf_sub_Ω).trans subset_closure))
    rw [withDensity_apply _ hK.measurableSet]
    have hle : ∫⁻ x in K, ENNReal.ofReal (h x) ∂volume ≤
        ENNReal.ofReal (max Mh 0) * volume K :=
      (setLIntegral_mono' hK.measurableSet fun x hx =>
        ENNReal.ofReal_le_ofReal ((le_abs_self _).trans
          ((by simpa [Real.norm_eq_abs] using hMh x hx : |h x| ≤ Mh).trans
            (le_max_left Mh 0)))).trans_eq
        (setLIntegral_const K _)
    exact hle.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hK.measure_lt_top)
  · rw [tendstoVaguelyOn_iff]; intro χ hχ_sub
    have hcongr : ∀ η : Measure E,
        ∫ x in ball x₀ (R / 2), χ x ∂η = ∫ x in Ω, χ x ∂η := fun η => by
      symm
      refine setIntegral_eq_of_subset_of_ae_sdiff_eq_zero
        hΩ.isOpen.measurableSet.nullMeasurableSet hhalf_sub_Ω ?_
      filter_upwards with x hx
      exact image_eq_zero_of_notMem_tsupport fun h => hx.2 (hχ_sub h)
    simp_rw [hcongr]
    exact (tendstoVaguelyOn_iff ..).mp hU_vague_Ω χ (hχ_sub.trans hhalf_sub_Ω)
  · rw [tendstoVaguelyOn_iff]; intro χ _
    have h_lhs : ∀ m, ∫ x in ball x₀ (R / 2), χ x ∂(μOp (fun y => (USeq m y : EReal))) =
        ∫ x in ball x₀ (R / 2), (gSeq m x) ^ k * χ x ∂volume := fun m => by
      rw [hU_local m]
      have hmeas : AEMeasurable (fun x => ENNReal.ofReal ((gSeq m x) ^ k))
          (volume.restrict (ball x₀ (R / 2))) :=
        (ENNReal.continuous_ofReal.comp
          ((hg_c3 m).continuous.pow k)).measurable.aemeasurable.restrict
      rw [setIntegral_withDensity_eq_setIntegral_toReal_smul₀ hmeas
        (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) χ measurableSet_ball]
      refine setIntegral_congr_fun measurableSet_ball fun x hx => ?_
      rw [ENNReal.toReal_ofReal
        (pow_nonneg (hg_pos m x (ball_subset_closedBall (hhalf_sub_R hx))).le k), smul_eq_mul]
    have h_rhs :
        ∫ x in ball x₀ (R / 2), χ x ∂(volume.withDensity fun x => ENNReal.ofReal (h x)) =
        ∫ x in ball x₀ (R / 2), h x * χ x ∂volume := by
      have hmeas : AEMeasurable (fun x => ENNReal.ofReal (h x))
          (volume.restrict (ball x₀ (R / 2))) :=
        (ENNReal.continuous_ofReal.comp_continuousOn
          (hh_cont.mono (hhalf_sub_Ω.trans subset_closure))).aemeasurable measurableSet_ball
      rw [setIntegral_withDensity_eq_setIntegral_toReal_smul₀ hmeas
        (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) χ measurableSet_ball]
      refine setIntegral_congr_fun measurableSet_ball fun x hx => ?_
      rw [ENNReal.toReal_ofReal (hh_nn x (subset_closure (hhalf_sub_Ω hx))), smul_eq_mul]
    simp_rw [h_lhs]; rw [h_rhs]
    obtain ⟨Mχ, hMχ⟩ :=
      (isCompact_closedBall x₀ R).exists_bound_of_continuousOn χ.continuous.continuousOn
    have hMχ_nn : 0 ≤ Mχ := (norm_nonneg _).trans (hMχ x₀ (mem_closedBall_self hR.le))
    have hvol_fin : volume (ball x₀ (R / 2)) < ⊤ :=
      (measure_mono ball_subset_closedBall).trans_lt
        (isCompact_closedBall x₀ (R / 2)).measure_lt_top
    rw [Metric.tendsto_atTop]; intro δ hδ
    set V_b : ℝ := (volume (ball x₀ (R / 2))).toReal
    have hVb_nn : 0 ≤ V_b := ENNReal.toReal_nonneg
    set γ : ℝ := δ / (2 * (Mχ + 1) * (V_b + 1))
    have hγ_pos : 0 < γ := by dsimp only [γ]; positivity
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hε_tendsto) γ hγ_pos
    refine ⟨N, fun m hm => ?_⟩
    have hεm_lt : εSeq m < γ := by
      have h1 := hN m hm; rwa [Real.dist_eq, sub_zero, abs_of_pos (hε_pos m)] at h1
    have hint1 : IntegrableOn (fun x => (gSeq m x) ^ k * χ x) (ball x₀ (R / 2)) volume :=
      (((hg_c3 m).continuous.pow k).mul χ.continuous).continuousOn.integrableOn_compact
        (isCompact_closedBall x₀ (R / 2)) |>.mono_set ball_subset_closedBall
    have hint2 : IntegrableOn (fun x => h x * χ x) (ball x₀ (R / 2)) volume :=
      ((hh_cont.mono ((closedBall_subset_closedBall (half_lt_self hR).le).trans
        (hball.trans subset_closure))).mul χ.continuous.continuousOn).integrableOn_compact
        (isCompact_closedBall x₀ (R / 2)) |>.mono_set ball_subset_closedBall
    rw [Real.dist_eq, ← integral_sub hint1 hint2]
    rw [show (fun x => (gSeq m x) ^ k * χ x - h x * χ x) =
      fun x => ((gSeq m x) ^ k - h x) * χ x from funext fun _ => by ring]
    have hbound : |∫ x in ball x₀ (R / 2), ((gSeq m x) ^ k - h x) * χ x| ≤ γ * Mχ * V_b :=
      calc |∫ x in ball x₀ (R / 2), ((gSeq m x) ^ k - h x) * χ x|
          ≤ ∫ x in ball x₀ (R / 2), ‖((gSeq m x) ^ k - h x) * χ x‖ := by
            rw [← Real.norm_eq_abs]; exact norm_integral_le_integral_norm _
        _ ≤ ∫ _ in ball x₀ (R / 2), (γ * Mχ) := by
            refine setIntegral_mono_on ?_ (integrableOn_const hvol_fin.ne) measurableSet_ball
              fun x hx => ?_
            · exact (hint1.sub hint2).norm.congr
                (Filter.Eventually.of_forall fun x => by dsimp only [Pi.sub_apply]; congr 1; ring)
            · have hxR := ball_subset_closedBall (hhalf_sub_R hx)
              rw [norm_mul, Real.norm_eq_abs]
              exact mul_le_mul ((hw_close m x hxR).1.trans hεm_lt).le
                (hMχ x hxR) (norm_nonneg _) hγ_pos.le
        _ = γ * Mχ * V_b := by rw [setIntegral_const, smul_eq_mul, Measure.real_def, mul_comm]
    have hlt_δ : γ * Mχ * V_b < δ := by
      dsimp only [γ]
      rw [show δ / (2 * (Mχ + 1) * (V_b + 1)) * Mχ * V_b =
        δ * (Mχ * V_b / (2 * (Mχ + 1) * (V_b + 1))) by ring]
      have h3 : Mχ * V_b / (2 * (Mχ + 1) * (V_b + 1)) < 1 :=
        (div_lt_one (by positivity)).mpr (by nlinarith)
      nlinarith
    exact hbound.trans_lt hlt_δ

end KHessianPerron

end TauCeti.PDE
