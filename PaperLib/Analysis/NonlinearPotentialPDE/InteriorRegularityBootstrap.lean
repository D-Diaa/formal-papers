/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.MetricSpace.Holder
public import TauCeti.Analysis.PDE.Ellipticity.Basic

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.IteratedFDeriv.Basic
import TauCeti.Analysis.Holder.Interpolation
import TauCeti.Analysis.PDE.Regularity.Hessian.Schauder.Scaled
import TauCeti.Topology.ContinuousMap.Ascoli

/-!
# Interior Higher-Order Schauder Regularity Bootstrap via Difference Quotients

Self-contained (under standard Lean axioms) interior difference-quotient bootstrap for smooth fully
nonlinear
uniformly elliptic equations $G(D^2 u) = g$ on an open set $\Omega \subseteq \mathbb{R}^{n+1}$:

1. **Bilinear basis and coordinate assembly**: canonical basis `basisBilin i j` of continuous
   bilinear forms on $\mathbb{R}^{n+1}$, coefficient matrix `gradMat G B` of $DG(B)$, and
   lifting $C^m$ regularity of all coordinate partials $\partial_i u$ to $C^{m+1}$ of $u$.
2. **Difference-quotient limit**: Arzelà–Ascoli compactness (`ArzelaAscoli`) combined with
   `hasFDerivAt_of_tendstoUniformlyOn` upgrades uniform $C^{2,\alpha}$ bounds on difference
   quotients $\Delta_h^e u$ as $h \downarrow 0$ to $C^{2,\alpha}$ regularity of $\partial_e u$.
3. **Abstract Schauder bootstrap**: combines `TauCeti`'s scale-invariant interior Schauder estimate
   (`exists_holderOnWith_iteratedFDeriv_two_closedBall_of_sum_smul_fderiv_fderiv_of_mul_rpow_le`)
   and `HolderOnWith.norm_iteratedFDeriv_two_le_of_contDiffOn` with the difference-quotient limit.
4. **$C^{2,\alpha}_{\mathrm{loc}} \to C^{3,\alpha}_{\mathrm{loc}} \to C^{4}_{\mathrm{loc}}$**:
   applies the bootstrap first to $u$ (via the fundamental theorem of calculus for $G$) to obtain
   `ContDiffOn ℝ 3 u Ω` with locally $\alpha$-Hölder third derivatives, and then to the
   differentiated linear PDE satisfied by each $\partial_m u$ to obtain `ContDiffOn ℝ 4 u Ω`.
-/

public section

noncomputable section

open Filter Matrix MeasureTheory Metric Set Topology
open scoped ENNReal NNReal

namespace TauCeti.PDE

variable {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin (n + 1))
local notation "Bilin" => (EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ]
  EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ)

/-! ### 1. Bilinear Form Basis, Gradient Matrix, and Coordinate Assembly -/

/-- Canonical rank-one basis element `eᵢ* ⊗ eⱼ*` of continuous bilinear forms on `ℝ^{n+1}`. -/
def basisBilin (i j : Fin (n + 1)) : Bilin :=
  (EuclideanSpace.proj (𝕜 := ℝ) i : E →L[ℝ] ℝ).smulRight
    (EuclideanSpace.proj (𝕜 := ℝ) j : E →L[ℝ] ℝ)

@[simp]
theorem basisBilin_apply (i j : Fin (n + 1)) (v w : E) :
    basisBilin i j v w = v i * w j := by
  simp [basisBilin, ContinuousLinearMap.smulRight_apply, smul_eq_mul]

theorem norm_basisBilin_le (i j : Fin (n + 1)) : ‖basisBilin i j‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
  rw [one_mul]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg v) fun w => ?_
  rw [basisBilin_apply, Real.norm_eq_abs, abs_mul]
  have hv : |v i| ≤ ‖v‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v i
  have hw : |w j| ≤ ‖w‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le w j
  exact mul_le_mul hv hw (abs_nonneg _) (norm_nonneg v)

theorem bilin_eq_sum_basisBilin (H : Bilin) :
    H = ∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
      H (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) • basisBilin i j := by
  ext v w
  have hv : v = ∑ i : Fin (n + 1), v i • EuclideanSpace.single i (1 : ℝ) := by
    ext k; simp [Pi.single_apply]
  have hw : w = ∑ j : Fin (n + 1), w j • EuclideanSpace.single j (1 : ℝ) := by
    ext k; simp [Pi.single_apply]
  conv_lhs => rw [hv, hw]
  simp only [map_sum, map_smul, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul,
    Pi.smul_apply, smul_eq_mul, basisBilin_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- Coefficient matrix `a_{ij}(B) = DG(B)(eᵢ* ⊗ eⱼ*)` of the Fréchet derivative of `G`. -/
def gradMat (G : Bilin → ℝ) (B : Bilin) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  Matrix.of fun i j => _root_.fderiv ℝ G B (basisBilin i j)

@[simp]
theorem gradMat_apply (G : Bilin → ℝ) (B : Bilin) (i j : Fin (n + 1)) :
    gradMat G B i j = _root_.fderiv ℝ G B (basisBilin i j) := by
  simp [gradMat]

theorem fderiv_bilin_eq_sum_gradMat (G : Bilin → ℝ) (B H : Bilin) :
    _root_.fderiv ℝ G B H =
      ∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
        gradMat G B i j * H (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
  conv_lhs => rw [bilin_eq_sum_basisBilin H]
  simp only [map_sum, map_smul, smul_eq_mul, gradMat_apply]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_comm _ _

/-- Lifting `ContDiffOn ℝ m` of all coordinate partial derivatives on an open set `U` to
`ContDiffOn ℝ (m + 1)` of `u` on `U`. -/
theorem contDiffOn_succ_of_partial_contDiffOn {m : ℕ} {U : Set E} {u : E → ℝ}
    (hU : IsOpen U) (hu : ContDiffOn ℝ 1 u U)
    (hpart : ∀ i : Fin (n + 1),
      ContDiffOn ℝ m (fun x => _root_.fderiv ℝ u x (EuclideanSpace.single i 1)) U) :
    ContDiffOn ℝ (m + 1) u U := by
  refine contDiffOn_succ_of_fderiv_apply (hu.differentiableOn one_ne_zero)
    (fun h => by simp at h) fun y => ?_
  have hy : y = ∑ i : Fin (n + 1), y i • EuclideanSpace.single i (1 : ℝ) := by
    ext k; simp [Pi.single_apply]
  have hsum : ContDiffOn ℝ m
      (fun x => ∑ i : Fin (n + 1), y i * _root_.fderiv ℝ u x (EuclideanSpace.single i 1)) U :=
    ContDiffOn.sum fun i _ => contDiffOn_const.mul (hpart i)
  refine hsum.congr fun x hx => ?_
  rw [fderivWithin_of_isOpen hU hx]
  conv_lhs => rw [hy]
  simp only [map_sum, map_smul, smul_eq_mul]

/-- The forward difference quotient `Δ_h^e u(x) = (u(x + h e) - u(x)) / h`. -/
def diffQuot (u : E → ℝ) (e : E) (h : ℝ) (x : E) : ℝ :=
  (u (x + h • e) - u x) / h

private theorem holderOnWith_norm_le {F : Type*} [NormedAddCommGroup F] {α K : ℝ≥0} {f : E → F}
    {s : Set E} (hf : HolderOnWith K α f s) {x y : E} (hx : x ∈ s) (hy : y ∈ s) :
    ‖f x - f y‖ ≤ (K : ℝ) * ‖x - y‖ ^ (α : ℝ) := by
  have h := hf x hx y hy
  rw [edist_dist, edist_dist, dist_eq_norm, dist_eq_norm,
    ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) α.coe_nonneg,
    ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul K.coe_nonneg,
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at h
  exact h

private theorem holderOnWith_of_norm_le {F : Type*} [NormedAddCommGroup F] {α K : ℝ≥0} {f : E → F}
    {s : Set E} (h : ∀ x ∈ s, ∀ y ∈ s, ‖f x - f y‖ ≤ (K : ℝ) * ‖x - y‖ ^ (α : ℝ)) :
    HolderOnWith K α f s := fun x hx y hy => by
  rw [edist_dist, edist_dist, dist_eq_norm, dist_eq_norm,
    ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) α.coe_nonneg,
    ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul K.coe_nonneg]
  exact ENNReal.ofReal_le_ofReal (h x hx y hy)

private theorem contDiffAt_two_hasFDerivAt_fderiv {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {u : E → F} {x : E} (hu : ContDiffAt ℝ 2 u x) :
    HasFDerivAt (_root_.fderiv ℝ u) (_root_.fderiv ℝ (_root_.fderiv ℝ u) x) x :=
  ((hu.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt

private theorem contDiffOn_diffQuot {u : E → ℝ} {e : E} {x₀ : E} {R h : ℝ}
    (hpos : 0 < h) (hu : ContDiffOn ℝ 2 u (ball x₀ (R + h))) (he : ‖e‖ = 1) :
    ContDiffOn ℝ 2 (diffQuot u e h) (ball x₀ R) := by
  have hshift : ContDiffOn ℝ 2 (fun x => u (x + h • e)) (ball x₀ R) := by
    refine hu.comp (contDiffOn_id.add contDiffOn_const) fun x hx => ?_
    rw [mem_ball, dist_eq_norm] at hx ⊢
    have htri : ‖x + h • e - x₀‖ ≤ ‖x - x₀‖ + ‖h • e‖ := by
      simpa [add_sub_right_comm] using norm_add_le (x - x₀) (h • e)
    rw [norm_smul, Real.norm_of_nonneg hpos.le, he, mul_one] at htri
    linarith
  have huR : ContDiffOn ℝ 2 u (ball x₀ R) :=
    hu.mono (ball_subset_ball (by linarith))
  exact (hshift.sub huR).div_const h

private theorem fderiv_diffQuot_eq {u : E → ℝ} {e x₀ x : E} {R h : ℝ}
    (hpos : 0 < h) (hx : x ∈ ball x₀ R) (he : ‖e‖ = 1)
    (hu : ContDiffOn ℝ 2 u (ball x₀ (R + h))) :
    _root_.fderiv ℝ (diffQuot u e h) x =
      h⁻¹ • (_root_.fderiv ℝ u (x + h • e) - _root_.fderiv ℝ u x) := by
  have hx1 : x ∈ ball x₀ (R + h) := ball_subset_ball (by linarith) hx
  have hx2 : x + h • e ∈ ball x₀ (R + h) := by
    rw [mem_ball, dist_eq_norm] at hx ⊢
    have htri : ‖x + h • e - x₀‖ ≤ ‖x - x₀‖ + ‖h • e‖ := by
      simpa [add_sub_right_comm] using norm_add_le (x - x₀) (h • e)
    rw [norm_smul, Real.norm_of_nonneg hpos.le, he, mul_one] at htri
    linarith
  have hd1 : HasFDerivAt u (_root_.fderiv ℝ u x) x :=
    ((hu.contDiffAt (isOpen_ball.mem_nhds hx1)).differentiableAt (by norm_num)).hasFDerivAt
  have hd2 : HasFDerivAt (fun y => u (y + h • e)) (_root_.fderiv ℝ u (x + h • e)) x := by
    have hdu := ((hu.contDiffAt (isOpen_ball.mem_nhds hx2)).differentiableAt
      (by norm_num)).hasFDerivAt
    have hc := hdu.comp x ((hasFDerivAt_id x).add_const (h • e))
    rw [ContinuousLinearMap.comp_id] at hc
    exact hc
  have hsub : HasFDerivAt (diffQuot u e h)
      (h⁻¹ • (_root_.fderiv ℝ u (x + h • e) - _root_.fderiv ℝ u x)) x := by
    have h1 := (hd2.sub hd1).const_mul h⁻¹
    exact h1.congr_of_eventuallyEq
      (Eventually.of_forall fun y => by simp [diffQuot, div_eq_inv_mul])
  exact hsub.fderiv

private theorem fderiv_fderiv_diffQuot_eq {u : E → ℝ} {e x₀ x : E} {R h : ℝ}
    (hpos : 0 < h) (hx : x ∈ ball x₀ R) (he : ‖e‖ = 1)
    (hu : ContDiffOn ℝ 2 u (ball x₀ (R + h))) :
    _root_.fderiv ℝ (_root_.fderiv ℝ (diffQuot u e h)) x =
      h⁻¹ • (_root_.fderiv ℝ (_root_.fderiv ℝ u) (x + h • e) -
        _root_.fderiv ℝ (_root_.fderiv ℝ u) x) := by
  have hev : _root_.fderiv ℝ (diffQuot u e h) =ᶠ[𝓝 x]
      fun y => h⁻¹ • (_root_.fderiv ℝ u (y + h • e) - _root_.fderiv ℝ u y) :=
    Filter.eventually_of_mem (isOpen_ball.mem_nhds hx) fun y hy =>
      fderiv_diffQuot_eq hpos hy he hu
  rw [hev.fderiv_eq]
  have hx1 : x ∈ ball x₀ (R + h) := ball_subset_ball (by linarith) hx
  have hx2 : x + h • e ∈ ball x₀ (R + h) := by
    rw [mem_ball, dist_eq_norm] at hx ⊢
    have htri : ‖x + h • e - x₀‖ ≤ ‖x - x₀‖ + ‖h • e‖ := by
      simpa [add_sub_right_comm] using norm_add_le (x - x₀) (h • e)
    rw [norm_smul, Real.norm_of_nonneg hpos.le, he, mul_one] at htri
    linarith
  have hd1 : HasFDerivAt (_root_.fderiv ℝ u) (_root_.fderiv ℝ (_root_.fderiv ℝ u) x) x :=
    contDiffAt_two_hasFDerivAt_fderiv (hu.contDiffAt (isOpen_ball.mem_nhds hx1))
  have hd2 : HasFDerivAt (fun y => _root_.fderiv ℝ u (y + h • e))
      (_root_.fderiv ℝ (_root_.fderiv ℝ u) (x + h • e)) x := by
    have hdu := contDiffAt_two_hasFDerivAt_fderiv (hu.contDiffAt (isOpen_ball.mem_nhds hx2))
    have hc := hdu.comp x ((hasFDerivAt_id x).add_const (h • e))
    rw [ContinuousLinearMap.comp_id] at hc
    exact hc
  exact ((hd2.sub hd1).const_smul h⁻¹).fderiv

private theorem holderOnWith_iteratedFDeriv_two_diffQuot {α : ℝ≥0} {u : E → ℝ} {e x₀ : E}
    {R ρ h : ℝ} {V : ℝ≥0} (hpos : 0 < h) (he : ‖e‖ = 1)
    (hu : ContDiffOn ℝ 2 u (ball x₀ (R + h)))
    (hV : HolderOnWith V α (iteratedFDeriv ℝ 2 u) (closedBall x₀ (ρ + h)))
    (hρ : ρ < R) :
    ∃ W : ℝ≥0, HolderOnWith W α (iteratedFDeriv ℝ 2 (diffQuot u e h)) (closedBall x₀ ρ) := by
  have hV' := (holderOnWith_fderiv_fderiv_iff_iteratedFDeriv_two u).2 hV
  refine ⟨((2 : ℝ) * h⁻¹ * V).toNNReal,
    (holderOnWith_fderiv_fderiv_iff_iteratedFDeriv_two (diffQuot u e h)).1
      (holderOnWith_of_norm_le fun x hx y hy => ?_)⟩
  have hxR : x ∈ ball x₀ R := closedBall_subset_ball hρ hx
  have hyR : y ∈ ball x₀ R := closedBall_subset_ball hρ hy
  rw [fderiv_fderiv_diffQuot_eq hpos hxR he hu, fderiv_fderiv_diffQuot_eq hpos hyR he hu,
    ← smul_sub, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hpos.le),
    Real.coe_toNNReal _ (by positivity)]
  have hx1 : x ∈ closedBall x₀ (ρ + h) := closedBall_subset_closedBall (by linarith) hx
  have hy1 : y ∈ closedBall x₀ (ρ + h) := closedBall_subset_closedBall (by linarith) hy
  have hx2 : x + h • e ∈ closedBall x₀ (ρ + h) := by
    rw [mem_closedBall, dist_eq_norm] at hx ⊢
    have htri : ‖x + h • e - x₀‖ ≤ ‖x - x₀‖ + ‖h • e‖ := by
      simpa [add_sub_right_comm] using norm_add_le (x - x₀) (h • e)
    rw [norm_smul, Real.norm_of_nonneg hpos.le, he, mul_one] at htri
    linarith
  have hy2 : y + h • e ∈ closedBall x₀ (ρ + h) := by
    rw [mem_closedBall, dist_eq_norm] at hy ⊢
    have htri : ‖y + h • e - x₀‖ ≤ ‖y - x₀‖ + ‖h • e‖ := by
      simpa [add_sub_right_comm] using norm_add_le (y - x₀) (h • e)
    rw [norm_smul, Real.norm_of_nonneg hpos.le, he, mul_one] at htri
    linarith
  have h1r := holderOnWith_norm_le hV' hx1 hy1
  have h2r := holderOnWith_norm_le hV' hx2 hy2
  rw [add_sub_add_right_eq_sub] at h2r
  have htri : ‖(_root_.fderiv ℝ (_root_.fderiv ℝ u) (x + h • e) -
      _root_.fderiv ℝ (_root_.fderiv ℝ u) x) -
      (_root_.fderiv ℝ (_root_.fderiv ℝ u) (y + h • e) -
      _root_.fderiv ℝ (_root_.fderiv ℝ u) y)‖ ≤ 2 * (V * ‖x - y‖ ^ (α : ℝ)) := by
    have hrearr : (_root_.fderiv ℝ (_root_.fderiv ℝ u) (x + h • e) -
        _root_.fderiv ℝ (_root_.fderiv ℝ u) x) -
        (_root_.fderiv ℝ (_root_.fderiv ℝ u) (y + h • e) -
        _root_.fderiv ℝ (_root_.fderiv ℝ u) y) =
        (_root_.fderiv ℝ (_root_.fderiv ℝ u) (x + h • e) -
        _root_.fderiv ℝ (_root_.fderiv ℝ u) (y + h • e)) -
        (_root_.fderiv ℝ (_root_.fderiv ℝ u) x - _root_.fderiv ℝ (_root_.fderiv ℝ u) y) := by
      abel
    rw [hrearr]
    exact (norm_sub_le _ _).trans (by linarith)
  calc h⁻¹ * ‖(_root_.fderiv ℝ (_root_.fderiv ℝ u) (x + h • e) -
          _root_.fderiv ℝ (_root_.fderiv ℝ u) x) -
          (_root_.fderiv ℝ (_root_.fderiv ℝ u) (y + h • e) -
          _root_.fderiv ℝ (_root_.fderiv ℝ u) y)‖
      ≤ h⁻¹ * (2 * (V * ‖x - y‖ ^ (α : ℝ))) :=
        mul_le_mul_of_nonneg_left htri (inv_nonneg.2 hpos.le)
    _ = 2 * h⁻¹ * V * ‖x - y‖ ^ (α : ℝ) := by ring

/-! ### 2. Passing to the Limit `h → 0` via Arzelà–Ascoli -/

/-- If the second derivatives of the difference quotients `diffQuot u e h` are uniformly bounded
and uniformly `α`-Hölder on `closedBall x₀ r` for all small `h > 0`, then `∂_e u` is `C²` on
`ball x₀ r` with `α`-Hölder second derivative bounded by the same Hölder constant `H₂`. -/
theorem contDiffOn_two_partial_of_diffQuot_uniform {α : ℝ≥0} (hα : 0 < α)
    {u : E → ℝ} {e x₀ : E} {r h₀ : ℝ} {M₂ H₂ : ℝ≥0}
    (_hr : 0 < r) (hh₀ : 0 < h₀) (he : ‖e‖ = 1)
    (hu : ContDiffOn ℝ 2 u (ball x₀ (r + h₀)))
    (hbd : ∀ h, 0 < h → h < h₀ → ∀ x ∈ closedBall x₀ r,
      ‖iteratedFDeriv ℝ 2 (diffQuot u e h) x‖ ≤ M₂)
    (hhol : ∀ h, 0 < h → h < h₀ →
      HolderOnWith H₂ α (iteratedFDeriv ℝ 2 (diffQuot u e h)) (closedBall x₀ r)) :
    ContDiffOn ℝ 2 (fun x => _root_.fderiv ℝ u x e) (ball x₀ r) ∧
      HolderOnWith H₂ α (iteratedFDeriv ℝ 2 (fun x => _root_.fderiv ℝ u x e)) (ball x₀ r) := by
  let hSeq : ℕ → ℝ := fun k => h₀ / ((k : ℝ) + 2)
  have hh_pos : ∀ k, 0 < hSeq k := fun k => div_pos hh₀ (by positivity)
  have hh_lt : ∀ k, hSeq k < h₀ := fun k => by
    simp only [hSeq]
    exact div_lt_self hh₀ (by linarith [Nat.cast_nonneg (α := ℝ) k])
  have hh_lim : Tendsto hSeq atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds)
  have hhol' : ∀ k, HolderOnWith H₂ α
      (_root_.fderiv ℝ (_root_.fderiv ℝ (diffQuot u e (hSeq k)))) (closedBall x₀ r) := fun k =>
    (holderOnWith_fderiv_fderiv_iff_iteratedFDeriv_two _).2
      (hhol (hSeq k) (hh_pos k) (hh_lt k))
  have hbd' : ∀ k, ∀ x ∈ closedBall x₀ r,
      ‖_root_.fderiv ℝ (_root_.fderiv ℝ (diffQuot u e (hSeq k))) x‖ ≤ M₂ := fun k x hx => by
    have hnorm : ‖_root_.fderiv ℝ (_root_.fderiv ℝ (diffQuot u e (hSeq k))) x‖ =
        ‖iteratedFDeriv ℝ 2 (diffQuot u e (hSeq k)) x‖ := by
      rw [← continuousMultilinearCurryFin2_iteratedFDeriv_two, LinearIsometryEquiv.norm_map]
    rw [hnorm]
    exact hbd (hSeq k) (hh_pos k) (hh_lt k) x hx
  let G : ℕ → C(closedBall x₀ r, Bilin) := fun k =>
    ⟨fun x => _root_.fderiv ℝ (_root_.fderiv ℝ (diffQuot u e (hSeq k))) x.1,
      ((hhol' k).continuousOn hα).comp_continuous continuous_subtype_val fun x => x.2⟩
  have hGeq : Equicontinuous fun k => ⇑(G k) := by
    let ρ : ℝ → ℝ := fun t => (H₂ : ℝ) * (max t 0) ^ (α : ℝ)
    have hρ : Tendsto ρ (𝓝 0) (𝓝 0) := by
      have h1 : Tendsto (fun t : ℝ => max t 0) (𝓝 0) (𝓝 (max (0 : ℝ) 0)) :=
        continuous_id.max continuous_const |>.continuousAt
      rw [max_self] at h1
      have h2 := (Real.continuous_rpow_const α.coe_nonneg).continuousAt.tendsto.comp h1
      rw [Real.zero_rpow (by exact_mod_cast hα.ne')] at h2
      simpa [ρ, mul_zero] using h2.const_mul (H₂ : ℝ)
    refine Metric.equicontinuous_of_continuity_modulus ρ hρ _ fun x y k => ?_
    have hle := holderOnWith_norm_le (hhol' k) x.2 y.2
    simpa [G, ρ, dist_eq_norm, max_eq_left (dist_nonneg (x := x) (y := y)),
      Subtype.dist_eq] using hle
  obtain ⟨g, -, ψ, hψ, hlim⟩ :=
    (ArzelaAscoli.isCompact_closure_range_of_equicontinuous hGeq fun x =>
      ⟨closedBall (0 : Bilin) M₂, isCompact_closedBall 0 M₂, fun k => by
        rw [mem_closedBall_zero_iff]
        exact hbd' k x.1 x.2⟩).tendsto_subseq
      (fun k => subset_closure (mem_range_self k))
  have hunif := ContinuousMap.tendsto_iff_tendstoUniformly.1 hlim
  let gExt : E → Bilin := Function.extend Subtype.val g 0
  have hgExt_eq : ∀ x (hx : x ∈ closedBall x₀ r), gExt x = g ⟨x, hx⟩ := fun x hx =>
    Subtype.val_injective.extend_apply g 0 ⟨x, hx⟩
  have hunif_ball : TendstoUniformlyOn
      (fun k x => _root_.fderiv ℝ (_root_.fderiv ℝ (diffQuot u e (hSeq (ψ k)))) x)
      gExt atTop (ball x₀ r) := by
    rw [Metric.tendstoUniformlyOn_iff]
    rw [Metric.tendstoUniformly_iff] at hunif
    intro ε hε
    filter_upwards [hunif ε hε] with k hk x hx
    have hxc : x ∈ closedBall x₀ r := ball_subset_closedBall hx
    rw [hgExt_eq x hxc]
    exact hk ⟨x, hxc⟩
  have hpart_deriv : ∀ x ∈ ball x₀ r,
      _root_.fderiv ℝ (fun y => _root_.fderiv ℝ u y e) x =
        _root_.fderiv ℝ (_root_.fderiv ℝ u) x e :=
    fun x hx => by
      have hx_big : x ∈ ball x₀ (r + h₀) := ball_subset_ball (by linarith) hx
      have hcd : ContDiffAt ℝ 2 u x := hu.contDiffAt (isOpen_ball.mem_nhds hx_big)
      have hd : HasFDerivAt (fun y => _root_.fderiv ℝ u y e)
          ((ContinuousLinearMap.apply ℝ ℝ e).comp (_root_.fderiv ℝ (_root_.fderiv ℝ u) x)) x :=
        (ContinuousLinearMap.apply ℝ ℝ e).hasFDerivAt.comp x
          (contDiffAt_two_hasFDerivAt_fderiv hcd)
      rw [hd.fderiv]
      ext v
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply]
      have hsymm := hcd.isSymmSndFDerivAt (by norm_num)
      exact hsymm v e
  have hpt : ∀ x ∈ ball x₀ r,
      Tendsto (fun k => _root_.fderiv ℝ (diffQuot u e (hSeq (ψ k))) x) atTop
        (𝓝 (_root_.fderiv ℝ (fun y => _root_.fderiv ℝ u y e) x)) := by
    intro x hx
    rw [hpart_deriv x hx]
    have hx_big : x ∈ ball x₀ (r + h₀) := ball_subset_ball (by linarith) hx
    have hcd : ContDiffAt ℝ 2 u x := hu.contDiffAt (isOpen_ball.mem_nhds hx_big)
    have hline : HasDerivAt (fun t : ℝ => _root_.fderiv ℝ u (x + t • e))
        (_root_.fderiv ℝ (_root_.fderiv ℝ u) x e) 0 := by
      have h1 : HasDerivAt (fun t : ℝ => x + t • e) e 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).smul_const e |>.const_add x
      have h0 : HasFDerivAt (_root_.fderiv ℝ u) (_root_.fderiv ℝ (_root_.fderiv ℝ u) x)
          (x + (0 : ℝ) • e) := by
        simpa using contDiffAt_two_hasFDerivAt_fderiv hcd
      exact h0.comp_hasDerivAt 0 h1
    have hslope := hline.tendsto_slope_zero_right
    have hsub_lim : Tendsto (fun k => hSeq (ψ k)) atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (hh_lim.comp hψ.tendsto_atTop)
        (Eventually.of_forall fun k => hh_pos (ψ k))
    have hlim' := hslope.comp hsub_lim
    refine hlim'.congr fun k => ?_
    have hlt := hh_lt (ψ k)
    have hu_sub : ContDiffOn ℝ 2 u (ball x₀ (r + hSeq (ψ k))) :=
      hu.mono (ball_subset_ball (by linarith))
    simpa [Function.comp_def, zero_add] using
      (fderiv_diffQuot_eq (hh_pos (ψ k)) hx he hu_sub).symm
  have hhas : ∀ x ∈ ball x₀ r,
      HasFDerivAt (_root_.fderiv ℝ (fun y => _root_.fderiv ℝ u y e)) (gExt x) x := by
    intro x hx
    refine hasFDerivAt_of_tendstoUniformlyOn isOpen_ball hunif_ball (fun k y hy => ?_) hpt hx
    have hlt := hh_lt (ψ k)
    have hu_sub : ContDiffOn ℝ 2 u (ball x₀ (r + hSeq (ψ k))) :=
      hu.mono (ball_subset_ball (by linarith))
    have hcd := contDiffOn_diffQuot (hh_pos (ψ k)) hu_sub he
    exact contDiffAt_two_hasFDerivAt_fderiv (hcd.contDiffAt (isOpen_ball.mem_nhds hy))
  have hgExt_hol : HolderOnWith H₂ α gExt (ball x₀ r) :=
    holderOnWith_of_norm_le fun x hx y hy => by
      have hxc : x ∈ closedBall x₀ r := ball_subset_closedBall hx
      have hyc : y ∈ closedBall x₀ r := ball_subset_closedBall hy
      have htx : Tendsto (fun k => G (ψ k) ⟨x, hxc⟩) atTop (𝓝 (gExt x)) := by
        rw [hgExt_eq x hxc]
        exact (ContinuousMap.tendsto_iff_tendstoUniformly.1 hlim).tendsto_at ⟨x, hxc⟩
      have hty : Tendsto (fun k => G (ψ k) ⟨y, hyc⟩) atTop (𝓝 (gExt y)) := by
        rw [hgExt_eq y hyc]
        exact (ContinuousMap.tendsto_iff_tendstoUniformly.1 hlim).tendsto_at ⟨y, hyc⟩
      have hdist : Tendsto (fun k => ‖G (ψ k) ⟨x, hxc⟩ - G (ψ k) ⟨y, hyc⟩‖) atTop
          (𝓝 ‖gExt x - gExt y‖) := by
        simpa [dist_eq_norm] using htx.dist hty
      exact le_of_tendsto hdist (Eventually.of_forall fun k =>
        holderOnWith_norm_le (hhol' (ψ k)) hxc hyc)
  have hgExt_cont : ContinuousOn gExt (ball x₀ r) := hgExt_hol.continuousOn hα
  have hu_part_c1 : ContDiffOn ℝ 1 (fun x => _root_.fderiv ℝ u x e) (ball x₀ r) := by
    have h1 : ContDiffOn ℝ 1 (_root_.fderiv ℝ u) (ball x₀ r) :=
      (hu.mono (ball_subset_ball (by linarith))).fderiv_of_isOpen isOpen_ball (m := 1) (by norm_num)
    exact (ContinuousLinearMap.apply ℝ ℝ e).contDiff.comp_contDiffOn h1
  have hfderiv_c1 :
      ContDiffOn ℝ 1 (_root_.fderiv ℝ (fun x => _root_.fderiv ℝ u x e)) (ball x₀ r) := by
    rw [show (1 : WithTop ℕ∞) = (0 : ℕ) + 1 by rfl,
      contDiffOn_succ_iff_fderiv_of_isOpen isOpen_ball]
    refine ⟨fun x hx => (hhas x hx).differentiableAt.differentiableWithinAt, by simp, ?_⟩
    exact contDiffOn_zero.2 (hgExt_cont.congr fun x hx => (hhas x hx).fderiv)
  have hcd2 : ContDiffOn ℝ 2 (fun x => _root_.fderiv ℝ u x e) (ball x₀ r) := by
    rw [show (2 : WithTop ℕ∞) = (1 : ℕ) + 1 by rfl,
      contDiffOn_succ_iff_fderiv_of_isOpen isOpen_ball]
    exact ⟨hu_part_c1.differentiableOn one_ne_zero, by simp, hfderiv_c1⟩
  refine ⟨hcd2, (holderOnWith_fderiv_fderiv_iff_iteratedFDeriv_two _).1 ?_⟩
  intro x hx y hy
  rw [(hhas x hx).fderiv, (hhas y hy).fderiv]
  exact hgExt_hol x hx y hy

/-! ### 3. Abstract Difference-Quotient Interior Schauder Bootstrap -/

/-- **Abstract difference-quotient Schauder bootstrap.** If the forward difference quotients
`diffQuot u e h` solve uniformly elliptic equations with uniformly `α`-Hölder coefficients `a_h`
and right-hand sides `f_h` on `ball x₀ (2 * r)` for all small `h > 0`, then `∂_e u` is `C²` on
`ball x₀ (r / 2)` with `α`-Hölder second derivative on `closedBall x₀ (r / 4)`. -/
theorem contDiffOn_two_partial_of_diffQuot_pde {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1)
    {u : E → ℝ} {e x₀ : E} {r h₀ lam Lam : ℝ} {Ka Kf : ℝ≥0}
    (hr : 0 < r) (hh₀ : 0 < h₀) (he : ‖e‖ = 1)
    (hu : ContDiffOn ℝ 2 u (ball x₀ (2 * r + h₀)))
    (hVloc : ∀ ρ < 2 * r + h₀, ∃ V : ℝ≥0, HolderOnWith V α (iteratedFDeriv ℝ 2 u) (closedBall x₀ ρ))
    (hpde : ∀ h, 0 < h → h < h₀ →
      ∃ (a : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (f : E → ℝ),
        UniformlyEllipticOn (ball x₀ (2 * r)) a lam Lam ∧
        (∀ i j, HolderOnWith Ka α (fun x => a x i j) (ball x₀ (2 * r))) ∧
        HolderOnWith Kf α f (ball x₀ (2 * r)) ∧
        ∀ x ∈ ball x₀ (2 * r),
          ∑ i, ∑ j, a x i j • _root_.fderiv ℝ (_root_.fderiv ℝ (diffQuot u e h)) x
            (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) = f x) :
    ContDiffOn ℝ 2 (fun x => _root_.fderiv ℝ u x e) (ball x₀ (r / 2)) ∧
      ∃ H : ℝ≥0, HolderOnWith H α
        (iteratedFDeriv ℝ 2 (fun x => _root_.fderiv ℝ u x e)) (closedBall x₀ (r / 4)) := by
  set h₁ : ℝ := min (h₀ / 2) (r / 4)
  have hh₁ : 0 < h₁ := lt_min (half_pos hh₀) (by linarith)
  have hh₁_lt : h₁ < h₀ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hh₀)
  have hh₁_r : h₁ ≤ r / 4 := min_le_right _ _
  have hsub_big : closedBall x₀ (2 * r + h₁) ⊆ ball x₀ (2 * r + h₀) :=
    closedBall_subset_ball (by linarith)
  have hDu_cont : ContinuousOn (_root_.fderiv ℝ u) (closedBall x₀ (2 * r + h₁)) :=
    (hu.continuousOn_fderiv_of_isOpen isOpen_ball (by norm_num)).mono hsub_big
  obtain ⟨M₀, hM₀⟩ := (isCompact_closedBall x₀ (2 * r + h₁)).exists_bound_of_continuousOn hDu_cont
  set M₁ : ℝ := max M₀ 0
  have hM₁_nn : 0 ≤ M₁ := le_max_right M₀ 0
  have hDu_bd : ∀ y ∈ closedBall x₀ (2 * r + h₁), ‖_root_.fderiv ℝ u y‖ ≤ M₁ := fun y hy =>
    (hM₀ y hy).trans (le_max_left M₀ 0)
  have hMu_real : ∀ h, 0 < h → h < h₁ → ∀ x ∈ ball x₀ (2 * r), |diffQuot u e h x| ≤ M₁ := by
    intro h hpos hlt x hx
    have hx_mem : x ∈ closedBall x₀ (2 * r + h₁) :=
      ball_subset_closedBall (ball_subset_ball (by linarith) hx)
    have hxh_mem : x + h • e ∈ closedBall x₀ (2 * r + h₁) := by
      rw [mem_closedBall, dist_eq_norm]
      rw [mem_ball, dist_eq_norm] at hx
      have htri : ‖x + h • e - x₀‖ ≤ ‖x - x₀‖ + ‖h • e‖ := by
        simpa [add_sub_right_comm] using norm_add_le (x - x₀) (h • e)
      rw [norm_smul, Real.norm_of_nonneg hpos.le, he, mul_one] at htri
      linarith
    have hmvt := Convex.norm_image_sub_le_of_norm_fderiv_le (f := u)
      (fun y hy => (hu.contDiffAt (isOpen_ball.mem_nhds (hsub_big hy))).differentiableAt
        (by norm_num))
      hDu_bd (convex_closedBall x₀ (2 * r + h₁)) hx_mem hxh_mem
    rw [Real.norm_eq_abs, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hpos.le,
      he, mul_one] at hmvt
    rw [diffQuot, abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
    exact hmvt
  set Mu : ℝ≥0 := M₁.toNNReal
  set M : ℝ≥0 := ((Ka : ℝ) * r ^ (α : ℝ)).toNNReal
  obtain ⟨C, hC, hSch⟩ :=
    exists_holderOnWith_iteratedFDeriv_two_closedBall_of_sum_smul_fderiv_fderiv_of_mul_rpow_le
      (n := n) hα hα1 lam Lam M
  set H₂ : ℝ≥0 := (C * (r ^ (-(2 + (α : ℝ))) * (Mu : ℝ) + Kf)).toNNReal
  have hhol_r : ∀ h, 0 < h → h < h₁ →
      HolderOnWith H₂ α (iteratedFDeriv ℝ 2 (diffQuot u e h)) (closedBall x₀ r) := by
    intro h hpos hlt
    obtain ⟨a, f, hell, ha, hf, heq⟩ := hpde h hpos (hlt.trans hh₁_lt)
    have hKaM : (Ka : ℝ) * r ^ (α : ℝ) ≤ (M : ℝ) := by
      rw [Real.coe_toNNReal _ (by positivity)]
    have hdq_c2 : ContDiffOn ℝ 2 (diffQuot u e h) (ball x₀ (2 * r)) :=
      contDiffOn_diffQuot hpos (hu.mono (ball_subset_ball (by linarith))) he
    have hdq_Mu : ∀ x ∈ ball x₀ (2 * r), |diffQuot u e h x| ≤ Mu := fun x hx => by
      rw [Real.coe_toNNReal _ hM₁_nn]
      exact hMu_real h hpos hlt x hx
    have hdq_V : ∀ ρ < 2 * r,
        ∃ W : ℝ≥0, HolderOnWith W α (iteratedFDeriv ℝ 2 (diffQuot u e h)) (closedBall x₀ ρ) := by
      intro ρ hρ
      obtain ⟨V, hV⟩ := hVloc (ρ + h) (by linarith)
      exact holderOnWith_iteratedFDeriv_two_diffQuot hpos he
        (hu.mono (ball_subset_ball (by linarith))) hV hρ
    have hL_hol : HolderOnWith Kf α (fun x => ∑ i, ∑ j, a x i j •
        _root_.fderiv ℝ (_root_.fderiv ℝ (diffQuot u e h)) x
          (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) (ball x₀ (2 * r)) := by
      intro x hx y hy
      dsimp only
      rw [heq x hx, heq y hy]
      exact hf x hx y hy
    exact hSch hr hell ha hKaM hdq_c2 hdq_Mu hdq_V hL_hol
  set M₂ : ℝ≥0 := (2 * M₁ / (r / 4) ^ 2 + 3 * (H₂ : ℝ) * (r / 4) ^ (α : ℝ)).toNNReal
  have hbd_half : ∀ h, 0 < h → h < h₁ → ∀ x ∈ closedBall x₀ (r / 2),
      ‖iteratedFDeriv ℝ 2 (diffQuot u e h) x‖ ≤ M₂ := by
    intro h hpos hlt x hx
    have hdq_c2 : ContDiffOn ℝ 2 (diffQuot u e h) (ball x₀ (2 * r)) :=
      contDiffOn_diffQuot hpos (hu.mono (ball_subset_ball (by linarith))) he
    have hx_sub : closedBall x (2 * (r / 4)) ⊆ closedBall x₀ r := fun y hy => by
      rw [mem_closedBall] at hx hy ⊢
      exact (dist_triangle y x x₀).trans (by linarith)
    have hnorm := HolderOnWith.norm_iteratedFDeriv_two_le_of_contDiffOn isOpen_ball hdq_c2
      (closedBall_subset_ball (by linarith)) (hhol_r h hpos hlt)
      (fun y hy => by
        rw [Real.norm_eq_abs]
        exact hMu_real h hpos hlt y (closedBall_subset_ball (by linarith) hy))
      (by positivity : 0 < r / 4) hx_sub
    rw [Real.coe_toNNReal _ (by positivity)]
    exact hnorm
  have hlim := contDiffOn_two_partial_of_diffQuot_uniform hα (by positivity : 0 < r / 2) hh₁ he
    (hu.mono (ball_subset_ball (by linarith))) hbd_half
    (fun h hpos hlt => (hhol_r h hpos hlt).mono (closedBall_subset_closedBall (by linarith)))
  exact ⟨hlim.1, H₂, hlim.2.mono (closedBall_subset_ball (by linarith))⟩

/-! ### 4. `C^{2,α} → C^{3,α} → C^4` Bootstrap for Smooth Nonlinear Elliptic PDEs -/

private theorem holderOnWith_of_lipschitz_closedBall {F : Type*} [NormedAddCommGroup F]
    {α : ℝ≥0} (hα1 : α ≤ 1) {f : E → F} {x₀ : E} {ρ L : ℝ}
    (hρ : 0 < ρ) (hL : 0 ≤ L)
    (hlip : ∀ x ∈ closedBall x₀ ρ, ∀ y ∈ closedBall x₀ ρ, ‖f x - f y‖ ≤ L * ‖x - y‖) :
    HolderOnWith (L * (2 * ρ) ^ (1 - (α : ℝ))).toNNReal α f (closedBall x₀ ρ) := by
  intro x hx y hy
  have hxy : ‖x - y‖ ≤ 2 * ρ := by
    have hx' : ‖x - x₀‖ ≤ ρ := by simpa [mem_closedBall, dist_eq_norm] using hx
    have hy' : ‖y - x₀‖ ≤ ρ := by simpa [mem_closedBall, dist_eq_norm] using hy
    have htri : ‖x - y‖ ≤ ‖x - x₀‖ + ‖y - x₀‖ := by
      simpa [dist_eq_norm, norm_sub_rev] using dist_triangle x x₀ y
    linarith
  have hrpow : ‖x - y‖ ≤ (2 * ρ) ^ (1 - (α : ℝ)) * ‖x - y‖ ^ (α : ℝ) := by
    by_cases h0 : ‖x - y‖ = 0
    · rw [h0]; positivity
    · have hpos : 0 < ‖x - y‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
      have hexp : 0 ≤ 1 - (α : ℝ) := sub_nonneg.2 (NNReal.coe_le_one.2 hα1)
      have h1 : ‖x - y‖ ^ (1 - (α : ℝ)) ≤ (2 * ρ) ^ (1 - (α : ℝ)) :=
        Real.rpow_le_rpow hpos.le hxy hexp
      calc ‖x - y‖ = ‖x - y‖ ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ = ‖x - y‖ ^ (1 - (α : ℝ) + (α : ℝ)) := by ring_nf
        _ = ‖x - y‖ ^ (1 - (α : ℝ)) * ‖x - y‖ ^ (α : ℝ) := Real.rpow_add hpos _ _
        _ ≤ (2 * ρ) ^ (1 - (α : ℝ)) * ‖x - y‖ ^ (α : ℝ) :=
          mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hpos.le _)
  have hle : ‖f x - f y‖ ≤ L * (2 * ρ) ^ (1 - (α : ℝ)) * ‖x - y‖ ^ (α : ℝ) := by
    calc ‖f x - f y‖ ≤ L * ‖x - y‖ := hlip x hx y hy
      _ ≤ L * ((2 * ρ) ^ (1 - (α : ℝ)) * ‖x - y‖ ^ (α : ℝ)) :=
        mul_le_mul_of_nonneg_left hrpow hL
      _ = L * (2 * ρ) ^ (1 - (α : ℝ)) * ‖x - y‖ ^ (α : ℝ) := by ring
  rw [edist_dist, edist_dist, dist_eq_norm, dist_eq_norm,
    ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) α.coe_nonneg,
    ← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal _ (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal hle

private theorem exists_holderOnWith_of_contDiffOn_one_closedBall {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {α : ℝ≥0} (hα1 : α ≤ 1)
    {f : E → F} {x₀ : E} {ρ R : ℝ} (hρ : 0 < ρ) (hρR : ρ < R)
    (hf : ContDiffOn ℝ 1 f (ball x₀ R)) :
    ∃ K : ℝ≥0, HolderOnWith K α f (closedBall x₀ ρ) := by
  have hsub : closedBall x₀ ρ ⊆ ball x₀ R := closedBall_subset_ball hρR
  have hcont : ContinuousOn (_root_.fderiv ℝ f) (closedBall x₀ ρ) :=
    (hf.continuousOn_fderiv_of_isOpen isOpen_ball le_rfl).mono hsub
  obtain ⟨L₀, hL₀⟩ := (isCompact_closedBall x₀ ρ).exists_bound_of_continuousOn hcont
  set L : ℝ := max L₀ 0
  have hL : 0 ≤ L := le_max_right L₀ 0
  have hlip : ∀ x ∈ closedBall x₀ ρ, ∀ y ∈ closedBall x₀ ρ, ‖f x - f y‖ ≤ L * ‖x - y‖ := by
    intro x hx y hy
    have hmvt := Convex.norm_image_sub_le_of_norm_fderiv_le (f := f)
      (fun z hz => (hf.contDiffAt (isOpen_ball.mem_nhds (hsub hz))).differentiableAt one_ne_zero)
      (fun z hz => (hL₀ z hz).trans (le_max_left L₀ 0)) (convex_closedBall x₀ ρ) hy hx
    exact hmvt
  exact ⟨_, holderOnWith_of_lipschitz_closedBall hα1 hρ hL hlip⟩

private theorem diffQuot_eq_integral_fderiv {φ : E → ℝ} {e x₀ x : E} {ρ' ρ R h : ℝ}
    (hpos : 0 < h) (he : ‖e‖ = 1) (hρ'h : ρ' + h ≤ ρ) (hρR : ρ < R)
    (hφ : ContDiffOn ℝ 1 φ (ball x₀ R)) (hx : x ∈ closedBall x₀ ρ') :
    diffQuot φ e h x = ∫ t in (0 : ℝ)..1, _root_.fderiv ℝ φ (x + (t * h) • e) e := by
  let γ : ℝ → E := fun t => x + (t * h) • e
  have hγ_mem : ∀ t ∈ uIcc (0 : ℝ) 1, γ t ∈ ball x₀ R := fun t ht => by
    rw [Set.uIcc_of_le zero_le_one] at ht
    rw [mem_ball, dist_eq_norm]
    rw [mem_closedBall, dist_eq_norm] at hx
    have htri : ‖x + (t * h) • e - x₀‖ ≤ ‖x - x₀‖ + ‖(t * h) • e‖ := by
      simpa [add_sub_right_comm] using norm_add_le (x - x₀) ((t * h) • e)
    rw [norm_smul, Real.norm_of_nonneg (mul_nonneg ht.1 hpos.le), he, mul_one] at htri
    nlinarith [ht.2]
  have hderiv : ∀ t ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun s => φ (γ s)) (h * _root_.fderiv ℝ φ (γ t) e) t := fun t ht => by
    have hγ' : HasDerivAt γ (h • e) t := by
      have h1 : HasDerivAt (fun s : ℝ => s * h) h t := by
        simpa [one_mul] using (hasDerivAt_id t).mul_const h
      exact (h1.smul_const e).const_add x
    have hφ' := ((hφ.contDiffAt (isOpen_ball.mem_nhds (hγ_mem t ht))).differentiableAt
      one_ne_zero).hasFDerivAt
    have hcomp := hφ'.comp_hasDerivAt t hγ'
    rw [map_smul, smul_eq_mul] at hcomp
    exact hcomp
  have hint : IntervalIntegrable (fun t => h * _root_.fderiv ℝ φ (γ t) e) volume 0 1 := by
    have hγ_cont : Continuous γ :=
      continuous_const.add ((continuous_id.mul continuous_const).smul continuous_const)
    have hcont : ContinuousOn (fun t => h * _root_.fderiv ℝ φ (γ t) e) (uIcc 0 1) := by
      refine continuousOn_const.mul ?_
      have hd_cont : ContinuousOn (_root_.fderiv ℝ φ) (ball x₀ R) :=
        hφ.continuousOn_fderiv_of_isOpen isOpen_ball le_rfl
      have hcomp := hd_cont.comp hγ_cont.continuousOn hγ_mem
      exact (ContinuousLinearMap.apply ℝ ℝ e).continuous.comp_continuousOn hcomp
    exact hcont.intervalIntegrable
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  rw [intervalIntegral.integral_const_mul] at hftc
  have hsub : φ (x + h • e) - φ x = h * ∫ t in (0 : ℝ)..1, _root_.fderiv ℝ φ (γ t) e := by
    simpa [γ, one_mul, zero_mul] using hftc.symm
  rw [diffQuot, hsub, mul_div_cancel_left₀ _ hpos.ne']

private theorem holderOnWith_diffQuot_of_holderOnWith_fderiv {α : ℝ≥0} {φ : E → ℝ} {e x₀ : E}
    {ρ' ρ R h : ℝ} {K : ℝ≥0} (hpos : 0 < h) (he : ‖e‖ = 1) (hρ'h : ρ' + h ≤ ρ) (hρR : ρ < R)
    (hφ : ContDiffOn ℝ 1 φ (ball x₀ R))
    (hK : HolderOnWith K α (_root_.fderiv ℝ φ) (closedBall x₀ ρ)) :
    HolderOnWith K α (diffQuot φ e h) (closedBall x₀ ρ') := by
  intro x hx y hy
  rw [diffQuot_eq_integral_fderiv hpos he hρ'h hρR hφ hx,
    diffQuot_eq_integral_fderiv hpos he hρ'h hρR hφ hy]
  have hint : ∀ z ∈ closedBall x₀ ρ',
      IntervalIntegrable (fun t => _root_.fderiv ℝ φ (z + (t * h) • e) e) volume 0 1 := by
    intro z hz
    have hγ_mem : ∀ t ∈ uIcc (0 : ℝ) 1, z + (t * h) • e ∈ ball x₀ R := fun t ht => by
      rw [Set.uIcc_of_le zero_le_one] at ht
      rw [mem_ball, dist_eq_norm]
      rw [mem_closedBall, dist_eq_norm] at hz
      have htri : ‖z + (t * h) • e - x₀‖ ≤ ‖z - x₀‖ + ‖(t * h) • e‖ := by
        simpa [add_sub_right_comm] using norm_add_le (z - x₀) ((t * h) • e)
      rw [norm_smul, Real.norm_of_nonneg (mul_nonneg ht.1 hpos.le), he, mul_one] at htri
      nlinarith [ht.2]
    have hγ_cont : Continuous fun t : ℝ => z + (t * h) • e :=
      continuous_const.add ((continuous_id.mul continuous_const).smul continuous_const)
    have hcont : ContinuousOn (fun t => _root_.fderiv ℝ φ (z + (t * h) • e) e) (uIcc 0 1) :=
      (ContinuousLinearMap.apply ℝ ℝ e).continuous.comp_continuousOn
        ((hφ.continuousOn_fderiv_of_isOpen isOpen_ball le_rfl).comp hγ_cont.continuousOn hγ_mem)
    exact hcont.intervalIntegrable
  rw [edist_dist, edist_dist, dist_eq_norm, dist_eq_norm,
    ← intervalIntegral.integral_sub (hint x hx) (hint y hy)]
  have hle_int : ‖∫ t in (0 : ℝ)..1,
      (_root_.fderiv ℝ φ (x + (t * h) • e) e - _root_.fderiv ℝ φ (y + (t * h) • e) e)‖ ≤
      (K : ℝ) * ‖x - y‖ ^ (α : ℝ) := by
    have hbd := intervalIntegral.norm_integral_le_of_norm_le_const
      (f := fun t => _root_.fderiv ℝ φ (x + (t * h) • e) e - _root_.fderiv ℝ φ (y + (t * h) • e) e)
      (a := (0 : ℝ)) (b := 1) (C := (K : ℝ) * ‖x - y‖ ^ (α : ℝ)) fun t ht => by
        rw [Set.uIoc_of_le zero_le_one] at ht
        have hmem : ∀ z ∈ closedBall x₀ ρ', z + (t * h) • e ∈ closedBall x₀ ρ := fun z hz => by
          rw [mem_closedBall, dist_eq_norm] at hz ⊢
          have htri : ‖z + (t * h) • e - x₀‖ ≤ ‖z - x₀‖ + ‖(t * h) • e‖ := by
            simpa [add_sub_right_comm] using norm_add_le (z - x₀) ((t * h) • e)
          rw [norm_smul, Real.norm_of_nonneg (mul_nonneg ht.1.le hpos.le), he, mul_one] at htri
          nlinarith [ht.2]
        have hdiff := holderOnWith_norm_le hK (hmem x hx) (hmem y hy)
        rw [add_sub_add_right_eq_sub] at hdiff
        have hsub : _root_.fderiv ℝ φ (x + (t * h) • e) e - _root_.fderiv ℝ φ (y + (t * h) • e) e =
            (_root_.fderiv ℝ φ (x + (t * h) • e) - _root_.fderiv ℝ φ (y + (t * h) • e)) e := rfl
        rw [hsub]
        calc ‖(_root_.fderiv ℝ φ (x + (t * h) • e) - _root_.fderiv ℝ φ (y + (t * h) • e)) e‖
            ≤ ‖_root_.fderiv ℝ φ (x + (t * h) • e) - _root_.fderiv ℝ φ (y + (t * h) • e)‖ * ‖e‖ :=
              ContinuousLinearMap.le_opNorm _ e
          _ ≤ (K : ℝ) * ‖x - y‖ ^ (α : ℝ) := by rw [he, mul_one]; exact hdiff
    simpa only [sub_zero, abs_one, mul_one] using hbd
  rw [ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) α.coe_nonneg,
    ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul K.coe_nonneg]
  exact ENNReal.ofReal_le_ofReal hle_int

private theorem sub_eq_integral_fderiv_bilin {U : Set Bilin} {G : Bilin → ℝ} {B₀ B₁ B₂ : Bilin}
    {δ : ℝ} (hU : IsOpen U) (hG : ContDiffOn ℝ 1 G U) (hball : closedBall B₀ δ ⊆ U)
    (h1 : B₁ ∈ closedBall B₀ δ) (h2 : B₂ ∈ closedBall B₀ δ) :
    G B₂ - G B₁ = ∫ t in (0 : ℝ)..1, _root_.fderiv ℝ G (B₁ + t • (B₂ - B₁)) (B₂ - B₁) := by
  let γ : ℝ → Bilin := fun t => B₁ + t • (B₂ - B₁)
  have hγ_mem : ∀ t ∈ uIcc (0 : ℝ) 1, γ t ∈ closedBall B₀ δ := fun t ht => by
    rw [Set.uIcc_of_le zero_le_one] at ht
    have hEq : γ t = (1 - t) • B₁ + t • B₂ := by simp only [γ]; module
    rw [hEq]
    exact convex_closedBall B₀ δ h1 h2 (by linarith [ht.2]) ht.1 (by ring)
  have hderiv : ∀ t ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun s => G (γ s)) (_root_.fderiv ℝ G (γ t) (B₂ - B₁)) t := fun t ht => by
    have hγ' : HasDerivAt γ (B₂ - B₁) t := by
      have hsm := (hasDerivAt_id t).smul_const (B₂ - B₁)
      rw [one_smul] at hsm
      exact hsm.const_add B₁
    have hG' := ((hG.contDiffAt (hU.mem_nhds (hball (hγ_mem t ht)))).differentiableAt
      one_ne_zero).hasFDerivAt
    exact hG'.comp_hasDerivAt t hγ'
  have hint : IntervalIntegrable (fun t => _root_.fderiv ℝ G (γ t) (B₂ - B₁)) volume 0 1 := by
    have hγ_cont : Continuous γ :=
      continuous_const.add (continuous_id.smul continuous_const)
    have hcont : ContinuousOn (fun t => _root_.fderiv ℝ G (γ t) (B₂ - B₁)) (uIcc 0 1) :=
      (ContinuousLinearMap.apply ℝ ℝ (B₂ - B₁)).continuous.comp_continuousOn
        ((hG.continuousOn_fderiv_of_isOpen hU le_rfl).comp hγ_cont.continuousOn
          fun t ht => hball (hγ_mem t ht))
    exact hcont.intervalIntegrable
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  simpa [γ] using hftc.symm

private theorem fderiv_fderiv_partial_eq_fderiv_fderiv_fderiv {Ω : Set E} {u : E → ℝ}
    (hΩ : IsOpen Ω) (hu : ContDiffOn ℝ 3 u Ω) {x : E} (hx : x ∈ Ω) (e : E) :
    _root_.fderiv ℝ (_root_.fderiv ℝ (fun y => _root_.fderiv ℝ u y e)) x =
      _root_.fderiv ℝ (_root_.fderiv ℝ (_root_.fderiv ℝ u)) x e := by
  have hev : _root_.fderiv ℝ (fun y => _root_.fderiv ℝ u y e) =ᶠ[𝓝 x]
      fun y => _root_.fderiv ℝ (_root_.fderiv ℝ u) y e := by
    refine Filter.eventually_of_mem (hΩ.mem_nhds hx) fun y hy => ?_
    have hcd : ContDiffAt ℝ 2 u y := (hu.of_le (by norm_num)).contDiffAt (hΩ.mem_nhds hy)
    have hd : HasFDerivAt (fun z => _root_.fderiv ℝ u z e)
        ((ContinuousLinearMap.apply ℝ ℝ e).comp (_root_.fderiv ℝ (_root_.fderiv ℝ u) y)) y :=
      (ContinuousLinearMap.apply ℝ ℝ e).hasFDerivAt.comp y
        (contDiffAt_two_hasFDerivAt_fderiv hcd)
    rw [hd.fderiv]
    ext v
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply]
    exact (hcd.isSymmSndFDerivAt (by norm_num)) v e
  rw [hev.fderiv_eq]
  have hcd_Du : ContDiffAt ℝ 2 (_root_.fderiv ℝ u) x :=
    (hu.fderiv_of_isOpen hΩ (m := 2) (by norm_num)).contDiffAt (hΩ.mem_nhds hx)
  have hd2 : HasFDerivAt (fun y => _root_.fderiv ℝ (_root_.fderiv ℝ u) y e)
      ((ContinuousLinearMap.apply ℝ (E →L[ℝ] ℝ) e).comp
        (_root_.fderiv ℝ (_root_.fderiv ℝ (_root_.fderiv ℝ u)) x)) x :=
    (ContinuousLinearMap.apply ℝ (E →L[ℝ] ℝ) e).hasFDerivAt.comp x
      (contDiffAt_two_hasFDerivAt_fderiv hcd_Du)
  rw [hd2.fderiv]
  ext w v
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply]
  have hsymm := (hcd_Du.isSymmSndFDerivAt (by norm_num)) w e
  exact congrArg (fun L : E →L[ℝ] ℝ => L v) hsymm

/-- **`C^{2,α} → C^{3,α}` interior regularity bootstrap for smooth nonlinear uniformly elliptic
equations.** If `u ∈ C^{2,α}_{loc}(Ω)` solves `G(D²u) = g` on an open set `Ω` with `G ∈ C²(U)`
uniformly elliptic on an open set `U ⊇ D²u(Ω)` and `g ∈ C²(Ω)`, then `u ∈ C³(Ω)` and every
coordinate partial `∂ᵢu` has locally `α`-Hölder second derivative on `Ω`. -/
theorem contDiffOn_three_and_partial_holder_of_nonlinear_elliptic {α : ℝ≥0} (hα : 0 < α)
    (hα1 : α < 1) {Ω : Set E} {U : Set Bilin} {G : Bilin → ℝ} {g u : E → ℝ} {lam Lam : ℝ}
    (hΩ : IsOpen Ω) (hU : IsOpen U) (hG : ContDiffOn ℝ 2 G U)
    (hlam : 0 < lam) (hlamLam : lam ≤ Lam)
    (hG_ell : ∀ B ∈ U, (∀ ξ : E, lam * ‖ξ‖ ^ 2 ≤ (gradMat G B).toQuadraticForm' ξ) ∧
      (∀ η ξ : E, |η ⬝ᵥ (gradMat G B *ᵥ ξ)| ≤ Lam * ‖η‖ * ‖ξ‖))
    (hg : ContDiffOn ℝ 2 g Ω) (hu : ContDiffOn ℝ 2 u Ω)
    (hu_img : ∀ x ∈ Ω, _root_.fderiv ℝ (_root_.fderiv ℝ u) x ∈ U)
    (hu_hol : ∀ x₀ ∈ Ω, ∃ r > 0, closedBall x₀ r ⊆ Ω ∧
      ∃ V : ℝ≥0, HolderOnWith V α (iteratedFDeriv ℝ 2 u) (closedBall x₀ r))
    (hpde : ∀ x ∈ Ω, G (_root_.fderiv ℝ (_root_.fderiv ℝ u) x) = g x) :
    ContDiffOn ℝ 3 u Ω ∧ ∀ x₀ ∈ Ω, ∃ r > 0, closedBall x₀ r ⊆ Ω ∧
      ∀ i : Fin (n + 1), ∃ H : ℝ≥0,
        HolderOnWith H α (iteratedFDeriv ℝ 2 (fun x => _root_.fderiv ℝ u x
          (EuclideanSpace.single i 1))) (closedBall x₀ r) := by
  have hloc : ∀ x₀ ∈ Ω, ∃ r > 0, closedBall x₀ r ⊆ Ω ∧
      (∀ i : Fin (n + 1),
        ContDiffOn ℝ 2 (fun x => _root_.fderiv ℝ u x (EuclideanSpace.single i 1))
          (ball x₀ (2 * r)) ∧
        ∃ H : ℝ≥0, HolderOnWith H α
          (iteratedFDeriv ℝ 2 (fun x => _root_.fderiv ℝ u x (EuclideanSpace.single i 1)))
          (closedBall x₀ r)) := by
    intro x₀ hx₀
    obtain ⟨r₁, hr₁, hr₁Ω, V, hV⟩ := hu_hol x₀ hx₀
    set B₀ : Bilin := _root_.fderiv ℝ (_root_.fderiv ℝ u) x₀
    obtain ⟨δ, hδ, hBδ⟩ := Metric.isOpen_iff.1 hU B₀ (hu_img x₀ hx₀)
    have hBδ_cl : closedBall B₀ (δ / 2) ⊆ U :=
      (closedBall_subset_ball (half_lt_self hδ)).trans hBδ
    have hD2_cont : ContinuousAt (_root_.fderiv ℝ (_root_.fderiv ℝ u)) x₀ :=
      ((hu.fderiv_of_isOpen hΩ (m := 1) (by norm_num)).continuousOn_fderiv_of_isOpen hΩ
        le_rfl).continuousAt (hΩ.mem_nhds hx₀)
    obtain ⟨r₂, hr₂, hr₂_map⟩ := Metric.continuousAt_iff.1 hD2_cont (δ / 2) (half_pos hδ)
    set R₀ : ℝ := min r₁ r₂
    have hR₀ : 0 < R₀ := lt_min hr₁ hr₂
    set r : ℝ := R₀ / 4
    have hr : 0 < r := by positivity
    set h₀ : ℝ := R₀ / 4
    have hh₀ : 0 < h₀ := by positivity
    have hball_sub : ball x₀ (2 * r + h₀) ⊆ Ω := fun x hx =>
      hr₁Ω (ball_subset_closedBall
        (ball_subset_ball (by simp only [r, h₀]; linarith [min_le_left r₁ r₂]) hx))
    have hball_map : ∀ x ∈ ball x₀ (2 * r + h₀),
        _root_.fderiv ℝ (_root_.fderiv ℝ u) x ∈ closedBall B₀ (δ / 2) := fun x hx => by
      have hx2 : dist x x₀ < r₂ := by
        have h1 : dist x x₀ < 2 * r + h₀ := mem_ball.1 hx
        have h2 : 2 * r + h₀ < r₂ := by
          simp only [r, h₀]; linarith [min_le_right r₁ r₂]
        exact h1.trans h2
      exact (hr₂_map hx2).le
    have hDG_cont : ContinuousOn (_root_.fderiv ℝ (_root_.fderiv ℝ G)) (closedBall B₀ (δ / 2)) :=
      ((hG.fderiv_of_isOpen hU (m := 1) (by norm_num)).continuousOn_fderiv_of_isOpen hU
        le_rfl).mono hBδ_cl
    obtain ⟨LG₀, hLG₀⟩ := (isCompact_closedBall B₀ (δ / 2)).exists_bound_of_continuousOn
      (f := _root_.fderiv ℝ (_root_.fderiv ℝ G)) hDG_cont
    set LG : ℝ := max LG₀ 0
    have hLG : 0 ≤ LG := le_max_right LG₀ 0
    have hDG_lip : ∀ B₁ ∈ closedBall B₀ (δ / 2), ∀ B₂ ∈ closedBall B₀ (δ / 2),
        ‖_root_.fderiv ℝ G B₁ - _root_.fderiv ℝ G B₂‖ ≤ LG * ‖B₁ - B₂‖ := fun B₁ h1 B₂ h2 =>
      Convex.norm_image_sub_le_of_norm_fderiv_le (f := _root_.fderiv ℝ G)
        (fun B hB => ((hG.fderiv_of_isOpen hU (m := 1) (by norm_num)).contDiffAt
          (hU.mem_nhds (hBδ_cl hB))).differentiableAt one_ne_zero)
        (fun B hB => (hLG₀ B hB).trans (le_max_left LG₀ 0))
        (convex_closedBall B₀ (δ / 2)) h2 h1
    have hV' : HolderOnWith V α (_root_.fderiv ℝ (_root_.fderiv ℝ u)) (closedBall x₀ r₁) :=
      (holderOnWith_fderiv_fderiv_iff_iteratedFDeriv_two u).2 hV
    have hDg_hol_ex : ∃ Kg : ℝ≥0,
        HolderOnWith Kg α (_root_.fderiv ℝ g) (closedBall x₀ (2 * r + h₀ / 2)) :=
      exists_holderOnWith_of_contDiffOn_one_closedBall hα1.le (by positivity)
        (by linarith) ((hg.mono hball_sub).fderiv_of_isOpen isOpen_ball (m := 1) (by norm_num))
    obtain ⟨Kg, hKg⟩ := hDg_hol_ex
    refine ⟨r / 4, by positivity,
      (closedBall_subset_ball (by linarith)).trans hball_sub, fun m => ?_⟩
    set e : E := EuclideanSpace.single m 1
    have he : ‖e‖ = 1 := by simp [e]
    have hboot := contDiffOn_two_partial_of_diffQuot_pde hα hα1 hr (half_pos hh₀) he
      (hu.mono ((ball_subset_ball (by linarith)).trans hball_sub))
      (fun ρ hρ => ⟨V, hV.mono (closedBall_subset_closedBall
        (by simp only [r, h₀] at hρ ⊢; linarith [min_le_left r₁ r₂]))⟩)
      (lam := lam) (Lam := Lam) (Ka := (LG * (V : ℝ)).toNNReal) (Kf := Kg) (by
        intro h hpos hlt
        let Bt : E → ℝ → Bilin := fun x t =>
          _root_.fderiv ℝ (_root_.fderiv ℝ u) x +
            t • (_root_.fderiv ℝ (_root_.fderiv ℝ u) (x + h • e) -
              _root_.fderiv ℝ (_root_.fderiv ℝ u) x)
        let a : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := fun x =>
          Matrix.of fun i j => ∫ t in (0 : ℝ)..1, gradMat G (Bt x t) i j
        have hmem_x : ∀ x ∈ ball x₀ (2 * r), x ∈ ball x₀ (2 * r + h₀) := fun x hx =>
          ball_subset_ball (by linarith) hx
        have hmem_xh : ∀ x ∈ ball x₀ (2 * r), x + h • e ∈ ball x₀ (2 * r + h₀) := fun x hx => by
          rw [mem_ball, dist_eq_norm] at hx ⊢
          have htri : ‖x + h • e - x₀‖ ≤ ‖x - x₀‖ + ‖h • e‖ := by
            simpa [add_sub_right_comm] using norm_add_le (x - x₀) (h • e)
          rw [norm_smul, Real.norm_of_nonneg hpos.le, he, mul_one] at htri
          linarith
        have hBt_mem : ∀ x ∈ ball x₀ (2 * r), ∀ t ∈ Icc (0 : ℝ) 1,
            Bt x t ∈ closedBall B₀ (δ / 2) := fun x hx t ht => by
          have hEq : Bt x t = (1 - t) • _root_.fderiv ℝ (_root_.fderiv ℝ u) x +
              t • _root_.fderiv ℝ (_root_.fderiv ℝ u) (x + h • e) := by simp only [Bt]; module
          rw [hEq]
          exact convex_closedBall B₀ (δ / 2) (hball_map x (hmem_x x hx))
            (hball_map (x + h • e) (hmem_xh x hx)) (by linarith [ht.2]) ht.1 (by ring)
        have hgrad_int : ∀ x ∈ ball x₀ (2 * r), ∀ i j : Fin (n + 1),
            IntervalIntegrable (fun t => gradMat G (Bt x t) i j) volume 0 1 := fun x hx i j => by
          have hBt_cont : Continuous (Bt x) :=
            continuous_const.add (continuous_id.smul continuous_const)
          have hcont : ContinuousOn (fun t => gradMat G (Bt x t) i j) (uIcc 0 1) := by
            refine (ContinuousLinearMap.apply ℝ ℝ
              (basisBilin i j)).continuous.comp_continuousOn ?_
            exact (hG.continuousOn_fderiv_of_isOpen hU (by norm_num)).comp hBt_cont.continuousOn
              fun t ht => hBδ_cl (hBt_mem x hx t (by rwa [Set.uIcc_of_le zero_le_one] at ht))
          exact hcont.intervalIntegrable
        refine ⟨a, diffQuot g e h, ?_, ?_, ?_, ?_⟩
        · rw [uniformlyEllipticOn_iff]
          refine ⟨hlam, hlamLam, fun x hx => ⟨fun ξ => ?_, fun η ξ => ?_⟩⟩
          · have hqf : (a x).toQuadraticForm' ξ =
                ∫ t in (0 : ℝ)..1, (gradMat G (Bt x t)).toQuadraticForm' ξ := by
              simp only [Matrix.toQuadraticForm'_apply, dotProduct, Matrix.mulVec,
                a, Matrix.of_apply]
              have h1 : ∀ i : Fin (n + 1),
                  ξ i * ∑ j : Fin (n + 1), (∫ t in (0 : ℝ)..1, gradMat G (Bt x t) i j) * ξ j =
                  ∫ t in (0 : ℝ)..1, ξ i * ∑ j : Fin (n + 1), gradMat G (Bt x t) i j * ξ j := by
                intro i
                have h2 : (∑ j : Fin (n + 1), (∫ t in (0 : ℝ)..1, gradMat G (Bt x t) i j) * ξ j) =
                    ∫ t in (0 : ℝ)..1, ∑ j : Fin (n + 1), gradMat G (Bt x t) i j * ξ j := by
                  rw [intervalIntegral.integral_finsetSum]
                  · exact Finset.sum_congr rfl fun j _ =>
                      (intervalIntegral.integral_mul_const _ _).symm
                  · exact fun j _ => (hgrad_int x hx i j).mul_const (ξ j)
                rw [h2, ← intervalIntegral.integral_const_mul]
              simp_rw [h1]
              rw [← intervalIntegral.integral_finsetSum]
              intro i _
              have hi : IntervalIntegrable
                  (fun t => ∑ j : Fin (n + 1), gradMat G (Bt x t) i j * ξ j) volume 0 1 := by
                have hfun : (fun t => ∑ j : Fin (n + 1), gradMat G (Bt x t) i j * ξ j) =
                    ∑ j : Fin (n + 1), fun t => gradMat G (Bt x t) i j * ξ j := by
                  funext t; simp [Finset.sum_apply]
                rw [hfun]
                exact IntervalIntegrable.sum _ fun j _ => (hgrad_int x hx i j).mul_const (ξ j)
              exact hi.const_mul (ξ i)
            rw [hqf]
            have hconst : lam * ‖ξ‖ ^ 2 = ∫ _t in (0 : ℝ)..1, lam * ‖ξ‖ ^ 2 := by simp
            rw [hconst]
            refine intervalIntegral.integral_mono_on zero_le_one intervalIntegrable_const ?_
              fun t ht => (hG_ell (Bt x t) (hBδ_cl (hBt_mem x hx t ht))).1 ξ
            have hqfun : (fun t => (gradMat G (Bt x t)).toQuadraticForm' ξ) =
                ∑ i : Fin (n + 1), fun t =>
                  ξ i * ∑ j : Fin (n + 1), gradMat G (Bt x t) i j * ξ j := by
              funext t
              simp [Matrix.toQuadraticForm'_apply, dotProduct, Matrix.mulVec, Finset.sum_apply]
            rw [hqfun]
            refine IntervalIntegrable.sum _ fun i _ => ?_
            have hi : IntervalIntegrable
                (fun t => ∑ j : Fin (n + 1), gradMat G (Bt x t) i j * ξ j) volume 0 1 := by
              have hfun : (fun t => ∑ j : Fin (n + 1), gradMat G (Bt x t) i j * ξ j) =
                  ∑ j : Fin (n + 1), fun t => gradMat G (Bt x t) i j * ξ j := by
                funext t; simp [Finset.sum_apply]
              rw [hfun]
              exact IntervalIntegrable.sum _ fun j _ => (hgrad_int x hx i j).mul_const (ξ j)
            exact hi.const_mul (ξ i)
          · have hbil : η ⬝ᵥ (a x *ᵥ ξ) =
                ∫ t in (0 : ℝ)..1, η ⬝ᵥ (gradMat G (Bt x t) *ᵥ ξ) := by
              simp only [dotProduct, Matrix.mulVec, a, Matrix.of_apply]
              have h1 : ∀ i : Fin (n + 1),
                  η i * ∑ j : Fin (n + 1), (∫ t in (0 : ℝ)..1, gradMat G (Bt x t) i j) * ξ j =
                  ∫ t in (0 : ℝ)..1, η i * ∑ j : Fin (n + 1), gradMat G (Bt x t) i j * ξ j := by
                intro i
                have h2 : (∑ j : Fin (n + 1), (∫ t in (0 : ℝ)..1, gradMat G (Bt x t) i j) * ξ j) =
                    ∫ t in (0 : ℝ)..1, ∑ j : Fin (n + 1), gradMat G (Bt x t) i j * ξ j := by
                  rw [intervalIntegral.integral_finsetSum]
                  · exact Finset.sum_congr rfl fun j _ =>
                      (intervalIntegral.integral_mul_const _ _).symm
                  · exact fun j _ => (hgrad_int x hx i j).mul_const (ξ j)
                rw [h2, ← intervalIntegral.integral_const_mul]
              simp_rw [h1]
              rw [← intervalIntegral.integral_finsetSum]
              intro i _
              have hi : IntervalIntegrable
                  (fun t => ∑ j : Fin (n + 1), gradMat G (Bt x t) i j * ξ j) volume 0 1 := by
                have hfun : (fun t => ∑ j : Fin (n + 1), gradMat G (Bt x t) i j * ξ j) =
                    ∑ j : Fin (n + 1), fun t => gradMat G (Bt x t) i j * ξ j := by
                  funext t; simp [Finset.sum_apply]
                rw [hfun]
                exact IntervalIntegrable.sum _ fun j _ => (hgrad_int x hx i j).mul_const (ξ j)
              exact hi.const_mul (η i)
            rw [hbil, ← Real.norm_eq_abs]
            simpa only [sub_zero, abs_one, mul_one] using
              intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
                (C := Lam * ‖η‖ * ‖ξ‖) fun t ht => by
                  rw [Set.uIoc_of_le zero_le_one] at ht
                  rw [Real.norm_eq_abs]
                  exact (hG_ell (Bt x t) (hBδ_cl (hBt_mem x hx t ⟨ht.1.le, ht.2⟩))).2 η ξ
        · intro i j
          refine holderOnWith_of_norm_le fun x hx y hy => ?_
          have hsub : a x i j - a y i j =
              ∫ t in (0 : ℝ)..1, (gradMat G (Bt x t) i j - gradMat G (Bt y t) i j) := by
            simp only [a, Matrix.of_apply]
            exact (intervalIntegral.integral_sub (hgrad_int x hx i j) (hgrad_int y hy i j)).symm
          rw [hsub, Real.coe_toNNReal _ (by positivity)]
          have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
            (C := LG * (V : ℝ) * ‖x - y‖ ^ (α : ℝ)) fun t ht => by
              rw [Set.uIoc_of_le zero_le_one] at ht
              have ht01 : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2⟩
              have hdiff_G : ‖gradMat G (Bt x t) i j - gradMat G (Bt y t) i j‖ ≤
                  LG * ‖Bt x t - Bt y t‖ := by
                have hEq : gradMat G (Bt x t) i j - gradMat G (Bt y t) i j =
                    (_root_.fderiv ℝ G (Bt x t) - _root_.fderiv ℝ G (Bt y t)) (basisBilin i j) := by
                  simp [gradMat_apply]
                rw [hEq]
                calc ‖(_root_.fderiv ℝ G (Bt x t) - _root_.fderiv ℝ G (Bt y t))
                        (basisBilin i j)‖
                    ≤ ‖_root_.fderiv ℝ G (Bt x t) - _root_.fderiv ℝ G (Bt y t)‖ *
                        ‖basisBilin i j‖ := ContinuousLinearMap.le_opNorm _ _
                  _ ≤ ‖_root_.fderiv ℝ G (Bt x t) - _root_.fderiv ℝ G (Bt y t)‖ * 1 :=
                      mul_le_mul_of_nonneg_left (norm_basisBilin_le i j) (norm_nonneg _)
                  _ ≤ LG * ‖Bt x t - Bt y t‖ := by
                      rw [mul_one]
                      exact hDG_lip (Bt x t) (hBt_mem x hx t ht01) (Bt y t) (hBt_mem y hy t ht01)
              have hdiff_B : ‖Bt x t - Bt y t‖ ≤ (V : ℝ) * ‖x - y‖ ^ (α : ℝ) := by
                have hrearr : Bt x t - Bt y t =
                    (1 - t) • (_root_.fderiv ℝ (_root_.fderiv ℝ u) x -
                      _root_.fderiv ℝ (_root_.fderiv ℝ u) y) +
                    t • (_root_.fderiv ℝ (_root_.fderiv ℝ u) (x + h • e) -
                      _root_.fderiv ℝ (_root_.fderiv ℝ u) (y + h • e)) := by
                  simp only [Bt]; module
                rw [hrearr]
                have hsub_r1 : ball x₀ (2 * r + h₀) ⊆ closedBall x₀ r₁ :=
                  (ball_subset_ball (by simp only [r, h₀]; linarith [min_le_left r₁ r₂])).trans
                    ball_subset_closedBall
                have h1 := holderOnWith_norm_le hV' (hsub_r1 (hmem_x x hx)) (hsub_r1 (hmem_x y hy))
                have h2 := holderOnWith_norm_le hV' (hsub_r1 (hmem_xh x hx))
                  (hsub_r1 (hmem_xh y hy))
                rw [add_sub_add_right_eq_sub] at h2
                calc ‖(1 - t) • (_root_.fderiv ℝ (_root_.fderiv ℝ u) x -
                          _root_.fderiv ℝ (_root_.fderiv ℝ u) y) +
                        t • (_root_.fderiv ℝ (_root_.fderiv ℝ u) (x + h • e) -
                          _root_.fderiv ℝ (_root_.fderiv ℝ u) (y + h • e))‖
                    ≤ ‖(1 - t) • (_root_.fderiv ℝ (_root_.fderiv ℝ u) x -
                          _root_.fderiv ℝ (_root_.fderiv ℝ u) y)‖ +
                      ‖t • (_root_.fderiv ℝ (_root_.fderiv ℝ u) (x + h • e) -
                          _root_.fderiv ℝ (_root_.fderiv ℝ u) (y + h • e))‖ := norm_add_le _ _
                  _ = (1 - t) * ‖_root_.fderiv ℝ (_root_.fderiv ℝ u) x -
                          _root_.fderiv ℝ (_root_.fderiv ℝ u) y‖ +
                      t * ‖_root_.fderiv ℝ (_root_.fderiv ℝ u) (x + h • e) -
                          _root_.fderiv ℝ (_root_.fderiv ℝ u) (y + h • e)‖ := by
                        rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith [ht01.2]),
                          Real.norm_of_nonneg ht01.1]
                  _ ≤ (1 - t) * ((V : ℝ) * ‖x - y‖ ^ (α : ℝ)) +
                      t * ((V : ℝ) * ‖x - y‖ ^ (α : ℝ)) :=
                        add_le_add (mul_le_mul_of_nonneg_left h1 (by linarith [ht01.2]))
                          (mul_le_mul_of_nonneg_left h2 ht01.1)
                  _ = (V : ℝ) * ‖x - y‖ ^ (α : ℝ) := by ring
              calc ‖gradMat G (Bt x t) i j - gradMat G (Bt y t) i j‖
                  ≤ LG * ‖Bt x t - Bt y t‖ := hdiff_G
                _ ≤ LG * ((V : ℝ) * ‖x - y‖ ^ (α : ℝ)) := mul_le_mul_of_nonneg_left hdiff_B hLG
                _ = LG * (V : ℝ) * ‖x - y‖ ^ (α : ℝ) := by ring
          simpa only [sub_zero, abs_one, mul_one] using hbd
        · exact (holderOnWith_diffQuot_of_holderOnWith_fderiv hpos he (by linarith)
            (by linarith : 2 * r + h₀ / 2 < 2 * r + h₀)
            ((hg.of_le (by norm_num)).mono hball_sub) hKg).mono ball_subset_closedBall
        · intro x hx
          have hftc := sub_eq_integral_fderiv_bilin hU (hG.of_le (by norm_num)) hBδ_cl
            (hball_map x (hmem_x x hx)) (hball_map (x + h • e) (hmem_xh x hx))
          rw [hpde (x + h • e) (hball_sub (hmem_xh x hx)),
            hpde x (hball_sub (hmem_x x hx))] at hftc
          have hD2_dq := fderiv_fderiv_diffQuot_eq hpos hx he
            (hu.mono ((ball_subset_ball (by linarith)).trans hball_sub))
          have hdiff_H : _root_.fderiv ℝ (_root_.fderiv ℝ u) (x + h • e) -
              _root_.fderiv ℝ (_root_.fderiv ℝ u) x =
              h • _root_.fderiv ℝ (_root_.fderiv ℝ (diffQuot u e h)) x := by
            rw [hD2_dq, smul_inv_smul₀ hpos.ne']
          have hsum_eq : ∀ t : ℝ,
              _root_.fderiv ℝ G (Bt x t)
                (_root_.fderiv ℝ (_root_.fderiv ℝ u) (x + h • e) -
                  _root_.fderiv ℝ (_root_.fderiv ℝ u) x) =
              h * ∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
                gradMat G (Bt x t) i j *
                  _root_.fderiv ℝ (_root_.fderiv ℝ (diffQuot u e h)) x
                    (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := fun t => by
            rw [hdiff_H, map_smul, smul_eq_mul, fderiv_bilin_eq_sum_gradMat]
          have hint_eq : ∫ t in (0 : ℝ)..1,
              _root_.fderiv ℝ G (Bt x t)
                (_root_.fderiv ℝ (_root_.fderiv ℝ u) (x + h • e) -
                  _root_.fderiv ℝ (_root_.fderiv ℝ u) x) =
              h * ∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
                a x i j * _root_.fderiv ℝ (_root_.fderiv ℝ (diffQuot u e h)) x
                  (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
            simp_rw [hsum_eq, intervalIntegral.integral_const_mul]
            congr 1
            rw [intervalIntegral.integral_finsetSum]
            · refine Finset.sum_congr rfl fun i _ => ?_
              rw [intervalIntegral.integral_finsetSum]
              · refine Finset.sum_congr rfl fun j _ => ?_
                rw [intervalIntegral.integral_mul_const]; rfl
              · exact fun j _ => (hgrad_int x hx i j).mul_const _
            · intro i _
              have hfun : (fun t => ∑ j : Fin (n + 1), gradMat G (Bt x t) i j *
                    _root_.fderiv ℝ (_root_.fderiv ℝ (diffQuot u e h)) x
                      (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) =
                  ∑ j : Fin (n + 1), fun t => gradMat G (Bt x t) i j *
                    _root_.fderiv ℝ (_root_.fderiv ℝ (diffQuot u e h)) x
                      (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
                funext t; simp [Finset.sum_apply]
              rw [hfun]
              exact IntervalIntegrable.sum _ fun j _ => (hgrad_int x hx i j).mul_const _
          rw [hint_eq] at hftc
          simp only [smul_eq_mul]
          rw [diffQuot, hftc, mul_div_cancel_left₀ _ hpos.ne'])
    have hr2 : 2 * (r / 4) = r / 2 := by ring
    rw [hr2]
    exact hboot
  refine ⟨?_, fun x₀ hx₀ => ?_⟩
  · refine contDiffOn_of_locally_contDiffOn fun x₀ hx₀ => ?_
    obtain ⟨r, hr, hsub, hpart⟩ := hloc x₀ hx₀
    have hcd3 : ContDiffOn ℝ 3 u (ball x₀ r) :=
      contDiffOn_succ_of_partial_contDiffOn (m := 2) isOpen_ball
        ((hu.of_le (by norm_num)).mono (ball_subset_closedBall.trans hsub))
        (fun i => (hpart i).1.mono (ball_subset_ball (by linarith)))
    exact ⟨ball x₀ r, isOpen_ball, mem_ball_self hr, hcd3.mono inter_subset_right⟩
  · obtain ⟨r, hr, hsub, hpart⟩ := hloc x₀ hx₀
    exact ⟨r, hr, hsub, fun i => (hpart i).2⟩

private theorem holderOnWith_sub_real {α : ℝ≥0} {f g : E → ℝ} {s : Set E} {Kf Kg : ℝ≥0}
    (hf : HolderOnWith Kf α f s) (hg : HolderOnWith Kg α g s) :
    HolderOnWith (Kf + Kg) α (fun x => f x - g x) s :=
  holderOnWith_of_norm_le fun x hx y hy => by
    have hrearr : (f x - g x) - (f y - g y) = (f x - f y) - (g x - g y) := by ring
    rw [hrearr]
    calc ‖(f x - f y) - (g x - g y)‖ ≤ ‖f x - f y‖ + ‖g x - g y‖ := norm_sub_le _ _
      _ ≤ (Kf : ℝ) * ‖x - y‖ ^ (α : ℝ) + (Kg : ℝ) * ‖x - y‖ ^ (α : ℝ) :=
          add_le_add (holderOnWith_norm_le hf hx hy) (holderOnWith_norm_le hg hx hy)
      _ = ((Kf + Kg : ℝ≥0) : ℝ) * ‖x - y‖ ^ (α : ℝ) := by push_cast; ring

private theorem holderOnWith_sum_real {ι : Type*} {α : ℝ≥0} (t : Finset ι) {f : ι → E → ℝ}
    {s : Set E} {K : ι → ℝ≥0} (hf : ∀ i ∈ t, HolderOnWith (K i) α (f i) s) :
    HolderOnWith (∑ i ∈ t, K i) α (fun x => ∑ i ∈ t, f i x) s :=
  holderOnWith_of_norm_le fun x hx y hy => by
    rw [← Finset.sum_sub_distrib]
    calc ‖∑ i ∈ t, (f i x - f i y)‖ ≤ ∑ i ∈ t, ‖f i x - f i y‖ := norm_sum_le _ _
      _ ≤ ∑ i ∈ t, (K i : ℝ) * ‖x - y‖ ^ (α : ℝ) :=
          Finset.sum_le_sum fun i hi => holderOnWith_norm_le (hf i hi) hx hy
      _ = ((∑ i ∈ t, K i : ℝ≥0) : ℝ) * ‖x - y‖ ^ (α : ℝ) := by
          rw [← Finset.sum_mul, NNReal.coe_sum]

private theorem holderOnWith_mul_real {α : ℝ≥0} {f g : E → ℝ} {s : Set E} {Kf Kg : ℝ≥0}
    {Mf Mg : ℝ} (hMf0 : 0 ≤ Mf) (hMg0 : 0 ≤ Mg)
    (hMf : ∀ x ∈ s, |f x| ≤ Mf) (hMg : ∀ x ∈ s, |g x| ≤ Mg)
    (hf : HolderOnWith Kf α f s) (hg : HolderOnWith Kg α g s) :
    HolderOnWith (Mf * Kg + Mg * Kf).toNNReal α (fun x => f x * g x) s :=
  holderOnWith_of_norm_le fun x hx y hy => by
    have h1 : |f x - f y| ≤ (Kf : ℝ) * ‖x - y‖ ^ (α : ℝ) := by
      simpa [Real.norm_eq_abs] using holderOnWith_norm_le hf hx hy
    have h2 : |g x - g y| ≤ (Kg : ℝ) * ‖x - y‖ ^ (α : ℝ) := by
      simpa [Real.norm_eq_abs] using holderOnWith_norm_le hg hx hy
    have hrearr : f x * g x - f y * g y = f x * (g x - g y) + (f x - f y) * g y := by ring
    rw [hrearr, Real.norm_eq_abs, Real.coe_toNNReal _ (by positivity)]
    calc |f x * (g x - g y) + (f x - f y) * g y|
        ≤ |f x * (g x - g y)| + |(f x - f y) * g y| := abs_add_le _ _
      _ = |f x| * |g x - g y| + |f x - f y| * |g y| := by rw [abs_mul, abs_mul]
      _ ≤ Mf * ((Kg : ℝ) * ‖x - y‖ ^ (α : ℝ)) + ((Kf : ℝ) * ‖x - y‖ ^ (α : ℝ)) * Mg :=
          add_le_add (mul_le_mul (hMf x hx) h2 (abs_nonneg _) hMf0)
            (mul_le_mul h1 (hMg y hy) (abs_nonneg _) (by positivity))
      _ = (Mf * (Kg : ℝ) + Mg * (Kf : ℝ)) * ‖x - y‖ ^ (α : ℝ) := by ring

private theorem abs_diffQuot_le_of_fderiv_le {φ : E → ℝ} {e x₀ : E} {ρ' ρ R h M : ℝ}
    (hpos : 0 < h) (he : ‖e‖ = 1) (hρ'h : ρ' + h ≤ ρ) (hρR : ρ < R)
    (hφ : ContDiffOn ℝ 1 φ (ball x₀ R)) (hM : ∀ y ∈ closedBall x₀ ρ, ‖_root_.fderiv ℝ φ y‖ ≤ M)
    {x : E} (hx : x ∈ closedBall x₀ ρ') :
    |diffQuot φ e h x| ≤ M := by
  rw [diffQuot_eq_integral_fderiv hpos he hρ'h hρR hφ hx, ← Real.norm_eq_abs]
  simpa only [sub_zero, abs_one, mul_one] using
    intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
      (C := M) fun t ht => by
        rw [Set.uIoc_of_le zero_le_one] at ht
        have hmem : x + (t * h) • e ∈ closedBall x₀ ρ := by
          rw [mem_closedBall, dist_eq_norm] at hx ⊢
          have htri : ‖x + (t * h) • e - x₀‖ ≤ ‖x - x₀‖ + ‖(t * h) • e‖ := by
            simpa [add_sub_right_comm] using norm_add_le (x - x₀) ((t * h) • e)
          rw [norm_smul, Real.norm_of_nonneg (mul_nonneg ht.1.le hpos.le), he, mul_one] at htri
          nlinarith [ht.2]
        calc ‖_root_.fderiv ℝ φ (x + (t * h) • e) e‖
            ≤ ‖_root_.fderiv ℝ φ (x + (t * h) • e)‖ * ‖e‖ := ContinuousLinearMap.le_opNorm _ e
          _ ≤ M := by rw [he, mul_one]; exact hM _ hmem

/-- **`C^{2,α} → C^4` interior regularity bootstrap for smooth nonlinear uniformly elliptic
equations.** If `u ∈ C^{2,α}_{loc}(Ω)` solves `G(D²u) = g` on an open set `Ω` with `G ∈ C³(U)`
uniformly elliptic on an open set `U ⊇ D²u(Ω)` and `g ∈ C³(Ω)`, then `u ∈ C⁴(Ω)`. -/
theorem contDiffOn_four_of_nonlinear_elliptic {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1)
    {Ω : Set E} {U : Set Bilin} {G : Bilin → ℝ} {g u : E → ℝ} {lam Lam : ℝ}
    (hΩ : IsOpen Ω) (hU : IsOpen U) (hG : ContDiffOn ℝ 3 G U)
    (hlam : 0 < lam) (hlamLam : lam ≤ Lam)
    (hG_ell : ∀ B ∈ U, (∀ ξ : E, lam * ‖ξ‖ ^ 2 ≤ (gradMat G B).toQuadraticForm' ξ) ∧
      (∀ η ξ : E, |η ⬝ᵥ (gradMat G B *ᵥ ξ)| ≤ Lam * ‖η‖ * ‖ξ‖))
    (hg : ContDiffOn ℝ 3 g Ω) (hu : ContDiffOn ℝ 2 u Ω)
    (hu_img : ∀ x ∈ Ω, _root_.fderiv ℝ (_root_.fderiv ℝ u) x ∈ U)
    (hu_hol : ∀ x₀ ∈ Ω, ∃ r > 0, closedBall x₀ r ⊆ Ω ∧
      ∃ V : ℝ≥0, HolderOnWith V α (iteratedFDeriv ℝ 2 u) (closedBall x₀ r))
    (hpde : ∀ x ∈ Ω, G (_root_.fderiv ℝ (_root_.fderiv ℝ u) x) = g x) :
    ContDiffOn ℝ 4 u Ω := by
  obtain ⟨hu3, hu3_hol⟩ := contDiffOn_three_and_partial_holder_of_nonlinear_elliptic hα hα1
    hΩ hU (hG.of_le (by norm_num)) hlam hlamLam hG_ell (hg.of_le (by norm_num)) hu hu_img
    hu_hol hpde
  let A : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := fun x =>
    gradMat G (_root_.fderiv ℝ (_root_.fderiv ℝ u) x)
  have hD2_c1 : ContDiffOn ℝ 1 (_root_.fderiv ℝ (_root_.fderiv ℝ u)) Ω :=
    (hu3.fderiv_of_isOpen hΩ (m := 2) (by norm_num)).fderiv_of_isOpen hΩ (m := 1) (by norm_num)
  have hdiff_pde : ∀ (m : Fin (n + 1)) (x : E), x ∈ Ω →
      ∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
        A x i j * _root_.fderiv ℝ (_root_.fderiv ℝ (fun y => _root_.fderiv ℝ u y
          (EuclideanSpace.single m 1))) x
            (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) =
        _root_.fderiv ℝ g x (EuclideanSpace.single m 1) := by
    intro m x hx
    have hGd := ((hG.contDiffAt (hU.mem_nhds (hu_img x hx))).differentiableAt
      (by norm_num)).hasFDerivAt
    have hD2d := ((hD2_c1.contDiffAt (hΩ.mem_nhds hx)).differentiableAt one_ne_zero).hasFDerivAt
    have hcomp : HasFDerivAt (fun y => G (_root_.fderiv ℝ (_root_.fderiv ℝ u) y))
        ((_root_.fderiv ℝ G (_root_.fderiv ℝ (_root_.fderiv ℝ u) x)).comp
          (_root_.fderiv ℝ (_root_.fderiv ℝ (_root_.fderiv ℝ u)) x)) x :=
      hGd.comp x hD2d
    have hg' : HasFDerivAt g (_root_.fderiv ℝ g x) x :=
      ((hg.contDiffAt (hΩ.mem_nhds hx)).differentiableAt (by norm_num)).hasFDerivAt
    have hev : (fun y => G (_root_.fderiv ℝ (_root_.fderiv ℝ u) y)) =ᶠ[𝓝 x] g :=
      Filter.eventually_of_mem (hΩ.mem_nhds hx) hpde
    have hfEq := hcomp.fderiv.symm.trans (hev.fderiv_eq.trans hg'.fderiv)
    have happ := congrArg (fun L : E →L[ℝ] ℝ => L (EuclideanSpace.single m 1)) hfEq
    simp only [ContinuousLinearMap.comp_apply] at happ
    rw [fderiv_fderiv_partial_eq_fderiv_fderiv_fderiv hΩ hu3 hx (EuclideanSpace.single m 1)]
    rw [← fderiv_bilin_eq_sum_gradMat]
    exact happ
  refine contDiffOn_succ_of_partial_contDiffOn (m := 3) hΩ (hu.of_le (by norm_num)) fun m => ?_
  let vm : E → ℝ := fun x => _root_.fderiv ℝ u x (EuclideanSpace.single m 1)
  have hvm_c2 : ContDiffOn ℝ 2 vm Ω :=
    (hu3.fderiv_of_isOpen hΩ (m := 2) (by norm_num)).clm_apply contDiffOn_const
  refine contDiffOn_of_locally_contDiffOn fun x₀ hx₀ => ?_
  obtain ⟨r₁, hr₁, hr₁Ω, hpart_hol⟩ := hu3_hol x₀ hx₀
  choose H hH using hpart_hol
  set r : ℝ := r₁ / 4
  have hr : 0 < r := by positivity
  set h₀ : ℝ := r₁ / 4
  have hh₀ : 0 < h₀ := by positivity
  have hball_sub : ball x₀ (2 * r + h₀) ⊆ Ω := fun x hx =>
    hr₁Ω (ball_subset_closedBall (ball_subset_ball (by simp only [r, h₀]; linarith) hx))
  have hcl_sub : closedBall x₀ (2 * r + h₀ / 2) ⊆ ball x₀ (2 * r + h₀) :=
    closedBall_subset_ball (by linarith)
  have hQ_hol : HolderOnWith (∑ l : Fin (n + 1), H l) α
      (_root_.fderiv ℝ (_root_.fderiv ℝ (_root_.fderiv ℝ u))) (closedBall x₀ r₁) :=
    holderOnWith_of_norm_le fun x hx y hy =>
      ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => by
        have hv : v = ∑ l : Fin (n + 1), v l • EuclideanSpace.single l (1 : ℝ) := by
          ext k; simp [Pi.single_apply]
        conv_lhs => rw [hv]
        simp only [map_sum, map_smul]
        calc ‖∑ l : Fin (n + 1), v l •
                (_root_.fderiv ℝ (_root_.fderiv ℝ (_root_.fderiv ℝ u)) x -
                _root_.fderiv ℝ (_root_.fderiv ℝ (_root_.fderiv ℝ u)) y)
                  (EuclideanSpace.single l 1)‖
            ≤ ∑ l : Fin (n + 1), ‖v l •
                (_root_.fderiv ℝ (_root_.fderiv ℝ (_root_.fderiv ℝ u)) x -
                _root_.fderiv ℝ (_root_.fderiv ℝ (_root_.fderiv ℝ u)) y)
                  (EuclideanSpace.single l 1)‖ := norm_sum_le _ _
          _ ≤ ∑ l : Fin (n + 1), (H l : ℝ) * ‖x - y‖ ^ (α : ℝ) * ‖v‖ := by
              refine Finset.sum_le_sum fun l _ => ?_
              rw [norm_smul, Real.norm_eq_abs]
              have hvl : |v l| ≤ ‖v‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v l
              have hsub_eq : (_root_.fderiv ℝ (_root_.fderiv ℝ (_root_.fderiv ℝ u)) x -
                  _root_.fderiv ℝ (_root_.fderiv ℝ (_root_.fderiv ℝ u)) y)
                    (EuclideanSpace.single l 1) =
                  _root_.fderiv ℝ (_root_.fderiv ℝ (fun z => _root_.fderiv ℝ u z
                    (EuclideanSpace.single l 1))) x -
                  _root_.fderiv ℝ (_root_.fderiv ℝ (fun z => _root_.fderiv ℝ u z
                    (EuclideanSpace.single l 1))) y := by
                change _root_.fderiv ℝ (_root_.fderiv ℝ (_root_.fderiv ℝ u)) x
                    (EuclideanSpace.single l 1) -
                  _root_.fderiv ℝ (_root_.fderiv ℝ (_root_.fderiv ℝ u)) y
                    (EuclideanSpace.single l 1) = _
                rw [fderiv_fderiv_partial_eq_fderiv_fderiv_fderiv hΩ hu3 (hr₁Ω hx),
                  fderiv_fderiv_partial_eq_fderiv_fderiv_fderiv hΩ hu3 (hr₁Ω hy)]
              rw [hsub_eq]
              have hHl := holderOnWith_norm_le
                ((holderOnWith_fderiv_fderiv_iff_iteratedFDeriv_two _).2 (hH l)) hx hy
              calc |v l| * ‖_root_.fderiv ℝ (_root_.fderiv ℝ (fun z => _root_.fderiv ℝ u z
                      (EuclideanSpace.single l 1))) x -
                    _root_.fderiv ℝ (_root_.fderiv ℝ (fun z => _root_.fderiv ℝ u z
                      (EuclideanSpace.single l 1))) y‖
                  ≤ ‖v‖ * ((H l : ℝ) * ‖x - y‖ ^ (α : ℝ)) :=
                    mul_le_mul hvl hHl (norm_nonneg _) (norm_nonneg v)
                _ = (H l : ℝ) * ‖x - y‖ ^ (α : ℝ) * ‖v‖ := by ring
          _ = ((∑ l : Fin (n + 1), H l : ℝ≥0) : ℝ) * ‖x - y‖ ^ (α : ℝ) * ‖v‖ := by
              rw [← Finset.sum_mul, ← Finset.sum_mul, NNReal.coe_sum]
  have hQ_cont : ContinuousOn (_root_.fderiv ℝ (_root_.fderiv ℝ (_root_.fderiv ℝ u)))
      (closedBall x₀ (2 * r + h₀ / 2)) :=
    (hD2_c1.continuousOn_fderiv_of_isOpen hΩ le_rfl).mono (hcl_sub.trans hball_sub)
  obtain ⟨MQ₀, hMQ₀⟩ :=
    (isCompact_closedBall x₀ (2 * r + h₀ / 2)).exists_bound_of_continuousOn hQ_cont
  set MQ : ℝ := max MQ₀ 0
  have hMQ_nn : 0 ≤ MQ := le_max_right MQ₀ 0
  have hQ_bd : ∀ x ∈ closedBall x₀ (2 * r + h₀ / 2),
      ‖_root_.fderiv ℝ (_root_.fderiv ℝ (_root_.fderiv ℝ u)) x‖ ≤ MQ := fun x hx =>
    (hMQ₀ x hx).trans (le_max_left MQ₀ 0)
  have hAij_reg : ∀ i j : Fin (n + 1),
      ContDiffOn ℝ 1 (fun x => A x i j) (ball x₀ (2 * r + h₀)) ∧
      (∃ K : ℝ≥0, HolderOnWith K α (fun x => A x i j) (closedBall x₀ (2 * r + h₀ / 2))) ∧
      (∃ KD : ℝ≥0, HolderOnWith KD α (_root_.fderiv ℝ (fun x => A x i j))
        (closedBall x₀ (2 * r + h₀ / 2))) ∧
      (∃ MD : ℝ, 0 ≤ MD ∧ ∀ y ∈ closedBall x₀ (2 * r + h₀ / 2),
        ‖_root_.fderiv ℝ (fun x => A x i j) y‖ ≤ MD) := by
    intro i j
    have hG1 : ContDiffOn ℝ 2 (_root_.fderiv ℝ G) U :=
      hG.fderiv_of_isOpen hU (m := 2) (by norm_num)
    have hGij : ContDiffOn ℝ 2 (fun B => gradMat G B i j) U :=
      (ContinuousLinearMap.apply ℝ ℝ (basisBilin i j)).contDiff.comp_contDiffOn hG1
    have hAij_c1 : ContDiffOn ℝ 1 (fun x => A x i j) (ball x₀ (2 * r + h₀)) :=
      (hGij.of_le (by norm_num)).comp (hD2_c1.mono hball_sub) fun x hx => hu_img x (hball_sub hx)
    obtain ⟨Kij, hKij⟩ := exists_holderOnWith_of_contDiffOn_one_closedBall
      (ρ := 2 * r + h₀ / 2) hα1.le (by positivity) (by linarith) hAij_c1
    let P : E → Bilin →L[ℝ] ℝ := fun x =>
      _root_.fderiv ℝ (fun B => gradMat G B i j) (_root_.fderiv ℝ (_root_.fderiv ℝ u) x)
    have hP_c1 : ContDiffOn ℝ 1 P (ball x₀ (2 * r + h₀)) :=
      (hGij.fderiv_of_isOpen hU (m := 1) (by norm_num)).comp (hD2_c1.mono hball_sub)
        fun x hx => hu_img x (hball_sub hx)
    obtain ⟨KP, hKP⟩ := exists_holderOnWith_of_contDiffOn_one_closedBall
      (ρ := 2 * r + h₀ / 2) hα1.le (by positivity) (by linarith) hP_c1
    obtain ⟨MP₀, hMP₀⟩ := (isCompact_closedBall x₀ (2 * r + h₀ / 2)).exists_bound_of_continuousOn
      (hP_c1.continuousOn.mono hcl_sub)
    set MP : ℝ := max MP₀ 0
    have hMP_nn : 0 ≤ MP := le_max_right MP₀ 0
    have hP_bd : ∀ x ∈ closedBall x₀ (2 * r + h₀ / 2), ‖P x‖ ≤ MP := fun x hx =>
      (hMP₀ x hx).trans (le_max_left MP₀ 0)
    have hfderiv_Aij : ∀ x ∈ ball x₀ (2 * r + h₀),
        _root_.fderiv ℝ (fun y => A y i j) x =
          (P x).comp (_root_.fderiv ℝ (_root_.fderiv ℝ (_root_.fderiv ℝ u)) x) := fun x hx => by
      have hd1 := ((hGij.contDiffAt (hU.mem_nhds (hu_img x (hball_sub hx)))).differentiableAt
        (by norm_num)).hasFDerivAt
      have hd2 := ((hD2_c1.contDiffAt (hΩ.mem_nhds (hball_sub hx))).differentiableAt
        one_ne_zero).hasFDerivAt
      exact (hd1.comp x hd2).fderiv
    have hKD : HolderOnWith ((KP : ℝ) * MQ + MP * ((∑ l : Fin (n + 1), H l : ℝ≥0) : ℝ)).toNNReal α
        (_root_.fderiv ℝ (fun x => A x i j)) (closedBall x₀ (2 * r + h₀ / 2)) :=
      holderOnWith_of_norm_le fun x hx y hy => by
        rw [hfderiv_Aij x (hcl_sub hx), hfderiv_Aij y (hcl_sub hy),
          Real.coe_toNNReal _ (by positivity)]
        set Qx := _root_.fderiv ℝ (_root_.fderiv ℝ (_root_.fderiv ℝ u)) x
        set Qy := _root_.fderiv ℝ (_root_.fderiv ℝ (_root_.fderiv ℝ u)) y
        have hrearr : (P x).comp Qx - (P y).comp Qy =
            (P x - P y).comp Qx + (P y).comp (Qx - Qy) := by ext v; simp
        have h1 := holderOnWith_norm_le hKP hx hy
        have hsub_r1 : closedBall x₀ (2 * r + h₀ / 2) ⊆ closedBall x₀ r₁ :=
          closedBall_subset_closedBall (by simp only [r, h₀]; linarith)
        have h2 := holderOnWith_norm_le hQ_hol (hsub_r1 hx) (hsub_r1 hy)
        rw [hrearr]
        calc ‖(P x - P y).comp Qx + (P y).comp (Qx - Qy)‖
            ≤ ‖(P x - P y).comp Qx‖ + ‖(P y).comp (Qx - Qy)‖ := norm_add_le _ _
          _ ≤ ‖P x - P y‖ * ‖Qx‖ + ‖P y‖ * ‖Qx - Qy‖ :=
              add_le_add (ContinuousLinearMap.opNorm_comp_le _ _)
                (ContinuousLinearMap.opNorm_comp_le _ _)
          _ ≤ ((KP : ℝ) * ‖x - y‖ ^ (α : ℝ)) * MQ +
                MP * (((∑ l, H l : ℝ≥0) : ℝ) * ‖x - y‖ ^ (α : ℝ)) :=
              add_le_add (mul_le_mul h1 (hQ_bd x hx) (norm_nonneg _) (by positivity))
                (mul_le_mul (hP_bd y hy) h2 (norm_nonneg _) hMP_nn)
          _ = ((KP : ℝ) * MQ + MP * ((∑ l, H l : ℝ≥0) : ℝ)) * ‖x - y‖ ^ (α : ℝ) := by ring
    refine ⟨hAij_c1, ⟨Kij, hKij⟩, ⟨_, hKD⟩, MP * MQ, mul_nonneg hMP_nn hMQ_nn, fun y hy => ?_⟩
    rw [hfderiv_Aij y (hcl_sub hy)]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul (hP_bd y hy) (hQ_bd y hy) (norm_nonneg _) hMP_nn)
  choose hAij_c1 hKa_ex hKDa_ex hMDa_ex using hAij_reg
  choose Ka_ij hKa_ij using hKa_ex
  choose KDa_ij hKDa_ij using hKDa_ex
  choose MDa_ij hMDa_ij using hMDa_ex
  set Ka : ℝ≥0 := ∑ i : Fin (n + 1), ∑ j : Fin (n + 1), Ka_ij i j
  let fm : E → ℝ := fun x => _root_.fderiv ℝ g x (EuclideanSpace.single m 1)
  have hfm_c2 : ContDiffOn ℝ 2 fm (ball x₀ (2 * r + h₀)) :=
    ((hg.mono hball_sub).fderiv_of_isOpen isOpen_ball (m := 2) (by norm_num)).clm_apply
      contDiffOn_const
  obtain ⟨Kfm, hKfm⟩ := exists_holderOnWith_of_contDiffOn_one_closedBall
    (ρ := 2 * r + h₀ / 2) hα1.le (by positivity) (by linarith)
    (hfm_c2.fderiv_of_isOpen isOpen_ball (m := 1) (by norm_num))
  have hD2vm_cont : ContinuousOn (_root_.fderiv ℝ (_root_.fderiv ℝ vm)) (closedBall x₀ (2 * r)) :=
    ((hvm_c2.fderiv_of_isOpen hΩ (m := 1) (by norm_num)).continuousOn_fderiv_of_isOpen hΩ
      le_rfl).mono ((closedBall_subset_ball (by linarith)).trans hball_sub)
  obtain ⟨Mw₀, hMw₀⟩ := (isCompact_closedBall x₀ (2 * r)).exists_bound_of_continuousOn hD2vm_cont
  set Mw : ℝ := max Mw₀ 0
  have hMw_nn : 0 ≤ Mw := le_max_right Mw₀ 0
  have hD2vm_bd : ∀ i j : Fin (n + 1), ∀ x ∈ ball x₀ (2 * r),
      |_root_.fderiv ℝ (_root_.fderiv ℝ vm) x
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)| ≤ Mw := fun i j x hx => by
    rw [← Real.norm_eq_abs]
    calc ‖_root_.fderiv ℝ (_root_.fderiv ℝ vm) x
            (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)‖
        ≤ ‖_root_.fderiv ℝ (_root_.fderiv ℝ vm) x (EuclideanSpace.single i 1)‖ *
            ‖(EuclideanSpace.single j (1 : ℝ) : E)‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ (‖_root_.fderiv ℝ (_root_.fderiv ℝ vm) x‖ *
            ‖(EuclideanSpace.single i (1 : ℝ) : E)‖) *
            ‖(EuclideanSpace.single j (1 : ℝ) : E)‖ :=
          mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
      _ ≤ Mw := by
          simp only [PiLp.norm_single, norm_one, mul_one]
          exact (hMw₀ x (ball_subset_closedBall hx)).trans (le_max_left Mw₀ 0)
  have hD2vm_hol : ∀ i j : Fin (n + 1), HolderOnWith (H m) α
      (fun x => _root_.fderiv ℝ (_root_.fderiv ℝ vm) x
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) (ball x₀ (2 * r)) := fun i j =>
    holderOnWith_of_norm_le fun x hx y hy => by
      have hsub_r1 : ball x₀ (2 * r) ⊆ closedBall x₀ r₁ :=
        (ball_subset_ball (by simp only [r]; linarith)).trans ball_subset_closedBall
      have h1 := holderOnWith_norm_le
        ((holderOnWith_fderiv_fderiv_iff_iteratedFDeriv_two vm).2 (hH m))
        (hsub_r1 hx) (hsub_r1 hy)
      have hsub_eq : _root_.fderiv ℝ (_root_.fderiv ℝ vm) x
            (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) -
          _root_.fderiv ℝ (_root_.fderiv ℝ vm) y
            (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) =
          (_root_.fderiv ℝ (_root_.fderiv ℝ vm) x - _root_.fderiv ℝ (_root_.fderiv ℝ vm) y)
            (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := rfl
      rw [hsub_eq]
      calc ‖(_root_.fderiv ℝ (_root_.fderiv ℝ vm) x - _root_.fderiv ℝ (_root_.fderiv ℝ vm) y)
              (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)‖
          ≤ ‖(_root_.fderiv ℝ (_root_.fderiv ℝ vm) x - _root_.fderiv ℝ (_root_.fderiv ℝ vm) y)
              (EuclideanSpace.single i 1)‖ * ‖(EuclideanSpace.single j (1 : ℝ) : E)‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ (‖_root_.fderiv ℝ (_root_.fderiv ℝ vm) x - _root_.fderiv ℝ (_root_.fderiv ℝ vm) y‖ *
              ‖(EuclideanSpace.single i (1 : ℝ) : E)‖) *
              ‖(EuclideanSpace.single j (1 : ℝ) : E)‖ :=
            mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
        _ ≤ (H m : ℝ) * ‖x - y‖ ^ (α : ℝ) := by
            simp only [PiLp.norm_single, norm_one, mul_one]; exact h1
  set Kf : ℝ≥0 := Kfm + ∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
    (MDa_ij i j * (H m : ℝ) + Mw * (KDa_ij i j : ℝ)).toNNReal
  have hpart_c2 : ∀ k : Fin (n + 1),
      ContDiffOn ℝ 2 (fun x => _root_.fderiv ℝ vm x (EuclideanSpace.single k 1))
        (ball x₀ (r / 2)) := fun k => by
    set e : E := EuclideanSpace.single k 1
    have he : ‖e‖ = 1 := by simp [e, PiLp.norm_single]
    refine (contDiffOn_two_partial_of_diffQuot_pde hα hα1 hr (half_pos hh₀) he
      (hvm_c2.mono ((ball_subset_ball (by linarith)).trans hball_sub))
      (fun ρ hρ => ⟨H m, (hH m).mono (closedBall_subset_closedBall
        (by simp only [r, h₀] at hρ ⊢; linarith))⟩)
      (lam := lam) (Lam := Lam) (Ka := Ka) (Kf := Kf) ?_).1
    intro h hpos hlt
    let ah : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := fun x => A (x + h • e)
    let fh : E → ℝ := fun x => diffQuot fm e h x -
      ∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
        diffQuot (fun y => A y i j) e h x *
          _root_.fderiv ℝ (_root_.fderiv ℝ vm) x
            (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
    have hmem_xh : ∀ x ∈ ball x₀ (2 * r), x + h • e ∈ closedBall x₀ (2 * r + h₀ / 2) :=
      fun x hx => by
        rw [mem_closedBall, dist_eq_norm]
        rw [mem_ball, dist_eq_norm] at hx
        have htri : ‖x + h • e - x₀‖ ≤ ‖x - x₀‖ + ‖h • e‖ := by
          simpa [add_sub_right_comm] using norm_add_le (x - x₀) (h • e)
        rw [norm_smul, Real.norm_of_nonneg hpos.le, he, mul_one] at htri
        linarith
    refine ⟨ah, fh, ?_, ?_, ?_, ?_⟩
    · rw [uniformlyEllipticOn_iff]
      refine ⟨hlam, hlamLam, fun x hx => ?_⟩
      exact hG_ell _ (hu_img (x + h • e) (hball_sub (hcl_sub (hmem_xh x hx))))
    · intro i j x hx y hy
      have hle_sum : (Ka_ij i j : ℝ≥0) ≤ Ka := by
        have h1 : Ka_ij i j ≤ ∑ j' : Fin (n + 1), Ka_ij i j' :=
          Finset.single_le_sum (f := fun j' => Ka_ij i j')
            (fun _ _ => zero_le) (Finset.mem_univ j)
        have h2 : ∑ j' : Fin (n + 1), Ka_ij i j' ≤ Ka :=
          Finset.single_le_sum (f := fun i' => ∑ j', Ka_ij i' j')
            (fun _ _ => zero_le) (Finset.mem_univ i)
        exact h1.trans h2
      have h1 := hKa_ij i j (x + h • e) (hmem_xh x hx) (y + h • e) (hmem_xh y hy)
      rw [edist_dist, edist_dist, dist_eq_norm, dist_eq_norm, add_sub_add_right_eq_sub] at h1
      rw [edist_dist, edist_dist, dist_eq_norm, dist_eq_norm]
      exact h1.trans (mul_le_mul_of_nonneg_right (ENNReal.coe_le_coe.2 hle_sum) bot_le)
    · refine holderOnWith_sub_real ?_ ?_
      · exact (holderOnWith_diffQuot_of_holderOnWith_fderiv hpos he (by linarith)
          (by linarith : 2 * r + h₀ / 2 < 2 * r + h₀) (hfm_c2.of_le (by norm_num)) hKfm).mono
          ball_subset_closedBall
      · refine holderOnWith_sum_real _ fun i _ => holderOnWith_sum_real _ fun j _ => ?_
        refine holderOnWith_mul_real (hMDa_ij i j).1 hMw_nn
          (fun x hx => abs_diffQuot_le_of_fderiv_le hpos he (by linarith)
            (by linarith : 2 * r + h₀ / 2 < 2 * r + h₀) (hAij_c1 i j) (hMDa_ij i j).2
            (ball_subset_closedBall hx))
          (hD2vm_bd i j)
          ((holderOnWith_diffQuot_of_holderOnWith_fderiv hpos he (by linarith)
            (by linarith : 2 * r + h₀ / 2 < 2 * r + h₀) (hAij_c1 i j) (hKDa_ij i j)).mono
            ball_subset_closedBall)
          (hD2vm_hol i j)
    · intro x hx
      have hD2_dq := fderiv_fderiv_diffQuot_eq hpos hx he
        (hvm_c2.mono ((ball_subset_ball (by linarith)).trans hball_sub))
      have hpde_xh : ∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
          A (x + h • e) i j * _root_.fderiv ℝ (_root_.fderiv ℝ vm) (x + h • e)
            (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) = fm (x + h • e) :=
        hdiff_pde m (x + h • e) (hball_sub (hcl_sub (hmem_xh x hx)))
      have hpde_x : ∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
          A x i j * _root_.fderiv ℝ (_root_.fderiv ℝ vm) x
            (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) = fm x :=
        hdiff_pde m x (hball_sub (ball_subset_ball (by linarith) hx))
      have hterm : ∀ i j : Fin (n + 1),
          ah x i j • _root_.fderiv ℝ (_root_.fderiv ℝ (diffQuot vm e h)) x
              (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) =
          h⁻¹ * (A (x + h • e) i j * _root_.fderiv ℝ (_root_.fderiv ℝ vm) (x + h • e)
              (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) -
          h⁻¹ * (A x i j * _root_.fderiv ℝ (_root_.fderiv ℝ vm) x
              (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) -
          diffQuot (fun y => A y i j) e h x *
            _root_.fderiv ℝ (_root_.fderiv ℝ vm) x
              (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := fun i j => by
        rw [hD2_dq]
        change A (x + h • e) i j * (h⁻¹ *
          (_root_.fderiv ℝ (_root_.fderiv ℝ vm) (x + h • e)
              (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) -
           _root_.fderiv ℝ (_root_.fderiv ℝ vm) x
              (EuclideanSpace.single i 1) (EuclideanSpace.single j 1))) = _
        simp only [diffQuot, div_eq_inv_mul]
        ring
      simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]
      rw [hpde_xh, hpde_x]
      simp only [fh, diffQuot, div_eq_inv_mul]
      ring
  have hvm_c3 : ContDiffOn ℝ 3 vm (ball x₀ (r / 2)) :=
    contDiffOn_succ_of_partial_contDiffOn (m := 2) isOpen_ball
      ((hvm_c2.of_le (by norm_num)).mono ((ball_subset_ball (by linarith)).trans hball_sub))
      hpart_c2
  exact ⟨ball x₀ (r / 2), isOpen_ball, mem_ball_self (by positivity),
    hvm_c3.mono inter_subset_right⟩

end TauCeti.PDE
