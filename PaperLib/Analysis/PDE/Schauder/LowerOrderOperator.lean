module

public import PaperLib.Analysis.EllipticPDE.NonDivergence
public import PaperLib.Analysis.PDE.Schauder.DifferenceQuotient
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.MetricSpace.Holder
public import TauCeti.Analysis.PDE.Ellipticity.Basic
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Normed.Operator.Bilinear
import TauCeti.Analysis.Calculus.IteratedFDeriv.Basic
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompContinuousLinearEquiv
import TauCeti.Analysis.Holder.Interpolation
import TauCeti.Analysis.Holder.MeanValue
import TauCeti.Analysis.Normed.Operator.Holder
import TauCeti.Analysis.PDE.Regularity.Hessian.Schauder.LowerOrder
import TauCeti.Analysis.PDE.Regularity.Hessian.Schauder.Scaled
import TauCeti.Analysis.SpecialFunctions.Pow.Bounds
import TauCeti.Analysis.SpecificLimits.Absorption
import TauCeti.Topology.MetricSpace.Holder

/-!
# Lower-Order Non-Divergence Commutation and Scaled Schauder Estimates

This module establishes the vanishing-lower-order specialization and difference-quotient
commutation identity for the canonical non-divergence operator `TauCeti.PDE.nonDivergenceOp`, and
proves scaled interior `C^{2,α}` Schauder estimates with lower-order terms via interpolation and
the Simon absorption lemma, proved solely under standard Lean axioms.

## Main declarations

* `PDE.Schauder.nonDivergenceOp_zero_lower`: specialization of `TauCeti.PDE.nonDivergenceOp` with
  vanishing lower-order terms.
* `PDE.Schauder.nonDivergenceOp_diffQuotient`: commutation identity between
  `TauCeti.PDE.nonDivergenceOp` and `diffQuotient h e`.
* `PDE.Schauder.exists_holderOnWith_iteratedFDeriv_two_closedBall_lowerOrder`: scaled interior
  `C^{2,α}` Schauder estimate with lower-order terms.
* `PDE.Schauder.exists_holderOnWith_iteratedFDeriv_two_closedBall_fixedRadius`: fixed-radius
  corollary of the scaled interior `C^{2,α}` Schauder estimate.
-/

public section

noncomputable section

open Metric Set Filter Topology
open scoped NNReal ContDiff

namespace PDE.Schauder

open TauCeti.PDE

/-! ### Non-Divergence Operator Commutation -/

section EllipticOperator

/-- Specialization of `TauCeti.PDE.nonDivergenceOp` when the first-order and zeroth-order
coefficients vanish. -/
theorem nonDivergenceOp_zero_lower {d : ℕ}
    (a : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (u : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    nonDivergenceOp a 0 0 u x =
      ∑ i, ∑ j, a x i j * fderiv ℝ (fderiv ℝ u) x
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
  simp only [nonDivergenceOp_apply, Pi.zero_apply, map_zero, zero_mul, add_zero]

/-- Commutation identity between `TauCeti.PDE.nonDivergenceOp` and `diffQuotient h e`. -/
theorem nonDivergenceOp_diffQuotient {d : ℕ}
    (a : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (c : EuclideanSpace ℝ (Fin d) → ℝ)
    {u : EuclideanSpace ℝ (Fin d) → ℝ} {h : ℝ} {e x : EuclideanSpace ℝ (Fin d)}
    (hu₁ : ContDiffAt ℝ 2 u x) (hu₂ : ContDiffAt ℝ 2 u (x + h • e)) :
    nonDivergenceOp a b c (diffQuotient h e u) x =
      diffQuotient h e (nonDivergenceOp a b c u) x -
        (∑ i, ∑ j, diffQuotient h e (fun y => a y i j) x *
          fderiv ℝ (fderiv ℝ u) (x + h • e) (EuclideanSpace.single i 1)
            (EuclideanSpace.single j 1) +
          fderiv ℝ u (x + h • e) (diffQuotient h e b x) +
          diffQuotient h e c x * u (x + h • e)) := by
  have hd1 := fderiv_diffQuotient (hu₁.differentiableAt (by norm_num))
    (hu₂.differentiableAt (by norm_num))
  have hd2 := fderiv_fderiv_diffQuotient hu₁ hu₂
  simp only [nonDivergenceOp_apply, hd1, hd2, diffQuotient_apply, smul_apply, sub_apply,
    map_smul, map_sub, smul_eq_mul]
  let H₁ : Fin d → Fin d → ℝ := fun i j =>
    fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
  let H₂ : Fin d → Fin d → ℝ := fun i j =>
    fderiv ℝ (fderiv ℝ u) (x + h • e) (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
  have hA : ∑ i : Fin d, ∑ j : Fin d, a x i j * (h⁻¹ * (H₂ i j - H₁ i j)) =
      h⁻¹ * (∑ i : Fin d, ∑ j : Fin d, a (x + h • e) i j * H₂ i j -
        ∑ i : Fin d, ∑ j : Fin d, a x i j * H₁ i j) -
        ∑ i : Fin d, ∑ j : Fin d, h⁻¹ * (a (x + h • e) i j - a x i j) * H₂ i j := by
    have hpt : ∀ i j, a x i j * (h⁻¹ * (H₂ i j - H₁ i j)) =
        h⁻¹ * (a (x + h • e) i j * H₂ i j) - h⁻¹ * (a x i j * H₁ i j) -
          h⁻¹ * (a (x + h • e) i j - a x i j) * H₂ i j := fun i j => by ring
    simp_rw [hpt, Finset.sum_sub_distrib, ← Finset.mul_sum]; ring
  dsimp only [H₁, H₂] at hA; rw [hA]; ring

end EllipticOperator

private abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-! ### Scaled Interior `C^{2,α}` Estimate with Lower-Order Terms -/

section ScaledLowerOrder

private lemma holderOnWith_of_ball_bounds {d : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {z : Euc d} {R ε₀ M₀ M₁ : ℝ} {α : ℝ≥0}
    {g : Euc d → F} (hα1 : α ≤ 1) (hε₀ : 0 < ε₀) (hM₀ : 0 ≤ M₀) (hM₁ : 0 ≤ M₁)
    (hg : ∀ y ∈ ball z R, DifferentiableAt ℝ g y)
    (hb₀ : ∀ y ∈ ball z R, ‖g y‖ ≤ M₀) (hb₁ : ∀ y ∈ ball z R, ‖fderiv ℝ g y‖ ≤ M₁) :
    HolderOnWith (M₁.toNNReal * ε₀.toNNReal ^ (1 - (α : ℝ)) +
      2 * M₀.toNNReal * ε₀.toNNReal ^ (-(α : ℝ))) α g (ball z R) :=
  HolderOnWith.of_le_of_dist_le (δ := ε₀.toNNReal) (β := 1) (K := M₁.toNNReal)
    (D := 2 * M₀.toNNReal) (fun _ hy _ hw _ => by
      rw [Real.coe_toNNReal _ hM₁, NNReal.coe_one, Real.rpow_one, dist_eq_norm]
      exact (convex_ball z R).norm_image_sub_le_of_norm_hasFDerivWithin_le
        (fun p hp => (hg p hp).hasFDerivAt.hasFDerivWithinAt) hb₁ hw hy)
    (fun y hy w hw => by
      push_cast; rw [Real.coe_toNNReal _ hM₀, dist_eq_norm]
      exact (norm_sub_le _ _).trans (by linarith [hb₀ y hy, hb₀ w hw]))
    hα1 (Real.toNNReal_pos.2 hε₀)

private lemma lowerOrder_const_arith {α : ℝ≥0} {M : ℝ≥0} {ε₀ Mu Φt : ℝ}
    (hε₀ : 0 < ε₀) (hε₀1 : ε₀ ≤ 1) (hMu0 : 0 ≤ Mu) (hΦt0 : 0 ≤ Φt) :
    let N₁ : ℝ := Mu / ε₀ + Φt * ε₀ ^ (1 + (α : ℝ))
    let N₂ : ℝ := 2 * Mu / ε₀ ^ 2 + 3 * Φt * ε₀ ^ (α : ℝ)
    N₁ * M + M * (N₂ * ε₀ ^ (1 - (α : ℝ)) + 2 * N₁ * ε₀ ^ (-(α : ℝ))) +
      (M * (N₁ * ε₀ ^ (1 - (α : ℝ)) + 2 * Mu * ε₀ ^ (-(α : ℝ))) + Mu * M) ≤
      9 * (M : ℝ) * Mu * ε₀ ^ (-(2 + (α : ℝ))) + 7 * (M : ℝ) * ε₀ * Φt := by
  intro N₁ N₂
  have hpow (p : ℝ) (hp : -(2 + (α : ℝ)) ≤ p) : ε₀ ^ p ≤ ε₀ ^ (-(2 + (α : ℝ))) :=
    Real.rpow_le_rpow_of_exponent_ge hε₀ hε₀1 hp
  have hrp (p q : ℝ) : ε₀ ^ p * ε₀ ^ q = ε₀ ^ (p + q) := (Real.rpow_add hε₀ p q).symm
  have hN₁_bd : N₁ ≤ Mu * ε₀ ^ (-(2 + (α : ℝ))) + Φt * ε₀ := by
    dsimp [N₁]; rw [div_eq_mul_inv]; gcongr
    · exact (Real.rpow_neg_one ε₀).symm.trans_le (hpow (-1) (by linarith [α.coe_nonneg]))
    · exact (Real.rpow_le_rpow_of_exponent_ge hε₀ hε₀1 (by linarith [α.coe_nonneg])).trans_eq
        (Real.rpow_one ε₀)
  have hH₀_bd : N₁ * ε₀ ^ (1 - (α : ℝ)) + 2 * Mu * ε₀ ^ (-(α : ℝ)) ≤
      3 * Mu * ε₀ ^ (-(2 + (α : ℝ))) + Φt * ε₀ := by
    rw [show N₁ * ε₀ ^ (1 - (α : ℝ)) = Mu * ε₀ ^ (-(α : ℝ)) + Φt * ε₀ ^ (2 : ℝ) by
      dsimp [N₁]; rw [add_mul, div_mul_eq_mul_div, div_eq_mul_inv, ← Real.rpow_neg_one,
        mul_assoc Mu, mul_assoc Φt, hrp, hrp]; ring_nf]
    linarith [mul_le_mul_of_nonneg_left (hpow (-(α : ℝ)) (by linarith [α.coe_nonneg]))
      (by positivity : 0 ≤ 3 * Mu), mul_le_mul_of_nonneg_left
      ((Real.rpow_le_rpow_of_exponent_ge hε₀ hε₀1 (by norm_num : (1 : ℝ) ≤ 2)).trans_eq
        (Real.rpow_one ε₀)) hΦt0]
  have hH₁_bd : N₂ * ε₀ ^ (1 - (α : ℝ)) + 2 * N₁ * ε₀ ^ (-(α : ℝ)) ≤
      4 * Mu * ε₀ ^ (-(2 + (α : ℝ))) + 5 * Φt * ε₀ := by
    rw [show N₂ * ε₀ ^ (1 - (α : ℝ)) = 2 * Mu * ε₀ ^ (-(1 + (α : ℝ))) + 3 * Φt * ε₀ by
        dsimp [N₂]; rw [add_mul, div_mul_eq_mul_div, div_eq_mul_inv, ← Real.rpow_two,
          ← Real.rpow_neg hε₀.le, mul_assoc (2 * Mu), mul_assoc (3 * Φt), hrp, hrp,
          show (1 - (α : ℝ)) + (-2 : ℝ) = -(1 + (α : ℝ)) by ring,
          show (α : ℝ) + (1 - (α : ℝ)) = 1 by ring, Real.rpow_one],
      show 2 * N₁ * ε₀ ^ (-(α : ℝ)) = 2 * Mu * ε₀ ^ (-(1 + (α : ℝ))) + 2 * Φt * ε₀ by
        dsimp [N₁]; rw [div_eq_mul_inv, ← Real.rpow_neg_one, mul_add, add_mul,
          mul_assoc 2 (Mu * _), mul_assoc Mu, hrp, mul_assoc 2 (Φt * _), mul_assoc Φt, hrp,
          show (-1 : ℝ) + -(α : ℝ) = -(1 + (α : ℝ)) by ring,
          show (1 + (α : ℝ)) + -(α : ℝ) = 1 by ring, Real.rpow_one]; ring]
    linarith [mul_le_mul_of_nonneg_left
      (hpow (-(1 + (α : ℝ))) (by linarith [α.coe_nonneg])) (by positivity : 0 ≤ 4 * Mu)]
  have hMu_pow : Mu ≤ Mu * ε₀ ^ (-(2 + (α : ℝ))) :=
    (mul_one Mu).symm.trans_le (mul_le_mul_of_nonneg_left
      ((Real.rpow_zero ε₀).symm.trans_le (hpow 0 (by linarith [α.coe_nonneg]))) hMu0)
  calc N₁ * M + M * (N₂ * ε₀ ^ (1 - (α : ℝ)) + 2 * N₁ * ε₀ ^ (-(α : ℝ))) +
        (M * (N₁ * ε₀ ^ (1 - (α : ℝ)) + 2 * Mu * ε₀ ^ (-(α : ℝ))) + Mu * M)
      ≤ (Mu * ε₀ ^ (-(2 + (α : ℝ))) + Φt * ε₀) * M +
          M * (4 * Mu * ε₀ ^ (-(2 + (α : ℝ))) + 5 * Φt * ε₀) +
        (M * (3 * Mu * ε₀ ^ (-(2 + (α : ℝ))) + Φt * ε₀) +
          Mu * ε₀ ^ (-(2 + (α : ℝ))) * M) := by gcongr
    _ = 9 * M * Mu * ε₀ ^ (-(2 + (α : ℝ))) + 7 * M * ε₀ * Φt := by ring

private lemma holderOnWith_lowerOrder_ball {n : ℕ} {α : ℝ≥0} (hα1 : α < 1)
    {M : ℝ≥0} {b : Euc (n + 1) → Euc (n + 1)} {c u : Euc (n + 1) → ℝ}
    {x₀ z : Euc (n + 1)} {s t ε₀ ρ Mu Φt : ℝ} (ht : t ≤ 3 / 2)
    (hε₀ : 0 < ε₀) (hε₀1 : ε₀ ≤ 1) (h2ρ : 2 * ρ = (t - s) / 4) (h2ε : 2 * ε₀ ≤ (t - s) / 4)
    (hz : z ∈ closedBall x₀ s) (hball : ball z (2 * ρ) ⊆ ball x₀ 2)
    (hb_norm : ∀ y ∈ ball x₀ 2, ‖b y‖ ≤ M) (hb_hol : HolderOnWith M α b (ball x₀ 2))
    (hc_norm : ∀ y ∈ ball x₀ 2, |c y| ≤ M) (hc_hol : HolderOnWith M α c (ball x₀ 2))
    (hu : ContDiffOn ℝ 2 u (ball x₀ 2)) (hMu : ∀ y ∈ ball x₀ 2, |u y| ≤ Mu) (hMu0 : 0 ≤ Mu)
    (hΦt : HolderOnWith Φt.toNNReal α (iteratedFDeriv ℝ 2 u) (closedBall x₀ t))
    (hΦt0 : 0 ≤ Φt) :
    HolderOnWith
      ((9 * (M : ℝ) * Mu * ε₀ ^ (-(2 + (α : ℝ))) + 7 * (M : ℝ) * ε₀ * Φt).toNNReal)
      α (fun y => fderiv ℝ u y (b y) + c y * u y) (ball z (2 * ρ)) := by
  let E := Euc (n + 1)
  have ht2 : closedBall x₀ t ⊆ ball x₀ 2 := closedBall_subset_ball (by linarith)
  have hsub : ∀ y ∈ ball z (2 * ρ), closedBall y (2 * ε₀) ⊆ closedBall x₀ t := fun y hy w hw => by
    rw [mem_ball] at hy; rw [mem_closedBall] at hw hz ⊢
    linarith [dist_triangle w y x₀, dist_triangle y z x₀]
  have hbd : ∀ w ∈ closedBall x₀ t, ‖u w‖ ≤ Mu := fun w hw => by
    simpa only [Real.norm_eq_abs] using hMu w (ht2 hw)
  set N₁ : ℝ := Mu / ε₀ + Φt * ε₀ ^ (1 + (α : ℝ))
  set N₂ : ℝ := 2 * Mu / ε₀ ^ 2 + 3 * Φt * ε₀ ^ (α : ℝ)
  have hN₁ : ∀ y ∈ ball z (2 * ρ), ‖fderiv ℝ u y‖ ≤ N₁ := fun y hy => by
    simpa only [Real.coe_toNNReal _ hΦt0] using hΦt.norm_fderiv_le_of_contDiffOn isOpen_ball hu
      ht2 hbd hε₀ ((closedBall_subset_closedBall (by linarith)).trans (hsub y hy))
  have hN₂ : ∀ y ∈ ball z (2 * ρ), ‖iteratedFDeriv ℝ 2 u y‖ ≤ N₂ := fun y hy => by
    simpa only [Real.coe_toNNReal _ hΦt0] using hΦt.norm_iteratedFDeriv_two_le_of_contDiffOn
      isOpen_ball hu ht2 hbd hε₀ (hsub y hy)
  have hu_hol := holderOnWith_of_ball_bounds (M₀ := Mu) (M₁ := N₁) hα1.le hε₀ hMu0 (by positivity)
    (fun y hy => (hu.contDiffAt (isOpen_ball.mem_nhds (hball hy))).differentiableAt (by norm_num))
    (fun y hy => by rw [Real.norm_eq_abs]; exact hMu y (hball hy)) hN₁
  have hDu_hol := holderOnWith_of_ball_bounds (M₀ := N₁) (M₁ := N₂) hα1.le hε₀
    (by positivity) (by positivity)
    (fun y hy => ((hu.contDiffAt (isOpen_ball.mem_nhds (hball hy))).fderiv_right
      (m := 1) le_rfl).differentiableAt one_ne_zero)
    hN₁ fun y hy => by
      rw [← TauCeti.continuousMultilinearCurryFin2_iteratedFDeriv_two,
        LinearIsometryEquiv.norm_map]; exact hN₂ y hy
  have h1 := (ContinuousLinearMap.id ℝ (E →L[ℝ] ℝ)).holderOnWith_comp₂ hDu_hol (hb_hol.mono hball)
    (Mf := N₁.toNNReal) (fun y hy => by rw [Real.coe_toNNReal _ (by positivity)]; exact hN₁ y hy)
    (fun y hy => hb_norm y (hball hy))
  have h2 := (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ).holderOnWith_comp₂
    (hc_hol.mono hball) hu_hol (Mf := M) (Mg := Mu.toNNReal)
    (fun y hy => by simpa only [Real.norm_eq_abs] using hc_norm y (hball hy))
    (fun y hy => by rw [Real.coe_toNNReal _ hMu0, Real.norm_eq_abs]; exact hMu y (hball hy))
  simp only [ContinuousLinearMap.id_apply, ContinuousLinearMap.lsmul_apply, smul_eq_mul] at h1 h2
  refine (h1.add h2).mono_const ?_; rw [← NNReal.coe_le_coe]; push_cast
  rw [Real.coe_toNNReal _ (by positivity), Real.coe_toNNReal _ (by positivity),
    Real.coe_toNNReal _ hMu0, Real.coe_toNNReal _ hε₀.le]
  calc ‖ContinuousLinearMap.id ℝ (E →L[ℝ] ℝ)‖ *
        (N₁ * M + M * (N₂ * ε₀ ^ (1 - (α : ℝ)) + 2 * N₁ * ε₀ ^ (-(α : ℝ)))) +
      ‖(ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ)‖ *
        (M * (N₁ * ε₀ ^ (1 - (α : ℝ)) + 2 * Mu * ε₀ ^ (-(α : ℝ))) + Mu * M)
      ≤ 1 * (N₁ * M + M * (N₂ * ε₀ ^ (1 - (α : ℝ)) + 2 * N₁ * ε₀ ^ (-(α : ℝ)))) +
        1 * (M * (N₁ * ε₀ ^ (1 - (α : ℝ)) + 2 * Mu * ε₀ ^ (-(α : ℝ))) + Mu * M) := by
          gcongr
          · exact ContinuousLinearMap.norm_id_le
          · exact ContinuousLinearMap.opNNNorm_lsmul_le
    _ = N₁ * M + M * (N₂ * ε₀ ^ (1 - (α : ℝ)) + 2 * N₁ * ε₀ ^ (-(α : ℝ))) +
        (M * (N₁ * ε₀ ^ (1 - (α : ℝ)) + 2 * Mu * ε₀ ^ (-(α : ℝ))) + Mu * M) := by ring
    _ ≤ 9 * (M : ℝ) * Mu * ε₀ ^ (-(2 + (α : ℝ))) + 7 * (M : ℝ) * ε₀ * Φt :=
          lowerOrder_const_arith hε₀ hε₀1 hMu0 hΦt0
    _ ≤ (9 * (M : ℝ) * Mu * ε₀ ^ (-(2 + (α : ℝ))) + 7 * (M : ℝ) * ε₀ * Φt).toNNReal :=
          Real.le_coe_toNNReal _

private lemma lowerOrder_near_const_le {α : ℝ≥0} {C_sc κ δ ρ ε₀ : ℝ} {M Mu K Φt : ℝ≥0}
    (hC_sc : 0 ≤ C_sc) (hκpos : 0 < κ) (hδpos : 0 < δ) (hδle : δ ≤ 1)
    (hρ : ρ = δ / 8) (hε₀ : ε₀ = κ * δ) :
    C_sc * (ρ ^ (-(2 + (α : ℝ))) * Mu +
        (K + (9 * M * Mu * ε₀ ^ (-(2 + (α : ℝ))) + 7 * M * ε₀ * Φt))) ≤
      C_sc * K + C_sc * ((8 : ℝ) ^ (2 + (α : ℝ)) +
        9 * M * κ ^ (-(2 + (α : ℝ)))) * Mu * δ ^ (-(2 + (α : ℝ))) +
        7 * C_sc * M * κ * Φt := by
  have hρp : ρ ^ (-(2 + (α : ℝ))) = (8 : ℝ) ^ (2 + (α : ℝ)) * δ ^ (-(2 + (α : ℝ))) := by
    rw [hρ, div_eq_mul_inv, Real.mul_rpow hδpos.le (by norm_num),
      Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num), neg_neg, mul_comm]
  have hεp : ε₀ ^ (-(2 + (α : ℝ))) = κ ^ (-(2 + (α : ℝ))) * δ ^ (-(2 + (α : ℝ))) := by
    rw [hε₀, Real.mul_rpow hκpos.le hδpos.le]
  rw [hρp, hεp]
  have hε_le : ε₀ ≤ κ := by
    rw [hε₀]; exact mul_le_of_le_one_right hκpos.le hδle
  calc C_sc * ((8 : ℝ) ^ (2 + (α : ℝ)) * δ ^ (-(2 + (α : ℝ))) * Mu +
          (K + (9 * M * Mu * (κ ^ (-(2 + (α : ℝ))) * δ ^ (-(2 + (α : ℝ)))) +
            7 * M * ε₀ * Φt)))
      = C_sc * K + C_sc * ((8 : ℝ) ^ (2 + (α : ℝ)) +
          9 * M * κ ^ (-(2 + (α : ℝ)))) * Mu * δ ^ (-(2 + (α : ℝ))) +
          7 * C_sc * M * ε₀ * Φt := by ring
    _ ≤ C_sc * K + C_sc * ((8 : ℝ) ^ (2 + (α : ℝ)) +
          9 * M * κ ^ (-(2 + (α : ℝ)))) * Mu * δ ^ (-(2 + (α : ℝ))) +
          7 * C_sc * M * κ * Φt := by gcongr

private lemma lowerOrder_step_combine_arith {α : ℝ≥0} {C_sc κ δ ρ ε₀ : ℝ} {M Mu K Φt : ℝ≥0}
    (hκpos : 0 < κ) (hδpos : 0 < δ) (hρ : ρ = δ / 8) (hε₀ : ε₀ = κ * δ)
    (hκ_abs1 : 7 * C_sc * M * κ ≤ 1 / 4) (hκ_abs2 : 6 * (8 * κ) ^ (α : ℝ) ≤ 1 / 4) :
    let A₀ : ℝ := C_sc * ((8 : ℝ) ^ (2 + (α : ℝ)) + 9 * M * κ ^ (-(2 + (α : ℝ)))) +
      4 * κ ^ (-2 : ℝ) * (8 : ℝ) ^ (α : ℝ)
    let K_s : ℝ := C_sc * K + C_sc * ((8 : ℝ) ^ (2 + (α : ℝ)) +
      9 * M * κ ^ (-(2 + (α : ℝ)))) * Mu * δ ^ (-(2 + (α : ℝ))) + 7 * C_sc * M * κ * Φt
    let D_s : ℝ := 4 * Mu / ε₀ ^ 2 + 6 * Φt * ε₀ ^ (α : ℝ)
    K_s + D_s * ρ ^ (-(α : ℝ)) ≤
      1 / 2 * Φt + (A₀ * Mu) * δ ^ (-(2 + (α : ℝ))) + C_sc * K := by
  intro A₀ K_s D_s
  have hε₀pos : 0 < ε₀ := by rw [hε₀]; exact mul_pos hκpos hδpos
  have hρ_pow (p : ℝ) : ρ ^ p = (8 : ℝ) ^ (-p) * δ ^ p := by
    rw [hρ, div_eq_mul_inv, Real.mul_rpow hδpos.le (by norm_num),
      Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num), mul_comm]
  have hε1 : ε₀ ^ (-2 : ℝ) * ρ ^ (-(α : ℝ)) =
      κ ^ (-2 : ℝ) * (8 : ℝ) ^ (α : ℝ) * δ ^ (-(2 + (α : ℝ))) := by
    rw [hε₀, hρ_pow, neg_neg, Real.mul_rpow hκpos.le hδpos.le]
    calc κ ^ (-2 : ℝ) * δ ^ (-2 : ℝ) * ((8 : ℝ) ^ (α : ℝ) * δ ^ (-(α : ℝ)))
        = κ ^ (-2 : ℝ) * (8 : ℝ) ^ (α : ℝ) * (δ ^ (-2 : ℝ) * δ ^ (-(α : ℝ))) := by ring
      _ = κ ^ (-2 : ℝ) * (8 : ℝ) ^ (α : ℝ) * δ ^ (-(2 + (α : ℝ))) := by
          rw [← Real.rpow_add hδpos]; congr 2; ring
  have hε2 : ε₀ ^ (α : ℝ) * ρ ^ (-(α : ℝ)) = (8 * κ) ^ (α : ℝ) := by
    rw [hε₀, hρ_pow, neg_neg, Real.mul_rpow hκpos.le hδpos.le,
      Real.mul_rpow (by norm_num) hκpos.le]
    calc κ ^ (α : ℝ) * δ ^ (α : ℝ) * ((8 : ℝ) ^ (α : ℝ) * δ ^ (-(α : ℝ)))
        = (8 : ℝ) ^ (α : ℝ) * κ ^ (α : ℝ) * (δ ^ (α : ℝ) * δ ^ (-(α : ℝ))) := by ring
      _ = (8 : ℝ) ^ (α : ℝ) * κ ^ (α : ℝ) := by
          rw [← Real.rpow_add hδpos, add_neg_cancel, Real.rpow_zero, mul_one]
  have hDs : D_s * ρ ^ (-(α : ℝ)) = 4 * κ ^ (-2 : ℝ) * (8 : ℝ) ^ (α : ℝ) * Mu *
      δ ^ (-(2 + (α : ℝ))) + 6 * (8 * κ) ^ (α : ℝ) * Φt := by
    dsimp [D_s]
    rw [add_mul, div_eq_mul_inv, ← Real.rpow_two ε₀, ← Real.rpow_neg hε₀pos.le,
      mul_assoc (4 * (Mu : ℝ)), hε1, mul_assoc (6 * (Φt : ℝ)), hε2]
    ring
  rw [hDs]
  calc K_s + (4 * κ ^ (-2 : ℝ) * (8 : ℝ) ^ (α : ℝ) * Mu * δ ^ (-(2 + (α : ℝ))) +
        6 * (8 * κ) ^ (α : ℝ) * Φt)
      = (7 * C_sc * M * κ + 6 * (8 * κ) ^ (α : ℝ)) * Φt +
        (A₀ * Mu) * δ ^ (-(2 + (α : ℝ))) + C_sc * K := by dsimp [K_s, A₀]; ring
    _ ≤ (1 / 4 + 1 / 4) * Φt + (A₀ * Mu) * δ ^ (-(2 + (α : ℝ))) + C_sc * K := by gcongr
    _ = 1 / 2 * Φt + (A₀ * Mu) * δ ^ (-(2 + (α : ℝ))) + C_sc * K := by ring

private lemma lowerOrder_near_holder {n : ℕ} {α : ℝ≥0} (hα1 : α < 1)
    {lam Lam C_sc : ℝ} {M Mu K : ℝ≥0}
    {a : Euc (n + 1) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    {b : Euc (n + 1) → Euc (n + 1)} {c u : Euc (n + 1) → ℝ} {x₀ z : Euc (n + 1)}
    {s t ρ ε₀ : ℝ} {ΦN : ℝ → ℝ≥0} (hC_sc : 0 ≤ C_sc)
    (hScaled : ∀ {a : Euc (n + 1) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
      {x₀ : Euc (n + 1)} {r : ℝ} {Ka Mu K : ℝ≥0} {u : Euc (n + 1) → ℝ},
      0 < r → UniformlyEllipticOn (ball x₀ (2 * r)) a lam Lam →
      (∀ i j, HolderOnWith Ka α (fun x => a x i j) (ball x₀ (2 * r))) →
      (Ka : ℝ) * r ^ (α : ℝ) ≤ M → ContDiffOn ℝ 2 u (ball x₀ (2 * r)) →
      (∀ x ∈ ball x₀ (2 * r), |u x| ≤ Mu) →
      (∀ ρ < 2 * r, ∃ V : ℝ≥0, HolderOnWith V α (iteratedFDeriv ℝ 2 u) (closedBall x₀ ρ)) →
      HolderOnWith K α (fun x => ∑ i, ∑ j, a x i j • fderiv ℝ (fderiv ℝ u) x
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) (ball x₀ (2 * r)) →
      HolderOnWith (C_sc * (r ^ (-(2 + (α : ℝ))) * Mu + K)).toNNReal α
        (iteratedFDeriv ℝ 2 u) (closedBall x₀ r))
    (hs1 : 1 ≤ s) (_hst : s < t) (ht : t ≤ 3 / 2)
    (hρ : ρ = (t - s) / 8) (hε₀pos : 0 < ε₀) (hε₀1 : ε₀ ≤ 1) (h2ε : 2 * ε₀ ≤ (t - s) / 4)
    (hz : z ∈ closedBall x₀ s)
    (hEll : UniformlyEllipticOn (ball x₀ 2) a lam Lam)
    (ha : ∀ i j, HolderOnWith M α (fun x => a x i j) (ball x₀ 2))
    (hb_norm : ∀ x ∈ ball x₀ 2, ‖b x‖ ≤ M) (hb_hol : HolderOnWith M α b (ball x₀ 2))
    (hc_norm : ∀ x ∈ ball x₀ 2, |c x| ≤ M) (hc_hol : HolderOnWith M α c (ball x₀ 2))
    (hu : ContDiffOn ℝ 2 u (ball x₀ 2)) (hMu : ∀ x ∈ ball x₀ 2, |u x| ≤ Mu)
    (hΦhol : ∀ r < 2, HolderOnWith (ΦN r) α (iteratedFDeriv ℝ 2 u) (closedBall x₀ r))
    (hK : HolderOnWith K α (nonDivergenceOp a b c u) (ball x₀ 2)) :
    HolderOnWith ((C_sc * (ρ ^ (-(2 + (α : ℝ))) * Mu +
        (K + (9 * M * Mu * ε₀ ^ (-(2 + (α : ℝ))) + 7 * M * ε₀ * ΦN t)))).toNNReal)
      α (iteratedFDeriv ℝ 2 u) (closedBall z ρ) := by
  have hρpos : 0 < ρ := by rw [hρ]; linarith
  have hball_z : ball z (2 * ρ) ⊆ ball x₀ 2 := fun w hw => by
    rw [mem_ball] at hw ⊢; rw [mem_closedBall] at hz
    linarith [dist_triangle w z x₀, show 2 * ρ + s ≤ 2 by rw [hρ]; linarith]
  have hprin : HolderOnWith
      (K + (9 * M * Mu * ε₀ ^ (-(2 + (α : ℝ))) + 7 * M * ε₀ * ΦN t).toNNReal) α
      (fun y => ∑ i, ∑ j, a y i j • fderiv ℝ (fderiv ℝ u) y
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) (ball z (2 * ρ)) :=
    ((hK.mono hball_z).sub (holderOnWith_lowerOrder_ball hα1 ht hε₀pos hε₀1
      (by rw [hρ]; ring) h2ε hz hball_z hb_norm hb_hol hc_norm hc_hol hu hMu
      Mu.coe_nonneg (by simpa only [Real.toNNReal_coe] using hΦhol t (by linarith))
      (ΦN t).coe_nonneg)).congr fun y _ => by
        simp only [Pi.sub_def, nonDivergenceOp_apply, smul_eq_mul]; ring
  have hres := hScaled hρpos (hEll.mono_set hball_z)
    (fun i j => (ha i j).mono hball_z) (mul_le_of_le_one_right M.coe_nonneg
      (Real.rpow_le_one hρpos.le (by rw [hρ]; linarith) α.coe_nonneg))
    (hu.mono hball_z) (fun y hy => hMu y (hball_z hy)) (fun _ _ =>
      ⟨ΦN (t + 1 / 4), (hΦhol (t + 1 / 4) (by linarith)).mono fun w hw => by
        rw [mem_closedBall] at hw hz ⊢
        linarith [dist_triangle w z x₀, show 2 * ρ = (t - s) / 4 by rw [hρ]; ring]⟩) hprin
  refine hres.mono_const ?_
  rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (by positivity),
    Real.coe_toNNReal _ (by positivity)]
  push_cast
  rw [Real.coe_toNNReal _ (by positivity)]

private lemma lowerOrder_iteration_step {n : ℕ} {α : ℝ≥0} (hα1 : α < 1)
    {lam Lam C_sc κ : ℝ} {M Mu K : ℝ≥0}
    {a : Euc (n + 1) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    {b : Euc (n + 1) → Euc (n + 1)} {c u : Euc (n + 1) → ℝ} {x₀ : Euc (n + 1)}
    {ΦN : ℝ → ℝ≥0} (hC_sc : 0 ≤ C_sc) (hκpos : 0 < κ) (hκle8 : κ ≤ 1 / 8)
    (hκ_abs1 : 7 * C_sc * M * κ ≤ 1 / 4) (hκ_abs2 : 6 * (8 * κ) ^ (α : ℝ) ≤ 1 / 4)
    (hScaled : ∀ {a : Euc (n + 1) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
      {x₀ : Euc (n + 1)} {r : ℝ} {Ka Mu K : ℝ≥0} {u : Euc (n + 1) → ℝ},
      0 < r → UniformlyEllipticOn (ball x₀ (2 * r)) a lam Lam →
      (∀ i j, HolderOnWith Ka α (fun x => a x i j) (ball x₀ (2 * r))) →
      (Ka : ℝ) * r ^ (α : ℝ) ≤ M → ContDiffOn ℝ 2 u (ball x₀ (2 * r)) →
      (∀ x ∈ ball x₀ (2 * r), |u x| ≤ Mu) →
      (∀ ρ < 2 * r, ∃ V : ℝ≥0, HolderOnWith V α (iteratedFDeriv ℝ 2 u) (closedBall x₀ ρ)) →
      HolderOnWith K α (fun x => ∑ i, ∑ j, a x i j • fderiv ℝ (fderiv ℝ u) x
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) (ball x₀ (2 * r)) →
      HolderOnWith (C_sc * (r ^ (-(2 + (α : ℝ))) * Mu + K)).toNNReal α
        (iteratedFDeriv ℝ 2 u) (closedBall x₀ r))
    (hEll : UniformlyEllipticOn (ball x₀ 2) a lam Lam)
    (ha : ∀ i j, HolderOnWith M α (fun x => a x i j) (ball x₀ 2))
    (hb_norm : ∀ x ∈ ball x₀ 2, ‖b x‖ ≤ M) (hb_hol : HolderOnWith M α b (ball x₀ 2))
    (hc_norm : ∀ x ∈ ball x₀ 2, |c x| ≤ M) (hc_hol : HolderOnWith M α c (ball x₀ 2))
    (hu : ContDiffOn ℝ 2 u (ball x₀ 2)) (hMu : ∀ x ∈ ball x₀ 2, |u x| ≤ Mu)
    (hΦhol : ∀ r < 2, HolderOnWith (ΦN r) α (iteratedFDeriv ℝ 2 u) (closedBall x₀ r))
    (hΦle : ∀ r (V : ℝ≥0), HolderOnWith V α (iteratedFDeriv ℝ 2 u) (closedBall x₀ r) →
      (ΦN r : ℝ) ≤ V)
    (hK : HolderOnWith K α (nonDivergenceOp a b c u) (ball x₀ 2))
    {s t : ℝ} (hs1 : 1 ≤ s) (hst : s < t) (ht : t ≤ 3 / 2) :
    let A₀ : ℝ := C_sc * ((8 : ℝ) ^ (2 + (α : ℝ)) + 9 * M * κ ^ (-(2 + (α : ℝ)))) +
      4 * κ ^ (-2 : ℝ) * (8 : ℝ) ^ (α : ℝ)
    (ΦN s : ℝ) ≤ 1 / 2 * ΦN t + (A₀ * Mu) * (t - s) ^ (-(2 + (α : ℝ))) + C_sc * K := by
  intro A₀
  set δ : ℝ := t - s
  have hδpos : 0 < δ := sub_pos.2 hst
  have hδle : δ ≤ 1 := by dsimp [δ]; linarith
  set ρ : ℝ := δ / 8
  have hρpos : 0 < ρ := by positivity
  set ε₀ : ℝ := κ * δ
  have hε₀pos : 0 < ε₀ := mul_pos hκpos hδpos
  have hε₀1 : ε₀ ≤ 1 := (mul_le_of_le_one_right hκpos.le hδle).trans (hκle8.trans (by norm_num))
  have h2ε : 2 * ε₀ ≤ δ / 4 := by
    dsimp [ε₀]; linarith [mul_le_mul_of_nonneg_right hκle8 hδpos.le]
  have hD_far {z} (hz : z ∈ closedBall x₀ s) :
      ‖iteratedFDeriv ℝ 2 u z‖ ≤ 2 * Mu / ε₀ ^ 2 + 3 * ΦN t * ε₀ ^ (α : ℝ) :=
    (hΦhol t (by linarith)).norm_iteratedFDeriv_two_le_of_contDiffOn isOpen_ball hu
      (closedBall_subset_ball (by linarith)) (fun w hw => by
        simpa only [Real.norm_eq_abs] using hMu w (mem_ball.2 (by
          rw [mem_closedBall] at hw; linarith)))
      hε₀pos fun w hw => by rw [mem_closedBall] at hw hz ⊢; linarith [dist_triangle w z x₀]
  set K_s : ℝ := C_sc * K + C_sc * ((8 : ℝ) ^ (2 + (α : ℝ)) +
    9 * M * κ ^ (-(2 + (α : ℝ)))) * Mu * δ ^ (-(2 + (α : ℝ))) + 7 * C_sc * M * κ * ΦN t
  set D_s : ℝ := 4 * Mu / ε₀ ^ 2 + 6 * ΦN t * ε₀ ^ (α : ℝ)
  have hKs_nonneg : 0 ≤ K_s := by positivity
  have hDs_nonneg : 0 ≤ D_s := by positivity
  have hhol_s : HolderOnWith (K_s.toNNReal + D_s.toNNReal * ρ.toNNReal ^ (-(α : ℝ))) α
      (iteratedFDeriv ℝ 2 u) (closedBall x₀ s) :=
    HolderOnWith.of_dist_lt_of_dist_le (K := K_s.toNNReal) (D := D_s.toNNReal)
      (δ := ρ.toNNReal) (r := α) (Real.toNNReal_pos.2 hρpos)
      (fun x hx y hy hxy => by
        rw [Real.coe_toNNReal _ hρpos.le] at hxy
        have hnear := lowerOrder_near_holder hα1 hC_sc hScaled hs1 hst ht rfl hε₀pos hε₀1 h2ε
          hx hEll ha hb_norm hb_hol hc_norm hc_hol hu hMu hΦhol hK
        have hdist := hnear.dist_le (mem_closedBall_self hρpos.le)
          (mem_closedBall.2 (by rw [dist_comm]; exact hxy.le))
        rw [Real.coe_toNNReal _ hKs_nonneg]
        refine hdist.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
        rw [Real.coe_toNNReal _ (by positivity)]
        exact lowerOrder_near_const_le hC_sc hκpos hδpos hδle rfl rfl)
      (fun x hx y hy => by
        rw [Real.coe_toNNReal _ hDs_nonneg, dist_eq_norm]
        exact (norm_sub_le _ _).trans ((add_le_add (hD_far hx) (hD_far hy)).trans_eq
          (by dsimp [D_s]; ring)))
  refine (hΦle s _ hhol_s).trans ?_
  rw [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_rpow, Real.coe_toNNReal _ hKs_nonneg,
    Real.coe_toNNReal _ hDs_nonneg, Real.coe_toNNReal _ hρpos.le]
  exact lowerOrder_step_combine_arith hκpos hδpos rfl rfl hκ_abs1 hκ_abs2

/-- Scaled interior `C^{2,α}` estimate with lower-order terms at unit radius `r = 1`. -/
private lemma exists_holderOnWith_iteratedFDeriv_two_closedBall_one_lowerOrder
    {n : ℕ} {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1) {lam : ℝ} (_hlam : 0 < lam) (Lam : ℝ)
    (M : ℝ≥0) : ∃ C : ℝ, 0 ≤ C ∧
      ∀ {a : Euc (n + 1) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
        {b : Euc (n + 1) → Euc (n + 1)} {c : Euc (n + 1) → ℝ} {x₀ : Euc (n + 1)}
        {Mu K : ℝ≥0} {u : Euc (n + 1) → ℝ},
        UniformlyEllipticOn (ball x₀ 2) a lam Lam →
        (∀ i j, HolderOnWith M α (fun x => a x i j) (ball x₀ 2)) →
        (∀ x ∈ ball x₀ 2, ‖b x‖ ≤ M) → HolderOnWith M α b (ball x₀ 2) →
        (∀ x ∈ ball x₀ 2, |c x| ≤ M) → HolderOnWith M α c (ball x₀ 2) →
        ContDiffOn ℝ 2 u (ball x₀ 2) → (∀ x ∈ ball x₀ 2, |u x| ≤ Mu) →
        (∀ ρ < 2, ∃ V : ℝ≥0, HolderOnWith V α (iteratedFDeriv ℝ 2 u) (closedBall x₀ ρ)) →
        HolderOnWith K α (nonDivergenceOp a b c u) (ball x₀ 2) →
        HolderOnWith (C * (Mu + K)).toNNReal α (iteratedFDeriv ℝ 2 u) (closedBall x₀ 1) := by
  obtain ⟨C_sc, hC_sc, hScaled⟩ :=
    exists_holderOnWith_iteratedFDeriv_two_closedBall_of_sum_smul_fderiv_fderiv_of_mul_rpow_le
      hα hα1 lam Lam M (n := n)
  obtain ⟨C_abs, hC_abs, hAbs⟩ := TauCeti.exists_le_mul_mul_rpow_add_of_le_mul_add (θ := 1 / 2)
    (by norm_num) (by norm_num) (2 + (α : ℝ))
  obtain ⟨κ₀, hκ₀pos, -, hκ₀⟩ := Real.exists_pos_le_one_mul_rpow_le
    (6 * (8 : ℝ) ^ (α : ℝ)) (NNReal.coe_pos.2 hα) (by norm_num : (0 : ℝ) < 1 / 4)
  set κ : ℝ := min κ₀ (min (1 / 8) (1 / (28 * C_sc * M + 8)))
  have hκpos : 0 < κ := lt_min hκ₀pos (lt_min (by norm_num) (by positivity))
  have hκle8 : κ ≤ 1 / 8 := (min_le_right _ _).trans (min_le_left _ _)
  have hκ_abs1 : 7 * C_sc * M * κ ≤ 1 / 4 := (mul_le_mul_of_nonneg_left
    ((min_le_right _ _).trans (min_le_right _ _)) (by positivity)).trans <| by
      rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hκ_abs2 : 6 * (8 * κ) ^ (α : ℝ) ≤ 1 / 4 := le_trans (by
    rw [Real.mul_rpow (by norm_num) hκpos.le, ← mul_assoc]; gcongr; exact min_le_left _ _) hκ₀
  set A₀ : ℝ := C_sc * ((8 : ℝ) ^ (2 + (α : ℝ)) + 9 * M * κ ^ (-(2 + (α : ℝ)))) +
    4 * κ ^ (-2 : ℝ) * (8 : ℝ) ^ (α : ℝ)
  set C_fin : ℝ := C_abs * (A₀ * (1 / 2 : ℝ) ^ (-(2 + (α : ℝ))) + C_sc)
  refine ⟨C_fin, by positivity,
    fun {a b c x₀ Mu K u} hEll ha hb_norm hb_hol hc_norm hc_hol hu hMu hV hK => ?_⟩
  set ΦN : ℝ → ℝ≥0 := fun s =>
    nnHolderNorm α ((closedBall x₀ s).domRestrict (iteratedFDeriv ℝ 2 u))
  have hΦhol (s : ℝ) (hs : s < 2) :
      HolderOnWith (ΦN s) α (iteratedFDeriv ℝ 2 u) (closedBall x₀ s) :=
    let ⟨_, hV'⟩ := hV s hs; HolderWith.restrict_iff.1 hV'.holderWith.memHolder.holderWith
  have hΦle (s : ℝ) (V : ℝ≥0) (h : HolderOnWith V α (iteratedFDeriv ℝ 2 u) (closedBall x₀ s)) :
      (ΦN s : ℝ) ≤ V := NNReal.coe_le_coe.2 h.holderWith.nnholderNorm_le
  have hstep : ∀ s t, 1 ≤ s → s < t → t ≤ 3 / 2 →
      (ΦN s : ℝ) ≤ 1 / 2 * ΦN t + (A₀ * Mu) * (t - s) ^ (-(2 + (α : ℝ))) + C_sc * K :=
    fun _ _ hs1 hst ht => lowerOrder_iteration_step hα1 hC_sc hκpos hκle8 hκ_abs1 hκ_abs2
      hScaled hEll ha hb_norm hb_hol hc_norm hc_hol hu hMu hΦhol hΦle hK hs1 hst ht
  have hΦ1 := hAbs (f := fun s => (ΦN s : ℝ)) (by norm_num : (1 : ℝ) < 3 / 2)
    (by positivity) (by positivity) ⟨ΦN (3 / 2), fun _ ⟨s, hs, hEq⟩ =>
      hEq ▸ hΦle s _ ((hΦhol (3 / 2) (by norm_num)).mono (closedBall_subset_closedBall hs.2))⟩ hstep
  rw [show (3 / 2 - 1 : ℝ) = 1 / 2 by norm_num] at hΦ1
  refine (hΦhol 1 (by norm_num)).mono_const ?_
  rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (by positivity)]
  exact hΦ1.trans <| (show C_abs * (A₀ * Mu * (1 / 2 : ℝ) ^ (-(2 + (α : ℝ))) + C_sc * K) ≤
      C_abs * (A₀ * (Mu + K) * (1 / 2 : ℝ) ^ (-(2 + (α : ℝ))) + C_sc * (Mu + K)) by
        gcongr <;> linarith [Mu.coe_nonneg, K.coe_nonneg]).trans_eq (by dsimp [C_fin]; ring)

/-- **Scaled interior Schauder estimate with lower-order terms.** Let `0 < α < 1`, `λ ≤ Λ`, and
`M ≥ 0`. There exists a constant `C ≥ 0` depending only on `n`, `α`, `λ`, `Λ`, and `M` such that
whenever `a` is uniformly elliptic on `ball x₀ (2 r)` with `[a]_{α} r^α ≤ M`, `‖b‖ r ≤ M`,
`[b]_{α} r^{1+α} ≤ M`, `|c| r^2 ≤ M`, `[c]_{α} r^{2+α} ≤ M`, and `u` is `C²` on `ball x₀ (2 r)`
with `|u| ≤ Mu` and `D²u` qualitatively `α`-Hölder on every smaller closed ball, then
`[D²u]_{α; closedBall x₀ r} ≤ C (r^{-2-α} Mu + [L u]_{α; ball x₀ (2 r)})`. -/
theorem exists_holderOnWith_iteratedFDeriv_two_closedBall_lowerOrder
    {n : ℕ} {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1) (lam Lam : ℝ) (M : ℝ≥0) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
        {b : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
        {c : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
        {x₀ : EuclideanSpace ℝ (Fin (n + 1))} {r : ℝ} {Ka Kb Kc Mu K : ℝ≥0}
        {u : EuclideanSpace ℝ (Fin (n + 1)) → ℝ},
        0 < r → UniformlyEllipticOn (ball x₀ (2 * r)) a lam Lam →
        (∀ i j, HolderOnWith Ka α (fun x => a x i j) (ball x₀ (2 * r))) →
        (Ka : ℝ) * r ^ (α : ℝ) ≤ M → (∀ x ∈ ball x₀ (2 * r), ‖b x‖ * r ≤ M) →
        HolderOnWith Kb α b (ball x₀ (2 * r)) → (Kb : ℝ) * r ^ (1 + (α : ℝ)) ≤ M →
        (∀ x ∈ ball x₀ (2 * r), |c x| * r ^ 2 ≤ M) → HolderOnWith Kc α c (ball x₀ (2 * r)) →
        (Kc : ℝ) * r ^ (2 + (α : ℝ)) ≤ M → ContDiffOn ℝ 2 u (ball x₀ (2 * r)) →
        (∀ x ∈ ball x₀ (2 * r), |u x| ≤ Mu) →
        (∀ ρ < 2 * r, ∃ V : ℝ≥0, HolderOnWith V α (iteratedFDeriv ℝ 2 u) (closedBall x₀ ρ)) →
        HolderOnWith K α (nonDivergenceOp a b c u) (ball x₀ (2 * r)) →
        HolderOnWith (C * (r ^ (-(2 + (α : ℝ))) * Mu + K)).toNNReal α
          (iteratedFDeriv ℝ 2 u) (closedBall x₀ r) := by
  rcases le_or_gt lam 0 with hlam | hlam
  · exact ⟨0, le_rfl, fun _ hEll => absurd hEll.pos (not_lt.2 hlam)⟩
  obtain ⟨C₁, hC₁, hOne⟩ :=
    exists_holderOnWith_iteratedFDeriv_two_closedBall_one_lowerOrder hα hα1 hlam Lam M (n := n)
  refine ⟨C₁, hC₁, fun {a b c x₀ r Ka Kb Kc Mu K u} hr hEll ha hKa hb_norm hb_hol hKb
      hc_norm hc_hol hKc hu hMu hV hK => ?_⟩
  let E := Euc (n + 1); set e : E ≃L[ℝ] E := ContinuousLinearEquiv.smulLeft (Units.mk0 r hr.ne')
  have he (y : E) : e y = r • y := by simp [e, Units.smul_def]
  have hnorms : ‖(e.symm : E →L[ℝ] E)‖ ≤ r⁻¹ :=
    ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun y => by
      rw [ContinuousLinearEquiv.coe_coe, show e.symm y = r⁻¹ • y by
          rw [e.symm_apply_eq, he, smul_inv_smul₀ hr.ne'], norm_smul,
            Real.norm_of_nonneg (by positivity)]
  set x₁ : E := r⁻¹ • x₀
  have hx₁ : e x₁ = x₀ := by rw [he, smul_inv_smul₀ hr.ne']
  have hdist (y z : E) : dist (e y) (e z) = r * dist y z := by
    rw [he, he, dist_smul₀, Real.norm_of_nonneg hr.le]
  have hmB : MapsTo e (ball x₁ 2) (ball x₀ (2 * r)) := fun y hy => by
    rw [mem_ball] at hy ⊢; rw [← hx₁, hdist]; nlinarith
  have hpre : e ⁻¹' closedBall x₀ r = closedBall x₁ 1 := by
    ext y; rw [mem_preimage, mem_closedBall, mem_closedBall, ← hx₁, hdist]
    exact ⟨fun h => by nlinarith, fun h => by nlinarith⟩
  set a₁ : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := fun y => a (e y)
  set b₁ : E → E := fun y => r • b (e y); set c₁ : E → ℝ := fun y => r ^ 2 * c (e y)
  have hscale₂ {g : E → ℝ} {Kg : ℝ≥0} (hg : HolderOnWith Kg α g (ball x₀ (2 * r))) :
      HolderOnWith ((Kg * r ^ (2 + (α : ℝ))).toNNReal) α (fun y => r ^ 2 * g (e y)) (ball x₁ 2) :=
    HolderOnWith.of_dist_le fun y hy z hz => by
      rw [Real.dist_eq, ← mul_sub, abs_mul, abs_of_nonneg (sq_nonneg r), ← Real.dist_eq,
        Real.coe_toNNReal _ (by positivity)]
      have h := hg.dist_le (hmB hy) (hmB hz); rw [hdist, Real.mul_rpow hr.le dist_nonneg] at h
      exact (mul_le_mul_of_nonneg_left h (sq_nonneg r)).trans_eq
        (by rw [Real.rpow_add hr]; norm_cast; ring)
  have hL_eq {y} (hy : y ∈ ball x₁ 2) :
      nonDivergenceOp a₁ b₁ c₁ (u ∘ e) y = r ^ 2 * nonDivergenceOp a b c u (e y) := by
    have hdu1 : fderiv ℝ (u ∘ e) y = (fderiv ℝ u (e y)).comp (e : E →L[ℝ] E) := by
      rw [fderiv_comp y ((hu.contDiffAt (isOpen_ball.mem_nhds (hmB hy))).differentiableAt
        (by norm_num)) e.differentiableAt, e.fderiv]
    simp only [nonDivergenceOp_apply, a₁, b₁, c₁, e.fderiv_fderiv_comp_right_apply_apply, hdu1,
      ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, Function.comp_apply, he,
      map_smul, smul_apply, smul_eq_mul]
    simp_rw [← mul_assoc r r, mul_left_comm (a (r • y) _ _) (r * r), ← sq r,
      ← Finset.mul_sum]; ring
  have hres := hOne
    (UniformlyEllipticOn.of_bounds hEll.pos hEll.le (fun {y} hy ξ => hEll.lower_bound (hmB hy) ξ)
      (fun {y} hy η ξ => hEll.upper_bound (hmB hy) η ξ))
    (fun i j => by
      have h := (ha i j).comp ((LipschitzWith.of_dist_le_mul (K := ⟨r, hr.le⟩) fun y z =>
        (hdist y z).le).holderWith.holderOnWith (ball x₁ 2)) hmB
      rw [mul_one] at h; exact h.mono_const (by rw [← NNReal.coe_le_coe]; push_cast; exact hKa))
    (fun y hy => by
      dsimp [b₁]; rw [norm_smul, Real.norm_of_nonneg hr.le, mul_comm]; exact hb_norm (e y) (hmB hy))
    (HolderOnWith.of_dist_le fun y hy z hz => by
      dsimp [b₁]; rw [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_of_nonneg hr.le]
      have h := hb_hol.dist_le (hmB hy) (hmB hz)
      rw [dist_eq_norm, hdist, Real.mul_rpow hr.le dist_nonneg] at h
      calc r * ‖b (e y) - b (e z)‖
          ≤ r * ((Kb : ℝ) * (r ^ (α : ℝ) * dist y z ^ (α : ℝ))) :=
            mul_le_mul_of_nonneg_left h hr.le
        _ = ((Kb : ℝ) * r ^ (1 + (α : ℝ))) * dist y z ^ (α : ℝ) := by
            rw [Real.rpow_add hr, Real.rpow_one]; ring
        _ ≤ (M : ℝ) * dist y z ^ (α : ℝ) := by gcongr)
    (fun y hy => by
      show |r ^ 2 * c (e y)| ≤ M
      rw [abs_mul, abs_of_nonneg (sq_nonneg r), mul_comm]; exact hc_norm (e y) (hmB hy))
    ((hscale₂ hc_hol).mono_const (by rw [← NNReal.coe_le_coe,
      Real.coe_toNNReal _ (by positivity)]; exact hKc))
    (hu.comp e.contDiff.contDiffOn hmB) (fun y hy => hMu (e y) (hmB hy))
    (fun ρ hρ => by
      obtain ⟨V, hV'⟩ := hV (max (ρ * r) 0) (max_lt (mul_lt_mul_of_pos_right hρ hr) (by positivity))
      refine ⟨_, (hV'.iteratedFDeriv_comp_const_smul r fun y hy => ?_).congr fun y _ => by
        simp only [Function.comp_def, he]⟩
      rw [mem_closedBall] at hy ⊢; rw [← hx₁, he, dist_smul₀, Real.norm_of_nonneg hr.le, mul_comm]
      exact (mul_le_mul_of_nonneg_right hy hr.le).trans (le_max_left _ _))
    ((hscale₂ hK).congr fun y hy => (hL_eq hy).symm)
  refine (e.holderOnWith_iteratedFDeriv_of_comp_right (s := closedBall x₀ r)
    (by rw [hpre]; exact hres)).mono_const ?_
  rw [← NNReal.coe_le_coe]; push_cast
  have hpow : r ^ (-(2 + (α : ℝ))) = r⁻¹ ^ 2 * r⁻¹ ^ (α : ℝ) := by
    rw [Real.rpow_neg hr.le, Real.rpow_add hr, mul_inv, Real.inv_rpow hr.le, Real.rpow_two, inv_pow]
  have hk : r ^ (-(2 + (α : ℝ))) * r ^ (2 + (α : ℝ)) = 1 := by
    rw [← Real.rpow_add hr, neg_add_cancel, Real.rpow_zero]
  calc ((C₁ * (Mu + (K * r ^ (2 + (α : ℝ))).toNNReal)).toNNReal : ℝ) *
        ‖(e.symm : E →L[ℝ] E)‖ ^ 2 * ‖(e.symm : E →L[ℝ] E)‖ ^ (α : ℝ)
      ≤ C₁ * (Mu + K * r ^ (2 + (α : ℝ))) * r⁻¹ ^ 2 * r⁻¹ ^ (α : ℝ) := by
          rw [Real.coe_toNNReal _ (by positivity), Real.coe_toNNReal _ (by positivity)]; gcongr
    _ = C₁ * (r ^ (-(2 + (α : ℝ))) * Mu + K) := by
          rw [mul_assoc _ (r⁻¹ ^ 2), ← hpow, mul_assoc C₁]; congr 1
          rw [add_mul, mul_assoc _ _ (r ^ (-(2 + (α : ℝ)))), mul_comm (r ^ (2 + (α : ℝ))), hk,
            mul_one, mul_comm (Mu : ℝ)]
    _ ≤ (C₁ * (r ^ (-(2 + (α : ℝ))) * Mu + K)).toNNReal := Real.le_coe_toNNReal _

/-- **Fixed-radius interior `C^{2,α}` Schauder estimate with lower-order terms.**
Specializes `exists_holderOnWith_iteratedFDeriv_two_closedBall_lowerOrder` to unscaled coefficient
bounds at a fixed positive radius `r > 0`, allowing the constant `C` to depend on `r`. -/
theorem exists_holderOnWith_iteratedFDeriv_two_closedBall_fixedRadius {n : ℕ}
    {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1) (lam Lam : ℝ) (M : ℝ≥0) {r : ℝ} (hr : 0 < r) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
        {b : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
        {c : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
        {x₀ : EuclideanSpace ℝ (Fin (n + 1))} {Mu K : ℝ≥0}
        {u : EuclideanSpace ℝ (Fin (n + 1)) → ℝ},
        UniformlyEllipticOn (ball x₀ (2 * r)) a lam Lam →
        (∀ i j, HolderOnWith M α (fun x => a x i j) (ball x₀ (2 * r))) →
        (∀ x ∈ ball x₀ (2 * r), ‖b x‖ ≤ M) → HolderOnWith M α b (ball x₀ (2 * r)) →
        (∀ x ∈ ball x₀ (2 * r), |c x| ≤ M) → HolderOnWith M α c (ball x₀ (2 * r)) →
        ContDiffOn ℝ 2 u (ball x₀ (2 * r)) → (∀ x ∈ ball x₀ (2 * r), |u x| ≤ Mu) →
        (∀ ρ < 2 * r, ∃ V : ℝ≥0,
          HolderOnWith V α (iteratedFDeriv ℝ 2 u) (closedBall x₀ ρ)) →
        HolderOnWith K α (nonDivergenceOp a b c u) (ball x₀ (2 * r)) →
        HolderOnWith (C * (r ^ (-(2 + (α : ℝ))) * Mu + K)).toNNReal α
          (iteratedFDeriv ℝ 2 u) (closedBall x₀ r) := by
  let S : ℝ := r ^ (α : ℝ) + r + r ^ (1 + (α : ℝ)) + r ^ 2 + r ^ (2 + (α : ℝ))
  let M_sc : ℝ≥0 := M * S.toNNReal
  obtain ⟨C, hC, hEst⟩ :=
    exists_holderOnWith_iteratedFDeriv_two_closedBall_lowerOrder hα hα1 lam Lam M_sc (n := n)
  have hto {s : ℝ} (hs : 0 ≤ S - s) : (M : ℝ) * s ≤ M_sc :=
    mul_le_mul_of_nonneg_left ((sub_nonneg.1 hs).trans (Real.le_coe_toNNReal S)) M.coe_nonneg
  refine ⟨C, hC, fun hEll ha hb_bd hb_hol hc_bd hc_hol hu hMu hV hK =>
    hEst (Ka := M) (Kb := M) (Kc := M) hr hEll ha (hto (by dsimp [S]; ring_nf; positivity))
      (fun y hy => (mul_le_mul_of_nonneg_right (hb_bd y hy) hr.le).trans
        (hto (by dsimp [S]; ring_nf; positivity)))
      hb_hol (hto (by dsimp [S]; ring_nf; positivity))
      (fun y hy => (mul_le_mul_of_nonneg_right (hc_bd y hy) (sq_nonneg r)).trans
        (hto (by dsimp [S]; ring_nf; positivity)))
      hc_hol (hto (by dsimp [S]; ring_nf; positivity)) hu hMu hV hK⟩

end ScaledLowerOrder

end PDE.Schauder

end
