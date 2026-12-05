/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.PDE.MongeAmpere.Sb.TangentialW2sShift

import PaperLib.Analysis.EllipticPDE.HalfSpaceReflection
import TauCeti.Analysis.Sobolev.Wkp.Classical
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Pointwise Jacobi Shift PDE and Coefficient Bounds for Double Tangential Shifts

Establishes the a.e. non-divergence elliptic PDE identity and pointwise coefficient and
right-hand-side estimates for double tangential shifts `shiftDir2 S₁.X S₂.X u` of Monge–Ampère
solutions:

- `strongNonDivergenceOp_shiftDir2_ae`: identifies `strongNonDivergenceOp a 0 0 wW` a.e. on `Ω`
  with `jacobiShiftRHS u g S₁.X S₂.X` via `jacobi_shift_pde_id`.
- `inv_hessian_entry_le` and `inv_hessian_holder_lipschitz`: entrywise uniform and Lipschitz
  (`HolderOnWith` of exponent `1`) bounds for `(mongeAmpereHessian u x)⁻¹`.
- `jacobiShiftRHS_pointwise_le` and `jacobiShiftRHS_sub_pointwise_le`: pointwise bounds for
  `jacobiShiftRHS` and for differences of `jacobiShiftRHS` between two solutions.
-/

public section

noncomputable section

open PaperLib.PDE (jacobiShiftRHS jacobiShiftRHS_def jacobi_shift_pde_id mongeAmpereDet
  mongeAmpereHessian mongeAmpereHessian_apply mongeAmpereHessian_isSymm
  norm_iteratedFDeriv_fderiv_apply_open_le shiftDir2)
open Filter InnerProductSpace Matrix MeasureTheory Metric Set Topology TopologicalSpace
open scoped ContDiff ENNReal Matrix NNReal RealInnerProductSpace

namespace TauCeti.PDE

section TangentialW2s

private abbrev Euc (m : ℕ) := EuclideanSpace ℝ (Fin (m + 1))

theorem strongNonDivergenceOp_shiftDir2_ae {m : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hΩo : IsOpen Ω)
    {s : ℝ≥0∞} [Fact (1 ≤ s)]
    {a : EuclideanSpace ℝ (Fin (m + 1)) → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    {u g w : EuclideanSpace ℝ (Fin (m + 1)) → ℝ} (S₁ S₂ : DomainShiftFamily m Ω)
    (ha : ∀ x ∈ Ω, a x = (mongeAmpereHessian u x)⁻¹)
    (hu : ContDiffOn ℝ 4 u Ω) (hg : ContDiffOn ℝ 2 g Ω)
    (hg_pos : ∀ x ∈ Ω, 0 < g x) (hdet : ∀ x ∈ Ω, mongeAmpereDet u x = g x)
    (hw_cd : ContDiffOn ℝ 2 w Ω) (hw_eq : EqOn w (shiftDir2 S₁.X S₂.X u) Ω)
    (wW : Wkp volume ⟨Ω, hΩo⟩ s 2)
    (hwW : (Wkp.value 2 wW : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) =ᵐ[volume.restrict Ω] w) :
    strongNonDivergenceOp a 0 0 wW =ᵐ[volume.restrict Ω] jacobiShiftRHS u g S₁.X S₂.X := by
  have hgrad_ae := Wkp.iteratedGradient_ae_eq_of_contDiffOn (mu := volume) (Omega := ⟨Ω, hΩo⟩)
    (p := s) 1 wW hw_cd hwW
  filter_upwards [ae_restrict_mem hΩo.measurableSet, hgrad_ae] with x hx hgx
  have hcw : ContDiffAt ℝ 2 w x := hw_cd.contDiffAt (hΩo.mem_nhds hx)
  have hev : w =ᶠ[𝓝 x] shiftDir2 S₁.X S₂.X u :=
    Filter.eventually_of_mem (hΩo.mem_nhds hx) fun _ hy ↦ hw_eq hy
  rw [strongNonDivergenceOp_apply, hgx]
  simp only [Pi.zero_apply, inner_zero_left, zero_mul, add_zero]
  have hsum : ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
      a x i j * ⟪iteratedGradientChain w 1 x (EuclideanSpace.single i 1),
        EuclideanSpace.single j 1⟫_ℝ =
      ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
        (mongeAmpereHessian u x)⁻¹ i j *
          fderiv ℝ (fderiv ℝ (shiftDir2 S₁.X S₂.X u)) x
            (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [ha x hx, inner_iteratedGradientChain_one_eq_fderiv_fderiv hcw, hev.fderiv.fderiv_eq]
  rw [hsum, jacobi_shift_pde_id hΩo hu hg (S₁.contDiff_X.of_le (by norm_num)).contDiffOn
    (S₂.contDiff_X.of_le (by norm_num)).contDiffOn hg_pos hdet hx]

theorem inv_hessian_entry_le {m : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hΩo : IsOpen Ω)
    {u : EuclideanSpace ℝ (Fin (m + 1)) → ℝ} {lam_H Lam_H : ℝ} (_hlam_H : 0 < lam_H)
    (hu : ContDiffOn ℝ 2 u Ω)
    (hell : UniformlyEllipticOn Ω (mongeAmpereHessian u) lam_H Lam_H)
    {x : EuclideanSpace ℝ (Fin (m + 1))} (hx : x ∈ Ω) (i j : Fin (m + 1)) :
    |(mongeAmpereHessian u x)⁻¹ i j| ≤ lam_H⁻¹ := by
  have hsym : ∀ y ∈ Ω, (mongeAmpereHessian u y).IsSymm := fun y hy ↦
    mongeAmpereHessian_isSymm (hu.contDiffAt (hΩo.mem_nhds hy))
  have hinv_ell := uniformlyEllipticOn_inv_of_symm hell hsym
  have hup := (uniformlyEllipticOn_iff.1 hinv_ell).2.2 hx |>.2
    (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ))
  have hi : ‖(EuclideanSpace.single i (1 : ℝ) : Euc m)‖ = 1 := by simp [PiLp.norm_single]
  have hj : ‖(EuclideanSpace.single j (1 : ℝ) : Euc m)‖ = 1 := by simp [PiLp.norm_single]
  have hdot : (WithLp.ofLp (EuclideanSpace.single i (1 : ℝ))) ⬝ᵥ
      ((mongeAmpereHessian u x)⁻¹ *ᵥ WithLp.ofLp (EuclideanSpace.single j (1 : ℝ))) =
      (mongeAmpereHessian u x)⁻¹ i j := by
    simp [dotProduct, Matrix.mulVec, PiLp.single_apply]
  rwa [hdot, hi, hj, mul_one, mul_one] at hup

theorem inv_hessian_holder_lipschitz {m : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hΩo : IsOpen Ω)
    (hΩc : Convex ℝ Ω) {u : EuclideanSpace ℝ (Fin (m + 1)) → ℝ} {lam_H Lam_H M₃ : ℝ}
    (hlam_H : 0 < lam_H) (hM₃ : 0 ≤ M₃) (hu : ContDiffOn ℝ 3 u Ω)
    (hell : UniformlyEllipticOn Ω (mongeAmpereHessian u) lam_H Lam_H)
    (hu_det : ∀ x ∈ Ω, (mongeAmpereHessian u x).det ≠ 0)
    (hu3 : ∀ x ∈ Ω, ‖iteratedFDeriv ℝ 3 u x‖ ≤ M₃) :
    let K_a : ℝ := ((m + 1 : ℕ) : ℝ) ^ 2 * lam_H⁻¹ ^ 2 * M₃
    ∀ i j : Fin (m + 1),
      HolderOnWith K_a.toNNReal (1 : ℝ≥0)
        (fun x ↦ (mongeAmpereHessian u x)⁻¹ i j) Ω := by
  intro K_a i j
  have hlip2 : LipschitzOnWith M₃.toNNReal (fderiv ℝ (fderiv ℝ u)) Ω := by
    refine hΩc.lipschitzOnWith_of_nnNorm_hasFDerivWithin_le
      (f' := fderiv ℝ (fderiv ℝ (fderiv ℝ u))) (fun x hx ↦ ?_) (fun x hx ↦ ?_)
    · have hu2 : ContDiffOn ℝ 1 (fderiv ℝ (fderiv ℝ u)) Ω :=
        (hu.fderiv_of_isOpen (m := 2) hΩo (by norm_num)).fderiv_of_isOpen (m := 1) hΩo
          (by norm_num)
      exact ((hu2.contDiffAt (hΩo.mem_nhds hx)).differentiableAt one_ne_zero).hasFDerivAt
        |>.hasFDerivWithinAt
    · rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal M₃ hM₃]
      rw [← norm_iteratedFDeriv_one (𝕜 := ℝ), norm_iteratedFDeriv_fderiv,
        norm_iteratedFDeriv_fderiv]
      exact hu3 x hx
  refine HolderOnWith.of_dist_le fun x hx y hy ↦ ?_
  have hKa_nn : 0 ≤ K_a := by positivity
  rw [Real.dist_eq, NNReal.coe_one, Real.rpow_one, Real.coe_toNNReal K_a hKa_nn]
  have hres := matrix_inv_sub_inv (hu_det x hx) (hu_det y hy)
  have hent := congrFun (congrFun hres i) j
  change |((mongeAmpereHessian u x)⁻¹ - (mongeAmpereHessian u y)⁻¹) i j| ≤ _
  rw [hent]
  simp only [Matrix.mul_apply, Matrix.sub_apply]
  have hsum_eq :
      ∑ s : Fin (m + 1), (∑ r : Fin (m + 1),
        (mongeAmpereHessian u x)⁻¹ i r *
          (mongeAmpereHessian u y r s - mongeAmpereHessian u x r s)) *
        (mongeAmpereHessian u y)⁻¹ s j =
      ∑ s : Fin (m + 1), ∑ r : Fin (m + 1),
        (mongeAmpereHessian u x)⁻¹ i r *
          (mongeAmpereHessian u y r s - mongeAmpereHessian u x r s) *
          (mongeAmpereHessian u y)⁻¹ s j :=
    Finset.sum_congr rfl fun s _ ↦ Finset.sum_mul _ _ _
  rw [hsum_eq]
  have hlam_inv_nn : 0 ≤ lam_H⁻¹ := inv_nonneg.2 hlam_H.le
  have hterm : ∀ r s : Fin (m + 1),
      |(mongeAmpereHessian u x)⁻¹ i r *
        (mongeAmpereHessian u y r s - mongeAmpereHessian u x r s) *
        (mongeAmpereHessian u y)⁻¹ s j| ≤ lam_H⁻¹ ^ 2 * M₃ * dist x y := fun r s ↦ by
    rw [abs_mul, abs_mul]
    have h1 := inv_hessian_entry_le hΩo hlam_H (hu.of_le (by norm_num)) hell hx i r
    have h3 := inv_hessian_entry_le hΩo hlam_H (hu.of_le (by norm_num)) hell hy s j
    have h2 : |mongeAmpereHessian u y r s - mongeAmpereHessian u x r s| ≤ M₃ * dist x y := by
      have heq : mongeAmpereHessian u y r s - mongeAmpereHessian u x r s =
          (fderiv ℝ (fderiv ℝ u) y - fderiv ℝ (fderiv ℝ u) x)
            (EuclideanSpace.single r 1) (EuclideanSpace.single s 1) := by
        simp [mongeAmpereHessian_apply]
      rw [heq]
      have hr : ‖(EuclideanSpace.single r (1 : ℝ) : Euc m)‖ = 1 := by simp [PiLp.norm_single]
      have hs : ‖(EuclideanSpace.single s (1 : ℝ) : Euc m)‖ = 1 := by simp [PiLp.norm_single]
      have hhd := hlip2.dist_le_mul y hy x hx
      rw [Real.coe_toNNReal M₃ hM₃, dist_eq_norm, dist_comm y x] at hhd
      calc ‖(fderiv ℝ (fderiv ℝ u) y - fderiv ℝ (fderiv ℝ u) x)
              (EuclideanSpace.single r 1) (EuclideanSpace.single s 1)‖
          ≤ ‖fderiv ℝ (fderiv ℝ u) y - fderiv ℝ (fderiv ℝ u) x‖ *
              ‖(EuclideanSpace.single r (1 : ℝ) : Euc m)‖ *
              ‖(EuclideanSpace.single s (1 : ℝ) : Euc m)‖ :=
            ContinuousLinearMap.le_opNorm₂ _ _ _
        _ = ‖fderiv ℝ (fderiv ℝ u) y - fderiv ℝ (fderiv ℝ u) x‖ := by rw [hr, hs, mul_one, mul_one]
        _ ≤ M₃ * dist x y := hhd
    calc |(mongeAmpereHessian u x)⁻¹ i r| *
            |mongeAmpereHessian u y r s - mongeAmpereHessian u x r s| *
            |(mongeAmpereHessian u y)⁻¹ s j|
        ≤ lam_H⁻¹ * (M₃ * dist x y) * lam_H⁻¹ :=
          mul_le_mul (mul_le_mul h1 h2 (abs_nonneg _) hlam_inv_nn) h3 (abs_nonneg _)
            (mul_nonneg hlam_inv_nn (mul_nonneg hM₃ dist_nonneg))
      _ = lam_H⁻¹ ^ 2 * M₃ * dist x y := by ring
  calc |∑ s : Fin (m + 1), ∑ r : Fin (m + 1),
          (mongeAmpereHessian u x)⁻¹ i r *
            (mongeAmpereHessian u y r s - mongeAmpereHessian u x r s) *
            (mongeAmpereHessian u y)⁻¹ s j|
      ≤ ∑ s : Fin (m + 1), ∑ r : Fin (m + 1),
          |(mongeAmpereHessian u x)⁻¹ i r *
            (mongeAmpereHessian u y r s - mongeAmpereHessian u x r s) *
            (mongeAmpereHessian u y)⁻¹ s j| :=
        (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun _ _ ↦ Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ _s : Fin (m + 1), ∑ _r : Fin (m + 1), lam_H⁻¹ ^ 2 * M₃ * dist x y :=
        Finset.sum_le_sum fun s _ ↦ Finset.sum_le_sum fun r _ ↦ hterm r s
    _ = K_a * dist x y := by simp [K_a, Finset.sum_const, Finset.card_univ]; ring

theorem jacobiShiftRHS_pointwise_le {m : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hΩo : IsOpen Ω)
    {u g : EuclideanSpace ℝ (Fin (m + 1)) → ℝ} (S₁ S₂ : DomainShiftFamily m Ω)
    {lam_H Lam_H c_g K_g1 M₃ B_X₁ B_X₂ : ℝ}
    (hlam_H : 0 < lam_H) (hcg : 0 < c_g) (hKg1 : 0 ≤ K_g1) (hM₃ : 0 ≤ M₃)
    (hBX₁ : 0 ≤ B_X₁) (hBX₂ : 0 ≤ B_X₂)
    (hu : ContDiffOn ℝ 3 u Ω) (hell : UniformlyEllipticOn Ω (mongeAmpereHessian u) lam_H Lam_H)
    (hu_b : ∀ j ≤ 3, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ j u x‖ ≤ M₃)
    (hg_low : ∀ x ∈ Ω, c_g ≤ g x)
    (hg1_b : ∀ x ∈ Ω, ‖fderiv ℝ g x‖ ≤ K_g1)
    (hb₁ : ∀ j ≤ 4, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ j S₁.X x‖ ≤ B_X₁)
    (hb₂ : ∀ j ≤ 4, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ j S₂.X x‖ ≤ B_X₂)
    {x : EuclideanSpace ℝ (Fin (m + 1))} (hx : x ∈ Ω) :
    let n : ℝ := ((m + 1 : ℕ) : ℝ)
    let C_A' : ℝ := n ^ 2 * lam_H⁻¹ ^ 2 * M₃ * B_X₂
    let C_const : ℝ :=
      c_g⁻¹ * K_g1 * B_X₁ * B_X₂ + c_g⁻¹ ^ 2 * K_g1 ^ 2 * B_X₁ * B_X₂ +
      2 * n * B_X₁ * B_X₂ +
      n ^ 2 * C_A' * M₃ * B_X₁ +
      n ^ 2 * lam_H⁻¹ * (M₃ * B_X₂ * B_X₁ + M₃ * B_X₂ * B_X₁) +
      n ^ 2 * C_A' * (4 * M₃ * B_X₁) +
      n ^ 2 * lam_H⁻¹ * (4 * M₃ * B_X₁ * B_X₂ + 4 * M₃ * B_X₁ * B_X₂ + 2 * M₃ * B_X₁ * B_X₂)
    |jacobiShiftRHS u g S₁.X S₂.X x| ≤
      c_g⁻¹ * B_X₁ * B_X₂ * ‖iteratedFDeriv ℝ 2 g x‖ + C_const := by
  intro n C_A' C_const
  rw [jacobiShiftRHS_def]
  dsimp only
  set A := (mongeAmpereHessian u x)⁻¹
  set H' : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := Matrix.of fun i j ↦
    fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x (S₂.X x)
      (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
  set A' := -A * H' * A
  let q : Euc m → ℝ := fun y ↦ fderiv ℝ u y (S₁.X y)
  have hX₁0 : ‖S₁.X x‖ ≤ B_X₁ := by
    simpa [norm_iteratedFDeriv_zero] using hb₁ 0 (by norm_num) x hx
  have hX₁1 : ‖fderiv ℝ S₁.X x‖ ≤ B_X₁ := by
    simpa [norm_iteratedFDeriv_one] using hb₁ 1 (by norm_num) x hx
  have hX₁2 : ‖fderiv ℝ (fderiv ℝ S₁.X) x‖ ≤ B_X₁ := by
    rw [← norm_iteratedFDeriv_one (𝕜 := ℝ), norm_iteratedFDeriv_fderiv]
    exact hb₁ 2 (by norm_num) x hx
  have hX₁3 : ‖fderiv ℝ (fderiv ℝ (fderiv ℝ S₁.X)) x‖ ≤ B_X₁ := by
    rw [← norm_iteratedFDeriv_one (𝕜 := ℝ), norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_fderiv]
    exact hb₁ 3 (by norm_num) x hx
  have hX₂0 : ‖S₂.X x‖ ≤ B_X₂ := by
    simpa [norm_iteratedFDeriv_zero] using hb₂ 0 (by norm_num) x hx
  have hX₂1 : ‖fderiv ℝ S₂.X x‖ ≤ B_X₂ := by
    simpa [norm_iteratedFDeriv_one] using hb₂ 1 (by norm_num) x hx
  have hX₂2 : ‖fderiv ℝ (fderiv ℝ S₂.X) x‖ ≤ B_X₂ := by
    rw [← norm_iteratedFDeriv_one (𝕜 := ℝ), norm_iteratedFDeriv_fderiv]
    exact hb₂ 2 (by norm_num) x hx
  have hA_b : ∀ i j, |A i j| ≤ lam_H⁻¹ := fun i j ↦
    inv_hessian_entry_le hΩo hlam_H (hu.of_le (by norm_num)) hell hx i j
  have hH'_b : ∀ i j, |H' i j| ≤ M₃ * B_X₂ := fun i j ↦ by
    have h1 : ‖fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x‖ ≤ M₃ := by
      rw [← norm_iteratedFDeriv_one (𝕜 := ℝ), norm_iteratedFDeriv_fderiv,
        norm_iteratedFDeriv_fderiv]
      exact hu_b 3 (by norm_num) x hx
    have h2 : ‖(EuclideanSpace.single i (1 : ℝ) : Euc m)‖ = 1 := by simp [PiLp.norm_single]
    have h3 : ‖(EuclideanSpace.single j (1 : ℝ) : Euc m)‖ = 1 := by simp [PiLp.norm_single]
    have hle := ((fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x (S₂.X x)).le_opNorm₂
      (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)).trans
      (mul_le_mul (mul_le_mul_of_nonneg_right
        ((fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x).le_opNorm (S₂.X x)) (by positivity))
        h3.le (by positivity) (by positivity))
    rw [h2, mul_one, mul_one] at hle
    exact hle.trans (mul_le_mul h1 hX₂0 (norm_nonneg _) hM₃)
  have hA'_b : ∀ i j, |A' i j| ≤ C_A' := fun i j ↦ by
    have heq : A' i j = ∑ b : Fin (m + 1), ∑ a : Fin (m + 1), (-A i a) * H' a b * A b j := by
      simp only [A', Matrix.mul_apply, Matrix.neg_apply, Finset.sum_mul]
    rw [heq]
    have hterm : ∀ b a : Fin (m + 1), |(-A i a) * H' a b * A b j| ≤ lam_H⁻¹ ^ 2 * M₃ * B_X₂ :=
      fun b a ↦ by
        rw [abs_mul, abs_mul, abs_neg]
        calc |A i a| * |H' a b| * |A b j|
            ≤ lam_H⁻¹ * (M₃ * B_X₂) * lam_H⁻¹ :=
              mul_le_mul (mul_le_mul (hA_b i a) (hH'_b a b) (abs_nonneg _) (by positivity))
                (hA_b b j) (abs_nonneg _) (by positivity)
          _ = lam_H⁻¹ ^ 2 * M₃ * B_X₂ := by ring
    exact ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun _ _ ↦ Finset.abs_sum_le_sum_abs _ _)).trans
      ((Finset.sum_le_sum fun b _ ↦ Finset.sum_le_sum fun a _ ↦ hterm b a).trans_eq (by
        simp [C_A', n, Finset.sum_const, Finset.card_univ]; ring))
  have hq_cd : ContDiffOn ℝ 2 q Ω :=
    (hu.fderiv_of_isOpen (m := 2) hΩo (by norm_num)).clm_apply
      (S₁.contDiff_X.of_le (by norm_num)).contDiffOn
  have hq1_b : ‖fderiv ℝ q x‖ ≤ 2 * M₃ * B_X₁ := by
    simpa [q, norm_iteratedFDeriv_one] using norm_iteratedFDeriv_fderiv_apply_open_le hΩo hM₃
      hBX₁ hu (S₁.contDiff_X.of_le (by norm_num)).contDiffOn (k := 1) (m := 2) (by norm_num)
      (fun j hj z hz ↦ hu_b j (by omega) z hz)
      (fun j hj z hz ↦ hb₁ j (by omega) z hz) hx
  have hq2_b : ‖fderiv ℝ (fderiv ℝ q) x‖ ≤ 4 * M₃ * B_X₁ := by
    rw [← norm_iteratedFDeriv_one (𝕜 := ℝ), norm_iteratedFDeriv_fderiv]
    refine (norm_iteratedFDeriv_fderiv_apply_open_le hΩo hM₃
      hBX₁ hu (S₁.contDiff_X.of_le (by norm_num)).contDiffOn (k := 2) (m := 2) le_rfl
      (fun j hj z hz ↦ hu_b j (by omega) z hz)
      (fun j hj z hz ↦ hb₁ j (by omega) z hz) hx).trans_eq (by ring)
  have hu1_b : ‖fderiv ℝ u x‖ ≤ M₃ := by
    simpa [norm_iteratedFDeriv_one] using hu_b 1 (by norm_num) x hx
  have hu2_b : ‖fderiv ℝ (fderiv ℝ u) x‖ ≤ M₃ := by
    rw [← norm_iteratedFDeriv_one (𝕜 := ℝ), norm_iteratedFDeriv_fderiv]
    exact hu_b 2 (by norm_num) x hx
  have hg_inv_b : |(g x)⁻¹| ≤ c_g⁻¹ := by
    rw [abs_inv, abs_of_pos (lt_of_lt_of_le hcg (hg_low x hx))]
    exact inv_anti₀ hcg (hg_low x hx)
  have hT1_b : |(g x)⁻¹ * (fderiv ℝ (fderiv ℝ g) x (S₂.X x) (S₁.X x) +
        fderiv ℝ g x (fderiv ℝ S₁.X x (S₂.X x))) -
      (g x)⁻¹ ^ 2 * fderiv ℝ g x (S₂.X x) * fderiv ℝ g x (S₁.X x)| ≤
      c_g⁻¹ * B_X₁ * B_X₂ * ‖iteratedFDeriv ℝ 2 g x‖ +
        c_g⁻¹ * K_g1 * B_X₁ * B_X₂ + c_g⁻¹ ^ 2 * K_g1 ^ 2 * B_X₁ * B_X₂ := by
    have hd2g : ‖fderiv ℝ (fderiv ℝ g) x (S₂.X x) (S₁.X x)‖ ≤
        ‖iteratedFDeriv ℝ 2 g x‖ * B_X₂ * B_X₁ := by
      have hg2_eq : ‖fderiv ℝ (fderiv ℝ g) x‖ = ‖iteratedFDeriv ℝ 2 g x‖ := by
        rw [← norm_iteratedFDeriv_one (𝕜 := ℝ), norm_iteratedFDeriv_fderiv]
      rw [← hg2_eq]
      exact ((fderiv ℝ (fderiv ℝ g) x).le_opNorm₂ (S₂.X x) (S₁.X x)).trans
        (mul_le_mul (mul_le_mul_of_nonneg_left hX₂0 (norm_nonneg _)) hX₁0 (norm_nonneg _)
          (by positivity))
    have hdgX : ‖fderiv ℝ g x (fderiv ℝ S₁.X x (S₂.X x))‖ ≤ K_g1 * B_X₁ * B_X₂ :=
      (((fderiv ℝ g x).le_opNorm _).trans
        (mul_le_mul (hg1_b x hx) (((fderiv ℝ S₁.X x).le_opNorm _).trans
          (mul_le_mul hX₁1 hX₂0 (norm_nonneg _) hBX₁)) (norm_nonneg _) hKg1)).trans_eq
        (by ring)
    have hdg2 : |fderiv ℝ g x (S₂.X x)| ≤ K_g1 * B_X₂ :=
      ((fderiv ℝ g x).le_opNorm _).trans (mul_le_mul (hg1_b x hx) hX₂0 (norm_nonneg _) hKg1)
    have hdg1 : |fderiv ℝ g x (S₁.X x)| ≤ K_g1 * B_X₁ :=
      ((fderiv ℝ g x).le_opNorm _).trans (mul_le_mul (hg1_b x hx) hX₁0 (norm_nonneg _) hKg1)
    calc |(g x)⁻¹ * (fderiv ℝ (fderiv ℝ g) x (S₂.X x) (S₁.X x) +
            fderiv ℝ g x (fderiv ℝ S₁.X x (S₂.X x))) -
          (g x)⁻¹ ^ 2 * fderiv ℝ g x (S₂.X x) * fderiv ℝ g x (S₁.X x)|
        ≤ |(g x)⁻¹| * (‖fderiv ℝ (fderiv ℝ g) x (S₂.X x) (S₁.X x)‖ +
            ‖fderiv ℝ g x (fderiv ℝ S₁.X x (S₂.X x))‖) +
          |(g x)⁻¹| ^ 2 * |fderiv ℝ g x (S₂.X x)| * |fderiv ℝ g x (S₁.X x)| := by
          refine (abs_sub _ _).trans (add_le_add ?_ ?_)
          · rw [abs_mul]
            exact mul_le_mul_of_nonneg_left (abs_add_le _ _) (abs_nonneg _)
          · rw [abs_mul, abs_mul, abs_pow]
      _ ≤ c_g⁻¹ * (‖iteratedFDeriv ℝ 2 g x‖ * B_X₂ * B_X₁ + K_g1 * B_X₁ * B_X₂) +
            c_g⁻¹ ^ 2 * (K_g1 * B_X₂) * (K_g1 * B_X₁) := by
          refine add_le_add (mul_le_mul hg_inv_b (add_le_add hd2g hdgX) (by positivity)
            (by positivity)) ?_
          exact mul_le_mul (mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hg_inv_b 2) hdg2
            (abs_nonneg _) (by positivity)) hdg1 (abs_nonneg _) (by positivity)
      _ = _ := by ring
  have hT2_b : |2 * ∑ j : Fin (m + 1),
      fderiv ℝ (fderiv ℝ S₁.X) x (S₂.X x) (EuclideanSpace.single j 1) j| ≤
      2 * n * B_X₁ * B_X₂ := by
    have hterm : ∀ j : Fin (m + 1),
        |fderiv ℝ (fderiv ℝ S₁.X) x (S₂.X x) (EuclideanSpace.single j 1) j| ≤ B_X₁ * B_X₂ :=
      fun j ↦ by
        have h1 : |fderiv ℝ (fderiv ℝ S₁.X) x (S₂.X x) (EuclideanSpace.single j 1) j| ≤
            ‖fderiv ℝ (fderiv ℝ S₁.X) x (S₂.X x) (EuclideanSpace.single j 1)‖ := by
          rw [← Real.norm_eq_abs]; exact PiLp.norm_apply_le _ j
        have h2 : ‖(EuclideanSpace.single j (1 : ℝ) : Euc m)‖ = 1 := by simp [PiLp.norm_single]
        have h3 := (fderiv ℝ (fderiv ℝ S₁.X) x).le_opNorm₂ (S₂.X x) (EuclideanSpace.single j 1)
        refine h1.trans (h3.trans ?_)
        rw [h2, mul_one]
        exact mul_le_mul hX₁2 hX₂0 (norm_nonneg _) hBX₁
    rw [abs_mul, abs_of_pos two_pos]
    calc 2 * |∑ j : Fin (m + 1),
            fderiv ℝ (fderiv ℝ S₁.X) x (S₂.X x) (EuclideanSpace.single j 1) j|
        ≤ 2 * ∑ j : Fin (m + 1),
            |fderiv ℝ (fderiv ℝ S₁.X) x (S₂.X x) (EuclideanSpace.single j 1) j| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) two_pos.le
      _ ≤ 2 * ∑ _j : Fin (m + 1), B_X₁ * B_X₂ :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ hterm j) two_pos.le
      _ = 2 * n * B_X₁ * B_X₂ := by simp [n, Finset.sum_const, Finset.card_univ]; ring
  have hsum_b : ∀ (f : Fin (m + 1) → Fin (m + 1) → ℝ) (B : ℝ),
      (∀ i j, |f i j| ≤ B) → |∑ i, ∑ j, f i j| ≤ n ^ 2 * B := fun f B hf ↦
    ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun _ _ ↦ Finset.abs_sum_le_sum_abs _ _)).trans
      ((Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hf i j).trans_eq (by
        simp [n, Finset.sum_const, Finset.card_univ]; ring))
  have hT3_b : |∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
      A' i j * fderiv ℝ u x (fderiv ℝ (fderiv ℝ S₁.X) x
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1))| ≤
      n ^ 2 * (C_A' * (M₃ * B_X₁)) := by
    refine hsum_b _ _ fun i j ↦ ?_
    rw [abs_mul]
    have hi : ‖(EuclideanSpace.single i (1 : ℝ) : Euc m)‖ = 1 := by simp [PiLp.norm_single]
    have hj : ‖(EuclideanSpace.single j (1 : ℝ) : Euc m)‖ = 1 := by simp [PiLp.norm_single]
    have harg : ‖fderiv ℝ (fderiv ℝ S₁.X) x (EuclideanSpace.single i 1)
        (EuclideanSpace.single j 1)‖ ≤ B_X₁ := by
      refine ((fderiv ℝ (fderiv ℝ S₁.X) x).le_opNorm₂ _ _).trans ?_
      rw [hi, hj, mul_one, mul_one]; exact hX₁2
    have hval : |fderiv ℝ u x (fderiv ℝ (fderiv ℝ S₁.X) x
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1))| ≤ M₃ * B_X₁ :=
      ((fderiv ℝ u x).le_opNorm _).trans (mul_le_mul hu1_b harg (norm_nonneg _) hM₃)
    exact mul_le_mul (hA'_b i j) hval (abs_nonneg _) (by positivity)
  have hT4_b : |∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
      A i j * (fderiv ℝ (fderiv ℝ u) x (S₂.X x) (fderiv ℝ (fderiv ℝ S₁.X) x
          (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) +
        fderiv ℝ u x (fderiv ℝ (fderiv ℝ (fderiv ℝ S₁.X)) x (S₂.X x)
          (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)))| ≤
      n ^ 2 * (lam_H⁻¹ * (M₃ * B_X₂ * B_X₁ + M₃ * B_X₂ * B_X₁)) := by
    refine hsum_b _ _ fun i j ↦ ?_
    rw [abs_mul]
    have hi : ‖(EuclideanSpace.single i (1 : ℝ) : Euc m)‖ = 1 := by simp [PiLp.norm_single]
    have hj : ‖(EuclideanSpace.single j (1 : ℝ) : Euc m)‖ = 1 := by simp [PiLp.norm_single]
    have hd2X : ‖fderiv ℝ (fderiv ℝ S₁.X) x (EuclideanSpace.single i 1)
        (EuclideanSpace.single j 1)‖ ≤ B_X₁ := by
      refine ((fderiv ℝ (fderiv ℝ S₁.X) x).le_opNorm₂ _ _).trans ?_
      rw [hi, hj, mul_one, mul_one]; exact hX₁2
    have hd3X : ‖fderiv ℝ (fderiv ℝ (fderiv ℝ S₁.X)) x (S₂.X x) (EuclideanSpace.single i 1)
        (EuclideanSpace.single j 1)‖ ≤ B_X₁ * B_X₂ := by
      refine ((fderiv ℝ (fderiv ℝ (fderiv ℝ S₁.X)) x (S₂.X x)).le_opNorm₂ _ _).trans ?_
      rw [hi, hj, mul_one, mul_one]
      exact ((fderiv ℝ (fderiv ℝ (fderiv ℝ S₁.X)) x).le_opNorm _).trans
        (mul_le_mul hX₁3 hX₂0 (norm_nonneg _) hBX₁)
    have hp1 : |fderiv ℝ (fderiv ℝ u) x (S₂.X x) (fderiv ℝ (fderiv ℝ S₁.X) x
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1))| ≤ M₃ * B_X₂ * B_X₁ :=
      ((fderiv ℝ (fderiv ℝ u) x).le_opNorm₂ _ _).trans
        (mul_le_mul (mul_le_mul hu2_b hX₂0 (norm_nonneg _) hM₃) hd2X (norm_nonneg _)
          (by positivity))
    have hp2 : |fderiv ℝ u x (fderiv ℝ (fderiv ℝ (fderiv ℝ S₁.X)) x (S₂.X x)
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1))| ≤ M₃ * B_X₂ * B_X₁ :=
      (((fderiv ℝ u x).le_opNorm _).trans (mul_le_mul hu1_b hd3X (norm_nonneg _) hM₃)).trans_eq
        (by ring)
    exact mul_le_mul (hA_b i j) ((abs_add_le _ _).trans (add_le_add hp1 hp2))
      (abs_nonneg _) (by positivity)
  have hT5_b : |∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
      A' i j * fderiv ℝ (fderiv ℝ q) x
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)| ≤
      n ^ 2 * (C_A' * (4 * M₃ * B_X₁)) := by
    refine hsum_b _ _ fun i j ↦ ?_
    rw [abs_mul]
    have hi : ‖(EuclideanSpace.single i (1 : ℝ) : Euc m)‖ = 1 := by simp [PiLp.norm_single]
    have hj : ‖(EuclideanSpace.single j (1 : ℝ) : Euc m)‖ = 1 := by simp [PiLp.norm_single]
    have hv : |fderiv ℝ (fderiv ℝ q) x (EuclideanSpace.single i 1)
        (EuclideanSpace.single j 1)| ≤ 4 * M₃ * B_X₁ := by
      refine ((fderiv ℝ (fderiv ℝ q) x).le_opNorm₂ _ _).trans ?_
      rw [hi, hj, mul_one, mul_one]; exact hq2_b
    exact mul_le_mul (hA'_b i j) hv (abs_nonneg _) (by positivity)
  have hT6_b : |∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
      A i j * (fderiv ℝ (fderiv ℝ q) x (EuclideanSpace.single i 1)
          (fderiv ℝ S₂.X x (EuclideanSpace.single j 1)) +
        fderiv ℝ (fderiv ℝ q) x (EuclideanSpace.single j 1)
          (fderiv ℝ S₂.X x (EuclideanSpace.single i 1)) +
        fderiv ℝ q x (fderiv ℝ (fderiv ℝ S₂.X) x
          (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)))| ≤
      n ^ 2 * (lam_H⁻¹ *
        (4 * M₃ * B_X₁ * B_X₂ + 4 * M₃ * B_X₁ * B_X₂ + 2 * M₃ * B_X₁ * B_X₂)) := by
    refine hsum_b _ _ fun i j ↦ ?_
    rw [abs_mul]
    have hi : ‖(EuclideanSpace.single i (1 : ℝ) : Euc m)‖ = 1 := by simp [PiLp.norm_single]
    have hj : ‖(EuclideanSpace.single j (1 : ℝ) : Euc m)‖ = 1 := by simp [PiLp.norm_single]
    have hdxj : ‖fderiv ℝ S₂.X x (EuclideanSpace.single j 1)‖ ≤ B_X₂ := by
      refine ((fderiv ℝ S₂.X x).le_opNorm _).trans ?_; rw [hj, mul_one]; exact hX₂1
    have hdxi : ‖fderiv ℝ S₂.X x (EuclideanSpace.single i 1)‖ ≤ B_X₂ := by
      refine ((fderiv ℝ S₂.X x).le_opNorm _).trans ?_; rw [hi, mul_one]; exact hX₂1
    have hd2x : ‖fderiv ℝ (fderiv ℝ S₂.X) x (EuclideanSpace.single i 1)
        (EuclideanSpace.single j 1)‖ ≤ B_X₂ := by
      refine ((fderiv ℝ (fderiv ℝ S₂.X) x).le_opNorm₂ _ _).trans ?_
      rw [hi, hj, mul_one, mul_one]; exact hX₂2
    have hq_ij : |fderiv ℝ (fderiv ℝ q) x (EuclideanSpace.single i 1)
        (fderiv ℝ S₂.X x (EuclideanSpace.single j 1))| ≤ 4 * M₃ * B_X₁ * B_X₂ := by
      refine ((fderiv ℝ (fderiv ℝ q) x).le_opNorm₂ _ _).trans ?_
      rw [hi, mul_one]
      exact mul_le_mul hq2_b hdxj (norm_nonneg _) (by positivity)
    have hq_ji : |fderiv ℝ (fderiv ℝ q) x (EuclideanSpace.single j 1)
        (fderiv ℝ S₂.X x (EuclideanSpace.single i 1))| ≤ 4 * M₃ * B_X₁ * B_X₂ := by
      refine ((fderiv ℝ (fderiv ℝ q) x).le_opNorm₂ _ _).trans ?_
      rw [hj, mul_one]
      exact mul_le_mul hq2_b hdxi (norm_nonneg _) (by positivity)
    have hq_d2 : |fderiv ℝ q x (fderiv ℝ (fderiv ℝ S₂.X) x
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1))| ≤ 2 * M₃ * B_X₁ * B_X₂ :=
      ((fderiv ℝ q x).le_opNorm _).trans (mul_le_mul hq1_b hd2x (norm_nonneg _) (by positivity))
    have hbr : |fderiv ℝ (fderiv ℝ q) x (EuclideanSpace.single i 1)
          (fderiv ℝ S₂.X x (EuclideanSpace.single j 1)) +
        fderiv ℝ (fderiv ℝ q) x (EuclideanSpace.single j 1)
          (fderiv ℝ S₂.X x (EuclideanSpace.single i 1)) +
        fderiv ℝ q x (fderiv ℝ (fderiv ℝ S₂.X) x
          (EuclideanSpace.single i 1) (EuclideanSpace.single j 1))| ≤
        4 * M₃ * B_X₁ * B_X₂ + 4 * M₃ * B_X₁ * B_X₂ + 2 * M₃ * B_X₁ * B_X₂ :=
      (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add hq_ij hq_ji)) hq_d2)
    exact mul_le_mul (hA_b i j) hbr (abs_nonneg _) (by positivity)
  have htri : ∀ t1 t2 t3 t4 t5 t6 : ℝ,
      |t1 + t2 + t3 + t4 - t5 + t6| ≤ |t1| + |t2| + |t3| + |t4| + |t5| + |t6| := by
    intro t1 t2 t3 t4 t5 t6
    calc |t1 + t2 + t3 + t4 - t5 + t6|
        ≤ |t1 + t2 + t3 + t4 - t5| + |t6| := abs_add_le _ _
      _ ≤ |t1 + t2 + t3 + t4| + |t5| + |t6| := by linarith [abs_sub t1 t5, abs_sub (t1+t2+t3+t4) t5]
      _ ≤ |t1 + t2 + t3| + |t4| + |t5| + |t6| := by linarith [abs_add_le (t1+t2+t3) t4]
      _ ≤ |t1 + t2| + |t3| + |t4| + |t5| + |t6| := by linarith [abs_add_le (t1+t2) t3]
      _ ≤ |t1| + |t2| + |t3| + |t4| + |t5| + |t6| := by linarith [abs_add_le t1 t2]
  have hcomb := (htri _ _ _ _ _ _).trans
    (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add hT1_b hT2_b) hT3_b) hT4_b)
      hT5_b) hT6_b)
  linarith

private lemma jacobiShiftRHS_sub_sum_b {m : ℕ} (f : Fin (m + 1) → Fin (m + 1) → ℝ) (B : ℝ)
    (hf : ∀ i j, |f i j| ≤ B) : |∑ i, ∑ j, f i j| ≤ ((m + 1 : ℕ) : ℝ) ^ 2 * B :=
  ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun _ _ ↦ Finset.abs_sum_le_sum_abs _ _)).trans
    ((Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hf i j).trans_eq (by
      simp [Finset.sum_const, Finset.card_univ]; ring))

private lemma jacobiShiftRHS_sub_T4 {m : ℕ}
    {Ω : Set (Euc m)} {u₁ u₂ : Euc m → ℝ} {S₁ S₂ : DomainShiftFamily m Ω}
    {lam_H M₃ B_X₁ B_X₂ δ C_A : ℝ}
    (hlam_H : 0 < lam_H) (hM₃ : 0 ≤ M₃) (hBX₁ : 0 ≤ B_X₁) (hBX₂ : 0 ≤ B_X₂) (hδ : 0 ≤ δ)
    (hCA : 0 ≤ C_A)
    (hu₁_b : ∀ j ≤ 3, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ j u₁ x‖ ≤ M₃)
    {x : Euc m} (hx : x ∈ Ω)
    (hX₁2 : ‖fderiv ℝ (fderiv ℝ S₁.X) x‖ ≤ B_X₁)
    (hX₁3 : ‖fderiv ℝ (fderiv ℝ (fderiv ℝ S₁.X)) x‖ ≤ B_X₁)
    (hX₂0 : ‖S₂.X x‖ ≤ B_X₂)
    (hdu1 : ‖fderiv ℝ u₁ x - fderiv ℝ u₂ x‖ ≤ δ)
    (hdu2 : ‖fderiv ℝ (fderiv ℝ u₁) x - fderiv ℝ (fderiv ℝ u₂) x‖ ≤ δ)
    {A₁ A₂ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (hA₂_b : ∀ i j, |A₂ i j| ≤ lam_H⁻¹)
    (hdA_b : ∀ i j, |A₁ i j - A₂ i j| ≤ C_A * δ) :
    |∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
      (A₁ i j * (fderiv ℝ (fderiv ℝ u₁) x (S₂.X x) (fderiv ℝ (fderiv ℝ S₁.X) x
            (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) +
          fderiv ℝ u₁ x (fderiv ℝ (fderiv ℝ (fderiv ℝ S₁.X)) x (S₂.X x)
            (EuclideanSpace.single i 1) (EuclideanSpace.single j 1))) -
        A₂ i j * (fderiv ℝ (fderiv ℝ u₂) x (S₂.X x) (fderiv ℝ (fderiv ℝ S₁.X) x
            (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) +
          fderiv ℝ u₂ x (fderiv ℝ (fderiv ℝ (fderiv ℝ S₁.X)) x (S₂.X x)
            (EuclideanSpace.single i 1) (EuclideanSpace.single j 1))))| ≤
      ((m + 1 : ℕ) : ℝ) ^ 2 * (C_A * (M₃ * B_X₂ * B_X₁ + M₃ * B_X₂ * B_X₁) +
        lam_H⁻¹ * (B_X₂ * B_X₁ + B_X₂ * B_X₁)) * δ := by
  refine (jacobiShiftRHS_sub_sum_b _ ((C_A * (M₃ * B_X₂ * B_X₁ + M₃ * B_X₂ * B_X₁) +
    lam_H⁻¹ * (B_X₂ * B_X₁ + B_X₂ * B_X₁)) * δ) ?_).trans_eq (by ring)
  ·   intro i j
      let arg2 := fderiv ℝ (fderiv ℝ S₁.X) x (EuclideanSpace.single i 1)
        (EuclideanSpace.single j 1)
      let arg3 := fderiv ℝ (fderiv ℝ (fderiv ℝ S₁.X)) x (S₂.X x)
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
      have hi : ‖(EuclideanSpace.single i (1 : ℝ) : Euc m)‖ = 1 := by simp [PiLp.norm_single]
      have hj : ‖(EuclideanSpace.single j (1 : ℝ) : Euc m)‖ = 1 := by simp [PiLp.norm_single]
      have harg2 : ‖arg2‖ ≤ B_X₁ :=
        (((fderiv ℝ (fderiv ℝ S₁.X) x).le_opNorm₂
          (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)).trans_eq
          (by rw [hi, hj, mul_one, mul_one])).trans hX₁2
      have harg3_op : ‖fderiv ℝ (fderiv ℝ (fderiv ℝ S₁.X)) x (S₂.X x)‖ ≤ B_X₁ * B_X₂ :=
        ((fderiv ℝ (fderiv ℝ (fderiv ℝ S₁.X)) x).le_opNorm (S₂.X x)).trans
          (mul_le_mul hX₁3 hX₂0 (norm_nonneg _) hBX₁)
      have harg3 : ‖arg3‖ ≤ B_X₁ * B_X₂ :=
        (((fderiv ℝ (fderiv ℝ (fderiv ℝ S₁.X)) x (S₂.X x)).le_opNorm₂
          (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)).trans_eq
          (by rw [hi, hj, mul_one, mul_one])).trans harg3_op
      have hu₁2_b : ‖fderiv ℝ (fderiv ℝ u₁) x‖ ≤ M₃ := by
        rw [← norm_iteratedFDeriv_one (𝕜 := ℝ), norm_iteratedFDeriv_fderiv]
        exact hu₁_b 2 (by norm_num) x hx
      have hu₁1_b : ‖fderiv ℝ u₁ x‖ ≤ M₃ := by
        rw [← norm_iteratedFDeriv_one (𝕜 := ℝ)]
        exact hu₁_b 1 (by norm_num) x hx
      have hv1 : |fderiv ℝ (fderiv ℝ u₁) x (S₂.X x) arg2 + fderiv ℝ u₁ x arg3| ≤
          M₃ * B_X₂ * B_X₁ + M₃ * B_X₂ * B_X₁ := by
        have p1 : |fderiv ℝ (fderiv ℝ u₁) x (S₂.X x) arg2| ≤ M₃ * B_X₂ * B_X₁ :=
          ((fderiv ℝ (fderiv ℝ u₁) x).le_opNorm₂ (S₂.X x) arg2).trans
            (mul_le_mul (mul_le_mul hu₁2_b hX₂0 (norm_nonneg _) hM₃) harg2 (norm_nonneg _)
              (by positivity))
        have p2 : |fderiv ℝ u₁ x arg3| ≤ M₃ * B_X₂ * B_X₁ :=
          (((fderiv ℝ u₁ x).le_opNorm arg3).trans
            (mul_le_mul hu₁1_b harg3 (norm_nonneg _) hM₃)).trans_eq (by ring)
        exact (abs_add_le _ _).trans (add_le_add p1 p2)
      have hdv : |(fderiv ℝ (fderiv ℝ u₁) x (S₂.X x) arg2 + fderiv ℝ u₁ x arg3) -
          (fderiv ℝ (fderiv ℝ u₂) x (S₂.X x) arg2 + fderiv ℝ u₂ x arg3)| ≤
          (B_X₂ * B_X₁ + B_X₂ * B_X₁) * δ := by
        have d1 : |fderiv ℝ (fderiv ℝ u₁) x (S₂.X x) arg2 -
            fderiv ℝ (fderiv ℝ u₂) x (S₂.X x) arg2| ≤ B_X₂ * B_X₁ * δ := by
          have heq : fderiv ℝ (fderiv ℝ u₁) x (S₂.X x) arg2 -
              fderiv ℝ (fderiv ℝ u₂) x (S₂.X x) arg2 =
              (fderiv ℝ (fderiv ℝ u₁) x - fderiv ℝ (fderiv ℝ u₂) x) (S₂.X x) arg2 := rfl
          rw [heq]
          exact (((fderiv ℝ (fderiv ℝ u₁) x - fderiv ℝ (fderiv ℝ u₂) x).le_opNorm₂
            (S₂.X x) arg2).trans
            (mul_le_mul (mul_le_mul hdu2 hX₂0 (norm_nonneg _) hδ) harg2 (norm_nonneg _)
              (by positivity))).trans_eq (by ring)
        have d2 : |fderiv ℝ u₁ x arg3 - fderiv ℝ u₂ x arg3| ≤ B_X₂ * B_X₁ * δ := by
          have heq : fderiv ℝ u₁ x arg3 - fderiv ℝ u₂ x arg3 =
              (fderiv ℝ u₁ x - fderiv ℝ u₂ x) arg3 := rfl
          rw [heq]
          exact (((fderiv ℝ u₁ x - fderiv ℝ u₂ x).le_opNorm arg3).trans
            (mul_le_mul hdu1 harg3 (norm_nonneg _) hδ)).trans_eq (by ring)
        have heq' : (fderiv ℝ (fderiv ℝ u₁) x (S₂.X x) arg2 + fderiv ℝ u₁ x arg3) -
            (fderiv ℝ (fderiv ℝ u₂) x (S₂.X x) arg2 + fderiv ℝ u₂ x arg3) =
            (fderiv ℝ (fderiv ℝ u₁) x (S₂.X x) arg2 -
              fderiv ℝ (fderiv ℝ u₂) x (S₂.X x) arg2) +
            (fderiv ℝ u₁ x arg3 - fderiv ℝ u₂ x arg3) := by ring
        rw [heq']
        exact (abs_add_le _ _).trans (by linarith)
      have hsplit : A₁ i j * (fderiv ℝ (fderiv ℝ u₁) x (S₂.X x) arg2 + fderiv ℝ u₁ x arg3) -
          A₂ i j * (fderiv ℝ (fderiv ℝ u₂) x (S₂.X x) arg2 + fderiv ℝ u₂ x arg3) =
          (A₁ i j - A₂ i j) * (fderiv ℝ (fderiv ℝ u₁) x (S₂.X x) arg2 + fderiv ℝ u₁ x arg3) +
          A₂ i j * ((fderiv ℝ (fderiv ℝ u₁) x (S₂.X x) arg2 + fderiv ℝ u₁ x arg3) -
            (fderiv ℝ (fderiv ℝ u₂) x (S₂.X x) arg2 + fderiv ℝ u₂ x arg3)) := by ring
      rw [hsplit]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul]
      exact (add_le_add (mul_le_mul (hdA_b i j) hv1 (abs_nonneg _) (by positivity))
        (mul_le_mul (hA₂_b i j) hdv (abs_nonneg _) (by positivity))).trans_eq (by ring)

private lemma jacobiShiftRHS_sub_T5 {m : ℕ}
    {Ω : Set (Euc m)} (hΩo : IsOpen Ω)
    {u₁ u₂ : Euc m → ℝ} (S₁ : DomainShiftFamily m Ω)
    {M₃ B_X₁ δ C_A' C_dA' : ℝ}
    (hM₃ : 0 ≤ M₃) (hBX₁ : 0 ≤ B_X₁) (hδ : 0 ≤ δ) (hCA' : 0 ≤ C_A') (hCdA' : 0 ≤ C_dA')
    (hu₁ : ContDiffOn ℝ 3 u₁ Ω)
    (hu₁_b : ∀ j ≤ 3, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ j u₁ x‖ ≤ M₃)
    (hb₁ : ∀ j ≤ 4, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ j S₁.X x‖ ≤ B_X₁)
    {x : Euc m} (hx : x ∈ Ω)
    (hdq2_b : ‖fderiv ℝ (fderiv ℝ (fun y ↦ fderiv ℝ u₁ y (S₁.X y))) x -
      fderiv ℝ (fderiv ℝ (fun y ↦ fderiv ℝ u₂ y (S₁.X y))) x‖ ≤ 4 * δ * B_X₁)
    {A'₁ A'₂ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (hA'₂_b : ∀ i j, |A'₂ i j| ≤ C_A')
    (hdA'_b : ∀ i j, |A'₁ i j - A'₂ i j| ≤ C_dA' * δ) :
    let q₁ : Euc m → ℝ := fun y ↦ fderiv ℝ u₁ y (S₁.X y)
    let q₂ : Euc m → ℝ := fun y ↦ fderiv ℝ u₂ y (S₁.X y)
    |∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
      (A'₁ i j * fderiv ℝ (fderiv ℝ q₁) x
          (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) -
        A'₂ i j * fderiv ℝ (fderiv ℝ q₂) x
          (EuclideanSpace.single i 1) (EuclideanSpace.single j 1))| ≤
      ((m + 1 : ℕ) : ℝ) ^ 2 * (C_dA' * (4 * M₃ * B_X₁) + C_A' * (4 * B_X₁)) * δ := by
  intro q₁ q₂
  refine (jacobiShiftRHS_sub_sum_b _ ((C_dA' * (4 * M₃ * B_X₁) + C_A' * (4 * B_X₁)) * δ)
    ?_).trans_eq (by ring)
  ·   intro i j
      have hi : ‖(EuclideanSpace.single i (1 : ℝ) : Euc m)‖ = 1 := by simp [PiLp.norm_single]
      have hj : ‖(EuclideanSpace.single j (1 : ℝ) : Euc m)‖ = 1 := by simp [PiLp.norm_single]
      have hq₁_2b : ‖fderiv ℝ (fderiv ℝ q₁) x‖ ≤ 4 * M₃ * B_X₁ := by
        rw [← norm_iteratedFDeriv_one (𝕜 := ℝ), norm_iteratedFDeriv_fderiv]
        refine (norm_iteratedFDeriv_fderiv_apply_open_le hΩo hM₃
          hBX₁ hu₁ (S₁.contDiff_X.of_le (by norm_num)).contDiffOn (k := 2) (m := 2) le_rfl
          (fun r hr z hz ↦ hu₁_b r (by omega) z hz)
          (fun r hr z hz ↦ hb₁ r (by omega) z hz) hx).trans_eq (by ring)
      have h1 : |fderiv ℝ (fderiv ℝ q₁) x
          (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)| ≤ 4 * M₃ * B_X₁ := by
        refine ((fderiv ℝ (fderiv ℝ q₁) x).le_opNorm₂ _ _).trans ?_
        rw [hi, hj, mul_one, mul_one]; exact hq₁_2b
      have h2 : |fderiv ℝ (fderiv ℝ q₁) x (EuclideanSpace.single i 1)
            (EuclideanSpace.single j 1) -
          fderiv ℝ (fderiv ℝ q₂) x (EuclideanSpace.single i 1)
            (EuclideanSpace.single j 1)| ≤ 4 * δ * B_X₁ := by
        have heq : fderiv ℝ (fderiv ℝ q₁) x (EuclideanSpace.single i 1)
              (EuclideanSpace.single j 1) -
            fderiv ℝ (fderiv ℝ q₂) x (EuclideanSpace.single i 1)
              (EuclideanSpace.single j 1) =
            (fderiv ℝ (fderiv ℝ q₁) x - fderiv ℝ (fderiv ℝ q₂) x)
              (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := rfl
        rw [heq]
        refine ((fderiv ℝ (fderiv ℝ q₁) x - fderiv ℝ (fderiv ℝ q₂) x).le_opNorm₂ _ _).trans ?_
        rw [hi, hj, mul_one, mul_one]; exact hdq2_b
      have hsplit : A'₁ i j * fderiv ℝ (fderiv ℝ q₁) x
            (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) -
          A'₂ i j * fderiv ℝ (fderiv ℝ q₂) x
            (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) =
          (A'₁ i j - A'₂ i j) * fderiv ℝ (fderiv ℝ q₁) x
            (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) +
          A'₂ i j * (fderiv ℝ (fderiv ℝ q₁) x
            (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) -
            fderiv ℝ (fderiv ℝ q₂) x
            (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) := by ring
      rw [hsplit]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul]
      exact (add_le_add (mul_le_mul (hdA'_b i j) h1 (abs_nonneg _) (by positivity))
        (mul_le_mul (hA'₂_b i j) h2 (abs_nonneg _) (by positivity))).trans_eq (by ring)

private lemma jacobiShiftRHS_sub_T6 {m : ℕ}
    {Ω : Set (Euc m)} (hΩo : IsOpen Ω)
    {u₁ u₂ : Euc m → ℝ} (S₁ S₂ : DomainShiftFamily m Ω)
    {lam_H M₃ B_X₁ B_X₂ δ C_A : ℝ}
    (hlam_H : 0 < lam_H) (hM₃ : 0 ≤ M₃) (hBX₁ : 0 ≤ B_X₁) (_hBX₂ : 0 ≤ B_X₂) (hδ : 0 ≤ δ)
    (hCA : 0 ≤ C_A)
    (hu₁ : ContDiffOn ℝ 3 u₁ Ω)
    (hu₁_b : ∀ j ≤ 3, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ j u₁ x‖ ≤ M₃)
    (hb₁ : ∀ j ≤ 4, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ j S₁.X x‖ ≤ B_X₁)
    {x : Euc m} (hx : x ∈ Ω)
    (hX₂1 : ‖fderiv ℝ S₂.X x‖ ≤ B_X₂)
    (hX₂2 : ‖fderiv ℝ (fderiv ℝ S₂.X) x‖ ≤ B_X₂)
    (hdq1_b : ‖fderiv ℝ (fun y ↦ fderiv ℝ u₁ y (S₁.X y)) x -
      fderiv ℝ (fun y ↦ fderiv ℝ u₂ y (S₁.X y)) x‖ ≤ 2 * δ * B_X₁)
    (hdq2_b : ‖fderiv ℝ (fderiv ℝ (fun y ↦ fderiv ℝ u₁ y (S₁.X y))) x -
      fderiv ℝ (fderiv ℝ (fun y ↦ fderiv ℝ u₂ y (S₁.X y))) x‖ ≤ 4 * δ * B_X₁)
    {A₁ A₂ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (hA₂_b : ∀ i j, |A₂ i j| ≤ lam_H⁻¹)
    (hdA_b : ∀ i j, |A₁ i j - A₂ i j| ≤ C_A * δ) :
    let q₁ : Euc m → ℝ := fun y ↦ fderiv ℝ u₁ y (S₁.X y)
    let q₂ : Euc m → ℝ := fun y ↦ fderiv ℝ u₂ y (S₁.X y)
    |∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
      (A₁ i j * (fderiv ℝ (fderiv ℝ q₁) x (EuclideanSpace.single i 1)
            (fderiv ℝ S₂.X x (EuclideanSpace.single j 1)) +
          fderiv ℝ (fderiv ℝ q₁) x (EuclideanSpace.single j 1)
            (fderiv ℝ S₂.X x (EuclideanSpace.single i 1)) +
          fderiv ℝ q₁ x (fderiv ℝ (fderiv ℝ S₂.X) x
            (EuclideanSpace.single i 1) (EuclideanSpace.single j 1))) -
        A₂ i j * (fderiv ℝ (fderiv ℝ q₂) x (EuclideanSpace.single i 1)
            (fderiv ℝ S₂.X x (EuclideanSpace.single j 1)) +
          fderiv ℝ (fderiv ℝ q₂) x (EuclideanSpace.single j 1)
            (fderiv ℝ S₂.X x (EuclideanSpace.single i 1)) +
          fderiv ℝ q₂ x (fderiv ℝ (fderiv ℝ S₂.X) x
            (EuclideanSpace.single i 1) (EuclideanSpace.single j 1))))| ≤
      ((m + 1 : ℕ) : ℝ) ^ 2 *
        (C_A * (4 * M₃ * B_X₁ * B_X₂ + 4 * M₃ * B_X₁ * B_X₂ + 2 * M₃ * B_X₁ * B_X₂) +
          lam_H⁻¹ * (4 * B_X₁ * B_X₂ + 4 * B_X₁ * B_X₂ + 2 * B_X₁ * B_X₂)) * δ := by
  intro q₁ q₂
  refine (jacobiShiftRHS_sub_sum_b _ ((C_A * (4 * M₃ * B_X₁ * B_X₂ + 4 * M₃ * B_X₁ * B_X₂ +
      2 * M₃ * B_X₁ * B_X₂) +
    lam_H⁻¹ * (4 * B_X₁ * B_X₂ + 4 * B_X₁ * B_X₂ + 2 * B_X₁ * B_X₂)) * δ)
    ?_).trans_eq (by ring)
  ·   intro i j
      have hi : ‖(EuclideanSpace.single i (1 : ℝ) : Euc m)‖ = 1 := by simp [PiLp.norm_single]
      have hj : ‖(EuclideanSpace.single j (1 : ℝ) : Euc m)‖ = 1 := by simp [PiLp.norm_single]
      have hdxj : ‖fderiv ℝ S₂.X x (EuclideanSpace.single j 1)‖ ≤ B_X₂ := by
        refine ((fderiv ℝ S₂.X x).le_opNorm _).trans ?_; rw [hj, mul_one]; exact hX₂1
      have hdxi : ‖fderiv ℝ S₂.X x (EuclideanSpace.single i 1)‖ ≤ B_X₂ := by
        refine ((fderiv ℝ S₂.X x).le_opNorm _).trans ?_; rw [hi, mul_one]; exact hX₂1
      have hd2x : ‖fderiv ℝ (fderiv ℝ S₂.X) x (EuclideanSpace.single i 1)
          (EuclideanSpace.single j 1)‖ ≤ B_X₂ := by
        refine ((fderiv ℝ (fderiv ℝ S₂.X) x).le_opNorm₂ _ _).trans ?_
        rw [hi, hj, mul_one, mul_one]; exact hX₂2
      have hq₁_1b : ‖fderiv ℝ q₁ x‖ ≤ 2 * M₃ * B_X₁ := by
        simpa [q₁, norm_iteratedFDeriv_one] using norm_iteratedFDeriv_fderiv_apply_open_le hΩo hM₃
          hBX₁ hu₁ (S₁.contDiff_X.of_le (by norm_num)).contDiffOn (k := 1) (m := 2) (by norm_num)
          (fun r hr z hz ↦ hu₁_b r (by omega) z hz)
          (fun r hr z hz ↦ hb₁ r (by omega) z hz) hx
      have hq₁_2b : ‖fderiv ℝ (fderiv ℝ q₁) x‖ ≤ 4 * M₃ * B_X₁ := by
        rw [← norm_iteratedFDeriv_one (𝕜 := ℝ), norm_iteratedFDeriv_fderiv]
        refine (norm_iteratedFDeriv_fderiv_apply_open_le hΩo hM₃
          hBX₁ hu₁ (S₁.contDiff_X.of_le (by norm_num)).contDiffOn (k := 2) (m := 2) le_rfl
          (fun r hr z hz ↦ hu₁_b r (by omega) z hz)
          (fun r hr z hz ↦ hb₁ r (by omega) z hz) hx).trans_eq (by ring)
      have hv1 : |fderiv ℝ (fderiv ℝ q₁) x (EuclideanSpace.single i 1)
            (fderiv ℝ S₂.X x (EuclideanSpace.single j 1)) +
          fderiv ℝ (fderiv ℝ q₁) x (EuclideanSpace.single j 1)
            (fderiv ℝ S₂.X x (EuclideanSpace.single i 1)) +
          fderiv ℝ q₁ x (fderiv ℝ (fderiv ℝ S₂.X) x
            (EuclideanSpace.single i 1) (EuclideanSpace.single j 1))| ≤
          4 * M₃ * B_X₁ * B_X₂ + 4 * M₃ * B_X₁ * B_X₂ + 2 * M₃ * B_X₁ * B_X₂ := by
        have p1 : |fderiv ℝ (fderiv ℝ q₁) x (EuclideanSpace.single i 1)
            (fderiv ℝ S₂.X x (EuclideanSpace.single j 1))| ≤ 4 * M₃ * B_X₁ * B_X₂ := by
          refine ((fderiv ℝ (fderiv ℝ q₁) x).le_opNorm₂ _ _).trans ?_
          rw [hi, mul_one]; exact mul_le_mul hq₁_2b hdxj (norm_nonneg _) (by positivity)
        have p2 : |fderiv ℝ (fderiv ℝ q₁) x (EuclideanSpace.single j 1)
            (fderiv ℝ S₂.X x (EuclideanSpace.single i 1))| ≤ 4 * M₃ * B_X₁ * B_X₂ := by
          refine ((fderiv ℝ (fderiv ℝ q₁) x).le_opNorm₂ _ _).trans ?_
          rw [hj, mul_one]; exact mul_le_mul hq₁_2b hdxi (norm_nonneg _) (by positivity)
        have p3 : |fderiv ℝ q₁ x (fderiv ℝ (fderiv ℝ S₂.X) x
            (EuclideanSpace.single i 1) (EuclideanSpace.single j 1))| ≤ 2 * M₃ * B_X₁ * B_X₂ :=
          ((fderiv ℝ q₁ x).le_opNorm _).trans (mul_le_mul hq₁_1b hd2x (norm_nonneg _)
            (by positivity))
        exact (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add p1 p2)) p3)
      have hdv : |(fderiv ℝ (fderiv ℝ q₁) x (EuclideanSpace.single i 1)
            (fderiv ℝ S₂.X x (EuclideanSpace.single j 1)) +
          fderiv ℝ (fderiv ℝ q₁) x (EuclideanSpace.single j 1)
            (fderiv ℝ S₂.X x (EuclideanSpace.single i 1)) +
          fderiv ℝ q₁ x (fderiv ℝ (fderiv ℝ S₂.X) x
            (EuclideanSpace.single i 1) (EuclideanSpace.single j 1))) -
          (fderiv ℝ (fderiv ℝ q₂) x (EuclideanSpace.single i 1)
            (fderiv ℝ S₂.X x (EuclideanSpace.single j 1)) +
          fderiv ℝ (fderiv ℝ q₂) x (EuclideanSpace.single j 1)
            (fderiv ℝ S₂.X x (EuclideanSpace.single i 1)) +
          fderiv ℝ q₂ x (fderiv ℝ (fderiv ℝ S₂.X) x
            (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)))| ≤
          (4 * B_X₁ * B_X₂ + 4 * B_X₁ * B_X₂ + 2 * B_X₁ * B_X₂) * δ := by
        have p1 : |(fderiv ℝ (fderiv ℝ q₁) x - fderiv ℝ (fderiv ℝ q₂) x)
            (EuclideanSpace.single i 1) (fderiv ℝ S₂.X x (EuclideanSpace.single j 1))| ≤
            4 * B_X₁ * B_X₂ * δ :=
          ((((fderiv ℝ (fderiv ℝ q₁) x - fderiv ℝ (fderiv ℝ q₂) x).le_opNorm₂
            (EuclideanSpace.single i 1) (fderiv ℝ S₂.X x (EuclideanSpace.single j 1))).trans_eq
            (by rw [hi, mul_one])).trans
            (mul_le_mul hdq2_b hdxj (norm_nonneg _) (by positivity))).trans_eq (by ring)
        have p2 : |(fderiv ℝ (fderiv ℝ q₁) x - fderiv ℝ (fderiv ℝ q₂) x)
            (EuclideanSpace.single j 1) (fderiv ℝ S₂.X x (EuclideanSpace.single i 1))| ≤
            4 * B_X₁ * B_X₂ * δ :=
          ((((fderiv ℝ (fderiv ℝ q₁) x - fderiv ℝ (fderiv ℝ q₂) x).le_opNorm₂
            (EuclideanSpace.single j 1) (fderiv ℝ S₂.X x (EuclideanSpace.single i 1))).trans_eq
            (by rw [hj, mul_one])).trans
            (mul_le_mul hdq2_b hdxi (norm_nonneg _) (by positivity))).trans_eq (by ring)
        have p3 : |(fderiv ℝ q₁ x - fderiv ℝ q₂ x) (fderiv ℝ (fderiv ℝ S₂.X) x
            (EuclideanSpace.single i 1) (EuclideanSpace.single j 1))| ≤
            2 * B_X₁ * B_X₂ * δ :=
          (((fderiv ℝ q₁ x - fderiv ℝ q₂ x).le_opNorm _).trans
            (mul_le_mul hdq1_b hd2x (norm_nonneg _) (by positivity))).trans_eq (by ring)
        have heq' : (fderiv ℝ (fderiv ℝ q₁) x (EuclideanSpace.single i 1)
              (fderiv ℝ S₂.X x (EuclideanSpace.single j 1)) +
            fderiv ℝ (fderiv ℝ q₁) x (EuclideanSpace.single j 1)
              (fderiv ℝ S₂.X x (EuclideanSpace.single i 1)) +
            fderiv ℝ q₁ x (fderiv ℝ (fderiv ℝ S₂.X) x
              (EuclideanSpace.single i 1) (EuclideanSpace.single j 1))) -
            (fderiv ℝ (fderiv ℝ q₂) x (EuclideanSpace.single i 1)
              (fderiv ℝ S₂.X x (EuclideanSpace.single j 1)) +
            fderiv ℝ (fderiv ℝ q₂) x (EuclideanSpace.single j 1)
              (fderiv ℝ S₂.X x (EuclideanSpace.single i 1)) +
            fderiv ℝ q₂ x (fderiv ℝ (fderiv ℝ S₂.X) x
              (EuclideanSpace.single i 1) (EuclideanSpace.single j 1))) =
            (fderiv ℝ (fderiv ℝ q₁) x - fderiv ℝ (fderiv ℝ q₂) x)
              (EuclideanSpace.single i 1) (fderiv ℝ S₂.X x (EuclideanSpace.single j 1)) +
            (fderiv ℝ (fderiv ℝ q₁) x - fderiv ℝ (fderiv ℝ q₂) x)
              (EuclideanSpace.single j 1) (fderiv ℝ S₂.X x (EuclideanSpace.single i 1)) +
            (fderiv ℝ q₁ x - fderiv ℝ q₂ x) (fderiv ℝ (fderiv ℝ S₂.X) x
              (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) := by
          simp only [sub_apply]; ring
        rw [heq']
        exact ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans (by linarith)
      have hsplit : ∀ (a b c d : ℝ), a * b - c * d = (a - c) * b + c * (b - d) :=
        fun a b c d ↦ by ring
      rw [hsplit]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul]
      exact ((add_le_add (mul_le_mul (hdA_b i j) hv1 (abs_nonneg _) (by positivity))
        (mul_le_mul (hA₂_b i j) hdv (abs_nonneg _) (by positivity))).trans_eq (by ring))

private lemma jacobiShiftRHS_sub_T1 {m : ℕ}
    {Ω : Set (Euc m)} (_hΩo : IsOpen Ω)
    {g₁ g₂ : Euc m → ℝ} (S₁ S₂ : DomainShiftFamily m Ω)
    {c_g K_g1 B_X₁ B_X₂ δ : ℝ}
    (hcg : 0 < c_g) (hKg1 : 0 ≤ K_g1) (hBX₁ : 0 ≤ B_X₁) (_hBX₂ : 0 ≤ B_X₂) (hδ : 0 ≤ δ)
    (hg₁_1b : ∀ x ∈ Ω, ‖fderiv ℝ g₁ x‖ ≤ K_g1) (hg₂_1b : ∀ x ∈ Ω, ‖fderiv ℝ g₂ x‖ ≤ K_g1)
    (_hg₁_cd : ContDiffOn ℝ 2 g₁ Ω) (_hg₂_cd : ContDiffOn ℝ 2 g₂ Ω)
    (_hdg : ∀ x ∈ Ω, |g₁ x - g₂ x| ≤ δ) (hdDg : ∀ x ∈ Ω, ‖fderiv ℝ g₁ x - fderiv ℝ g₂ x‖ ≤ δ)
    {x : Euc m} (hx : x ∈ Ω)
    (hX₁0 : ‖S₁.X x‖ ≤ B_X₁) (hX₁1 : ‖fderiv ℝ S₁.X x‖ ≤ B_X₁) (hX₂0 : ‖S₂.X x‖ ≤ B_X₂)
    (hg₁_inv_b : |(g₁ x)⁻¹| ≤ c_g⁻¹) (hg₂_inv_b : |(g₂ x)⁻¹| ≤ c_g⁻¹)
    (hdg_inv : |(g₁ x)⁻¹ - (g₂ x)⁻¹| ≤ c_g⁻¹ ^ 2 * δ)
    (hdg2_eq : fderiv ℝ (fderiv ℝ g₁) x - fderiv ℝ (fderiv ℝ g₂) x =
      fderiv ℝ (fderiv ℝ (g₁ - g₂)) x) :
    |(g₁ x)⁻¹ * (fderiv ℝ (fderiv ℝ g₁) x (S₂.X x) (S₁.X x) +
        fderiv ℝ g₁ x (fderiv ℝ S₁.X x (S₂.X x))) -
      (g₁ x)⁻¹ ^ 2 * fderiv ℝ g₁ x (S₂.X x) * fderiv ℝ g₁ x (S₁.X x) -
    ((g₂ x)⁻¹ * (fderiv ℝ (fderiv ℝ g₂) x (S₂.X x) (S₁.X x) +
        fderiv ℝ g₂ x (fderiv ℝ S₁.X x (S₂.X x))) -
      (g₂ x)⁻¹ ^ 2 * fderiv ℝ g₂ x (S₂.X x) * fderiv ℝ g₂ x (S₁.X x))| ≤
    c_g⁻¹ * B_X₁ * B_X₂ * ‖iteratedFDeriv ℝ 2 (g₁ - g₂) x‖ +
      c_g⁻¹ ^ 2 * B_X₁ * B_X₂ * δ * ‖iteratedFDeriv ℝ 2 g₂ x‖ +
      ((c_g⁻¹ ^ 2 * K_g1 * B_X₁ * B_X₂ + c_g⁻¹ * B_X₁ * B_X₂) +
        (2 * c_g⁻¹ ^ 3 * K_g1 ^ 2 * B_X₁ * B_X₂ + 2 * c_g⁻¹ ^ 2 * K_g1 * B_X₁ * B_X₂)) * δ := by
  let a1 := fderiv ℝ (fderiv ℝ g₁) x (S₂.X x) (S₁.X x)
  let a2 := fderiv ℝ (fderiv ℝ g₂) x (S₂.X x) (S₁.X x)
  let b1 := fderiv ℝ g₁ x (fderiv ℝ S₁.X x (S₂.X x))
  let b2 := fderiv ℝ g₂ x (fderiv ℝ S₁.X x (S₂.X x))
  let p1 := fderiv ℝ g₁ x (S₂.X x)
  let p2 := fderiv ℝ g₂ x (S₂.X x)
  let r1 := fderiv ℝ g₁ x (S₁.X x)
  let r2 := fderiv ℝ g₂ x (S₁.X x)
  have ha2_b : |a2| ≤ ‖iteratedFDeriv ℝ 2 g₂ x‖ * B_X₂ * B_X₁ := by
    have h2eq : ‖fderiv ℝ (fderiv ℝ g₂) x‖ = ‖iteratedFDeriv ℝ 2 g₂ x‖ := by
      rw [← norm_iteratedFDeriv_one (𝕜 := ℝ), norm_iteratedFDeriv_fderiv]
    rw [← h2eq]
    exact ((fderiv ℝ (fderiv ℝ g₂) x).le_opNorm₂ (S₂.X x) (S₁.X x)).trans
      (mul_le_mul (mul_le_mul_of_nonneg_left hX₂0 (norm_nonneg _)) hX₁0 (norm_nonneg _)
        (by positivity))
  have hda_b : |a1 - a2| ≤ ‖iteratedFDeriv ℝ 2 (g₁ - g₂) x‖ * B_X₂ * B_X₁ := by
    have heq : a1 - a2 = fderiv ℝ (fderiv ℝ (g₁ - g₂)) x (S₂.X x) (S₁.X x) := by
      simp [a1, a2, ← hdg2_eq]
    have h2eq : ‖fderiv ℝ (fderiv ℝ (g₁ - g₂)) x‖ = ‖iteratedFDeriv ℝ 2 (g₁ - g₂) x‖ := by
      rw [← norm_iteratedFDeriv_one (𝕜 := ℝ), norm_iteratedFDeriv_fderiv]
    rw [heq, ← h2eq]
    exact ((fderiv ℝ (fderiv ℝ (g₁ - g₂)) x).le_opNorm₂ (S₂.X x) (S₁.X x)).trans
      (mul_le_mul (mul_le_mul_of_nonneg_left hX₂0 (norm_nonneg _)) hX₁0 (norm_nonneg _)
        (by positivity))
  have hb2_b : |b2| ≤ K_g1 * B_X₁ * B_X₂ :=
    (((fderiv ℝ g₂ x).le_opNorm _).trans
      (mul_le_mul (hg₂_1b x hx) (((fderiv ℝ S₁.X x).le_opNorm _).trans
        (mul_le_mul hX₁1 hX₂0 (norm_nonneg _) hBX₁)) (norm_nonneg _) hKg1)).trans_eq
      (by ring)
  have hdb_b : |b1 - b2| ≤ δ * B_X₁ * B_X₂ := by
    have heq : b1 - b2 = (fderiv ℝ g₁ x - fderiv ℝ g₂ x) (fderiv ℝ S₁.X x (S₂.X x)) := by
      simp [b1, b2]
    rw [heq]
    exact (((fderiv ℝ g₁ x - fderiv ℝ g₂ x).le_opNorm _).trans
      (mul_le_mul (hdDg x hx) (((fderiv ℝ S₁.X x).le_opNorm _).trans
        (mul_le_mul hX₁1 hX₂0 (norm_nonneg _) hBX₁)) (norm_nonneg _) hδ)).trans_eq
      (by ring)
  have hp1_b : |p1| ≤ K_g1 * B_X₂ :=
    ((fderiv ℝ g₁ x).le_opNorm _).trans (mul_le_mul (hg₁_1b x hx) hX₂0 (norm_nonneg _) hKg1)
  have hp2_b : |p2| ≤ K_g1 * B_X₂ :=
    ((fderiv ℝ g₂ x).le_opNorm _).trans (mul_le_mul (hg₂_1b x hx) hX₂0 (norm_nonneg _) hKg1)
  have hr1_b : |r1| ≤ K_g1 * B_X₁ :=
    ((fderiv ℝ g₁ x).le_opNorm _).trans (mul_le_mul (hg₁_1b x hx) hX₁0 (norm_nonneg _) hKg1)
  have hr2_b : |r2| ≤ K_g1 * B_X₁ :=
    ((fderiv ℝ g₂ x).le_opNorm _).trans (mul_le_mul (hg₂_1b x hx) hX₁0 (norm_nonneg _) hKg1)
  have hdp_b : |p1 - p2| ≤ δ * B_X₂ := by
    have heq : p1 - p2 = (fderiv ℝ g₁ x - fderiv ℝ g₂ x) (S₂.X x) := by simp [p1, p2]
    rw [heq]
    exact ((fderiv ℝ g₁ x - fderiv ℝ g₂ x).le_opNorm _).trans
      (mul_le_mul (hdDg x hx) hX₂0 (norm_nonneg _) hδ)
  have hdr_b : |r1 - r2| ≤ δ * B_X₁ := by
    have heq : r1 - r2 = (fderiv ℝ g₁ x - fderiv ℝ g₂ x) (S₁.X x) := by simp [r1, r2]
    rw [heq]
    exact ((fderiv ℝ g₁ x - fderiv ℝ g₂ x).le_opNorm _).trans
      (mul_le_mul (hdDg x hx) hX₁0 (norm_nonneg _) hδ)
  have hsplit : (g₁ x)⁻¹ * (a1 + b1) - (g₁ x)⁻¹ ^ 2 * p1 * r1 -
      ((g₂ x)⁻¹ * (a2 + b2) - (g₂ x)⁻¹ ^ 2 * p2 * r2) =
      (g₁ x)⁻¹ * (a1 - a2) + ((g₁ x)⁻¹ - (g₂ x)⁻¹) * a2 +
      (((g₁ x)⁻¹ - (g₂ x)⁻¹) * b2 + (g₁ x)⁻¹ * (b1 - b2)) -
      (((g₁ x)⁻¹ + (g₂ x)⁻¹) * ((g₁ x)⁻¹ - (g₂ x)⁻¹) * p1 * r1 +
        (g₂ x)⁻¹ ^ 2 * (p1 - p2) * r1 + (g₂ x)⁻¹ ^ 2 * p2 * (r1 - r2)) := by ring
  change |(g₁ x)⁻¹ * (a1 + b1) - (g₁ x)⁻¹ ^ 2 * p1 * r1 -
    ((g₂ x)⁻¹ * (a2 + b2) - (g₂ x)⁻¹ ^ 2 * p2 * r2)| ≤ _
  rw [hsplit]
  have h_p1 : |(g₁ x)⁻¹ * (a1 - a2)| ≤ c_g⁻¹ * B_X₁ * B_X₂ * ‖iteratedFDeriv ℝ 2 (g₁ - g₂) x‖ := by
    rw [abs_mul]
    calc |(g₁ x)⁻¹| * |a1 - a2|
        ≤ c_g⁻¹ * (‖iteratedFDeriv ℝ 2 (g₁ - g₂) x‖ * B_X₂ * B_X₁) :=
          mul_le_mul hg₁_inv_b hda_b (abs_nonneg _) (by positivity)
      _ = _ := by ring
  have h_p2 : |((g₁ x)⁻¹ - (g₂ x)⁻¹) * a2| ≤
      c_g⁻¹ ^ 2 * B_X₁ * B_X₂ * δ * ‖iteratedFDeriv ℝ 2 g₂ x‖ := by
    rw [abs_mul]
    calc |(g₁ x)⁻¹ - (g₂ x)⁻¹| * |a2|
        ≤ (c_g⁻¹ ^ 2 * δ) * (‖iteratedFDeriv ℝ 2 g₂ x‖ * B_X₂ * B_X₁) :=
          mul_le_mul hdg_inv ha2_b (abs_nonneg _) (by positivity)
      _ = _ := by ring
  have h_p3 : |((g₁ x)⁻¹ - (g₂ x)⁻¹) * b2 + (g₁ x)⁻¹ * (b1 - b2)| ≤
      (c_g⁻¹ ^ 2 * K_g1 * B_X₁ * B_X₂ + c_g⁻¹ * B_X₁ * B_X₂) * δ := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    calc |(g₁ x)⁻¹ - (g₂ x)⁻¹| * |b2| + |(g₁ x)⁻¹| * |b1 - b2|
        ≤ (c_g⁻¹ ^ 2 * δ) * (K_g1 * B_X₁ * B_X₂) + c_g⁻¹ * (δ * B_X₁ * B_X₂) :=
          add_le_add (mul_le_mul hdg_inv hb2_b (abs_nonneg _) (by positivity))
            (mul_le_mul hg₁_inv_b hdb_b (abs_nonneg _) (by positivity))
      _ = _ := by ring
  have h_p4 : |((g₁ x)⁻¹ + (g₂ x)⁻¹) * ((g₁ x)⁻¹ - (g₂ x)⁻¹) * p1 * r1 +
        (g₂ x)⁻¹ ^ 2 * (p1 - p2) * r1 + (g₂ x)⁻¹ ^ 2 * p2 * (r1 - r2)| ≤
      (2 * c_g⁻¹ ^ 3 * K_g1 ^ 2 * B_X₁ * B_X₂ + 2 * c_g⁻¹ ^ 2 * K_g1 * B_X₁ * B_X₂) * δ := by
    refine ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans ?_
    have q1 : |((g₁ x)⁻¹ + (g₂ x)⁻¹) * ((g₁ x)⁻¹ - (g₂ x)⁻¹) * p1 * r1| ≤
        2 * c_g⁻¹ ^ 3 * K_g1 ^ 2 * B_X₁ * B_X₂ * δ := by
      rw [abs_mul, abs_mul, abs_mul]
      have hsum_inv : |(g₁ x)⁻¹ + (g₂ x)⁻¹| ≤ 2 * c_g⁻¹ :=
        (abs_add_le _ _).trans (by linarith)
      calc |(g₁ x)⁻¹ + (g₂ x)⁻¹| * |(g₁ x)⁻¹ - (g₂ x)⁻¹| * |p1| * |r1|
          ≤ (2 * c_g⁻¹) * (c_g⁻¹ ^ 2 * δ) * (K_g1 * B_X₂) * (K_g1 * B_X₁) :=
            mul_le_mul (mul_le_mul (mul_le_mul hsum_inv hdg_inv (abs_nonneg _) (by positivity))
              hp1_b (abs_nonneg _) (by positivity)) hr1_b (abs_nonneg _) (by positivity)
        _ = _ := by ring
    have q2 : |(g₂ x)⁻¹ ^ 2 * (p1 - p2) * r1| ≤ c_g⁻¹ ^ 2 * K_g1 * B_X₁ * B_X₂ * δ := by
      rw [abs_mul, abs_mul, abs_pow]
      calc |(g₂ x)⁻¹| ^ 2 * |p1 - p2| * |r1|
          ≤ c_g⁻¹ ^ 2 * (δ * B_X₂) * (K_g1 * B_X₁) :=
            mul_le_mul (mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hg₂_inv_b 2) hdp_b
              (abs_nonneg _) (by positivity)) hr1_b (abs_nonneg _) (by positivity)
        _ = _ := by ring
    have q3 : |(g₂ x)⁻¹ ^ 2 * p2 * (r1 - r2)| ≤ c_g⁻¹ ^ 2 * K_g1 * B_X₁ * B_X₂ * δ := by
      rw [abs_mul, abs_mul, abs_pow]
      calc |(g₂ x)⁻¹| ^ 2 * |p2| * |r1 - r2|
          ≤ c_g⁻¹ ^ 2 * (K_g1 * B_X₂) * (δ * B_X₁) :=
            mul_le_mul (mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hg₂_inv_b 2) hp2_b
              (abs_nonneg _) (by positivity)) hdr_b (abs_nonneg _) (by positivity)
        _ = _ := by ring
    linarith
  have htri4 : ∀ w1 w2 w3 w4 : ℝ, |w1 + w2 + w3 - w4| ≤ |w1| + |w2| + |w3| + |w4| :=
    fun w1 w2 w3 w4 ↦ by
      calc |w1 + w2 + w3 - w4| ≤ |w1 + w2 + w3| + |w4| := abs_sub _ _
        _ ≤ |w1 + w2| + |w3| + |w4| := by linarith [abs_add_le (w1 + w2) w3]
        _ ≤ |w1| + |w2| + |w3| + |w4| := by linarith [abs_add_le w1 w2]
  exact (htri4 _ _ _ _).trans (by linarith)

theorem jacobiShiftRHS_sub_pointwise_le {m : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hΩo : IsOpen Ω)
    {u₁ u₂ g₁ g₂ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ} (S₁ S₂ : DomainShiftFamily m Ω)
    {lam_H Lam_H c_g K_g1 M₃ B_X₁ B_X₂ δ : ℝ}
    (hlam_H : 0 < lam_H) (hcg : 0 < c_g) (hKg1 : 0 ≤ K_g1) (hM₃ : 0 ≤ M₃)
    (hBX₁ : 0 ≤ B_X₁) (hBX₂ : 0 ≤ B_X₂) (hδ : 0 ≤ δ)
    (hu₁ : ContDiffOn ℝ 3 u₁ Ω) (hu₂ : ContDiffOn ℝ 3 u₂ Ω)
    (hell₁ : UniformlyEllipticOn Ω (mongeAmpereHessian u₁) lam_H Lam_H)
    (hell₂ : UniformlyEllipticOn Ω (mongeAmpereHessian u₂) lam_H Lam_H)
    (hdet₁ : ∀ x ∈ Ω, (mongeAmpereHessian u₁ x).det ≠ 0)
    (hdet₂ : ∀ x ∈ Ω, (mongeAmpereHessian u₂ x).det ≠ 0)
    (hu₁_b : ∀ j ≤ 3, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ j u₁ x‖ ≤ M₃)
    (hu₂_b : ∀ j ≤ 3, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ j u₂ x‖ ≤ M₃)
    (hg₁_low : ∀ x ∈ Ω, c_g ≤ g₁ x) (hg₂_low : ∀ x ∈ Ω, c_g ≤ g₂ x)
    (hg₁_1b : ∀ x ∈ Ω, ‖fderiv ℝ g₁ x‖ ≤ K_g1) (hg₂_1b : ∀ x ∈ Ω, ‖fderiv ℝ g₂ x‖ ≤ K_g1)
    (hg₂_cd : ContDiffOn ℝ 2 g₂ Ω) (hg₁_cd : ContDiffOn ℝ 2 g₁ Ω)
    (hb₁ : ∀ j ≤ 4, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ j S₁.X x‖ ≤ B_X₁)
    (hb₂ : ∀ j ≤ 4, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ j S₂.X x‖ ≤ B_X₂)
    (hdu : ∀ j ≤ 3, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ j u₁ x - iteratedFDeriv ℝ j u₂ x‖ ≤ δ)
    (hdg : ∀ x ∈ Ω, |g₁ x - g₂ x| ≤ δ)
    (hdDg : ∀ x ∈ Ω, ‖fderiv ℝ g₁ x - fderiv ℝ g₂ x‖ ≤ δ)
    {x : EuclideanSpace ℝ (Fin (m + 1))} (hx : x ∈ Ω) :
    let n : ℝ := ((m + 1 : ℕ) : ℝ)
    let C_A : ℝ := n ^ 2 * lam_H⁻¹ ^ 2
    let C_A' : ℝ := n ^ 2 * lam_H⁻¹ ^ 2 * M₃ * B_X₂
    let C_dA' : ℝ := n ^ 2 * (2 * lam_H⁻¹ * C_A * M₃ * B_X₂ + lam_H⁻¹ ^ 2 * B_X₂)
    let C_dconst : ℝ :=
      (c_g⁻¹ ^ 2 * K_g1 * B_X₁ * B_X₂ + c_g⁻¹ * B_X₁ * B_X₂) +
      (2 * c_g⁻¹ ^ 3 * K_g1 ^ 2 * B_X₁ * B_X₂ + 2 * c_g⁻¹ ^ 2 * K_g1 * B_X₁ * B_X₂) +
      n ^ 2 * (C_dA' * M₃ * B_X₁ + C_A' * B_X₁) +
      n ^ 2 * (C_A * (M₃ * B_X₂ * B_X₁ + M₃ * B_X₂ * B_X₁) +
        lam_H⁻¹ * (B_X₂ * B_X₁ + B_X₂ * B_X₁)) +
      n ^ 2 * (C_dA' * (4 * M₃ * B_X₁) + C_A' * (4 * B_X₁)) +
      n ^ 2 * (C_A * (4 * M₃ * B_X₁ * B_X₂ + 4 * M₃ * B_X₁ * B_X₂ + 2 * M₃ * B_X₁ * B_X₂) +
        lam_H⁻¹ * (4 * B_X₁ * B_X₂ + 4 * B_X₁ * B_X₂ + 2 * B_X₁ * B_X₂))
    |jacobiShiftRHS u₁ g₁ S₁.X S₂.X x - jacobiShiftRHS u₂ g₂ S₁.X S₂.X x| ≤
      c_g⁻¹ * B_X₁ * B_X₂ * ‖iteratedFDeriv ℝ 2 (g₁ - g₂) x‖ +
      c_g⁻¹ ^ 2 * B_X₁ * B_X₂ * δ * ‖iteratedFDeriv ℝ 2 g₂ x‖ +
      C_dconst * δ := by
  intro n C_A C_A' C_dA' C_dconst
  rw [jacobiShiftRHS_def, jacobiShiftRHS_def]
  dsimp only
  set A₁ := (mongeAmpereHessian u₁ x)⁻¹
  set A₂ := (mongeAmpereHessian u₂ x)⁻¹
  set H'₁ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := Matrix.of fun i j ↦
    fderiv ℝ (fderiv ℝ (fderiv ℝ u₁)) x (S₂.X x)
      (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
  set H'₂ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := Matrix.of fun i j ↦
    fderiv ℝ (fderiv ℝ (fderiv ℝ u₂)) x (S₂.X x)
      (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
  set A'₁ := -A₁ * H'₁ * A₁
  set A'₂ := -A₂ * H'₂ * A₂
  let q₁ : Euc m → ℝ := fun y ↦ fderiv ℝ u₁ y (S₁.X y)
  let q₂ : Euc m → ℝ := fun y ↦ fderiv ℝ u₂ y (S₁.X y)
  have hX₁0 : ‖S₁.X x‖ ≤ B_X₁ := by
    simpa [norm_iteratedFDeriv_zero] using hb₁ 0 (by norm_num) x hx
  have hX₁1 : ‖fderiv ℝ S₁.X x‖ ≤ B_X₁ := by
    simpa [norm_iteratedFDeriv_one] using hb₁ 1 (by norm_num) x hx
  have hX₁2 : ‖fderiv ℝ (fderiv ℝ S₁.X) x‖ ≤ B_X₁ := by
    rw [← norm_iteratedFDeriv_one (𝕜 := ℝ), norm_iteratedFDeriv_fderiv]
    exact hb₁ 2 (by norm_num) x hx
  have hX₁3 : ‖fderiv ℝ (fderiv ℝ (fderiv ℝ S₁.X)) x‖ ≤ B_X₁ := by
    rw [← norm_iteratedFDeriv_one (𝕜 := ℝ), norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_fderiv]
    exact hb₁ 3 (by norm_num) x hx
  have hX₂0 : ‖S₂.X x‖ ≤ B_X₂ := by
    simpa [norm_iteratedFDeriv_zero] using hb₂ 0 (by norm_num) x hx
  have hX₂1 : ‖fderiv ℝ S₂.X x‖ ≤ B_X₂ := by
    simpa [norm_iteratedFDeriv_one] using hb₂ 1 (by norm_num) x hx
  have hX₂2 : ‖fderiv ℝ (fderiv ℝ S₂.X) x‖ ≤ B_X₂ := by
    rw [← norm_iteratedFDeriv_one (𝕜 := ℝ), norm_iteratedFDeriv_fderiv]
    exact hb₂ 2 (by norm_num) x hx
  have hA₁_b : ∀ i j, |A₁ i j| ≤ lam_H⁻¹ := fun i j ↦
    inv_hessian_entry_le hΩo hlam_H (hu₁.of_le (by norm_num)) hell₁ hx i j
  have hA₂_b : ∀ i j, |A₂ i j| ≤ lam_H⁻¹ := fun i j ↦
    inv_hessian_entry_le hΩo hlam_H (hu₂.of_le (by norm_num)) hell₂ hx i j
  have hd_eq1 : fderiv ℝ (u₁ - u₂) =ᶠ[𝓝 x] fun y ↦ fderiv ℝ u₁ y - fderiv ℝ u₂ y := by
    filter_upwards [hΩo.mem_nhds hx] with y hy
    have d1 := ((hu₁.contDiffAt (hΩo.mem_nhds hy)).differentiableAt (by norm_num)).hasFDerivAt
    have d2 := ((hu₂.contDiffAt (hΩo.mem_nhds hy)).differentiableAt (by norm_num)).hasFDerivAt
    exact (d1.sub d2).fderiv
  have hd_eq2 : fderiv ℝ (fderiv ℝ (u₁ - u₂)) =ᶠ[𝓝 x]
      fun y ↦ fderiv ℝ (fderiv ℝ u₁) y - fderiv ℝ (fderiv ℝ u₂) y := by
    refine hd_eq1.fderiv.trans ?_
    have hu₁1 : ContDiffOn ℝ 2 (fderiv ℝ u₁) Ω :=
      hu₁.fderiv_of_isOpen (m := 2) hΩo (by norm_num)
    have hu₂1 : ContDiffOn ℝ 2 (fderiv ℝ u₂) Ω :=
      hu₂.fderiv_of_isOpen (m := 2) hΩo (by norm_num)
    filter_upwards [hΩo.mem_nhds hx] with y hy
    have h1 := ((hu₁1.contDiffAt (hΩo.mem_nhds hy)).differentiableAt (by norm_num)).hasFDerivAt
    have h2 := ((hu₂1.contDiffAt (hΩo.mem_nhds hy)).differentiableAt (by norm_num)).hasFDerivAt
    have hev_sub : (fun z ↦ fderiv ℝ u₁ z - fderiv ℝ u₂ z) =ᶠ[𝓝 y]
        (fun z ↦ fderiv ℝ u₁ z) - (fun z ↦ fderiv ℝ u₂ z) := Eventually.of_forall fun _ ↦ rfl
    rw [hev_sub.fderiv_eq]
    exact fderiv_sub h1.differentiableAt h2.differentiableAt
  have hdu_sub : ∀ j ≤ 3, ∀ y ∈ Ω, ‖iteratedFDeriv ℝ j (u₁ - u₂) y‖ ≤ δ := by
    intro j hj y hy
    have hsub : iteratedFDeriv ℝ j (u₁ - u₂) y =
        iteratedFDeriv ℝ j u₁ y - iteratedFDeriv ℝ j u₂ y :=
      fun_iteratedFDeriv_sub_apply
        ((hu₁.contDiffAt (hΩo.mem_nhds hy)).of_le (by exact_mod_cast hj))
        ((hu₂.contDiffAt (hΩo.mem_nhds hy)).of_le (by exact_mod_cast hj))
    rw [hsub]; exact hdu j hj y hy
  have hdu1 : ‖fderiv ℝ u₁ x - fderiv ℝ u₂ x‖ ≤ δ := by
    have h1 : fderiv ℝ (u₁ - u₂) x = fderiv ℝ u₁ x - fderiv ℝ u₂ x := hd_eq1.eq_of_nhds
    rw [← h1, ← norm_iteratedFDeriv_one (𝕜 := ℝ)]
    exact hdu_sub 1 (by norm_num) x hx
  have hdu2 : ‖fderiv ℝ (fderiv ℝ u₁) x - fderiv ℝ (fderiv ℝ u₂) x‖ ≤ δ := by
    have h2 : fderiv ℝ (fderiv ℝ (u₁ - u₂)) x =
        fderiv ℝ (fderiv ℝ u₁) x - fderiv ℝ (fderiv ℝ u₂) x := hd_eq2.eq_of_nhds
    rw [← h2, ← norm_iteratedFDeriv_one (𝕜 := ℝ), norm_iteratedFDeriv_fderiv]
    exact hdu_sub 2 (by norm_num) x hx
  have hdu3 : ‖fderiv ℝ (fderiv ℝ (fderiv ℝ u₁)) x -
      fderiv ℝ (fderiv ℝ (fderiv ℝ u₂)) x‖ ≤ δ := by
    have hu₁2 : ContDiffOn ℝ 1 (fderiv ℝ (fderiv ℝ u₁)) Ω :=
      (hu₁.fderiv_of_isOpen (m := 2) hΩo (by norm_num)).fderiv_of_isOpen (m := 1) hΩo
        (by norm_num)
    have hu₂2 : ContDiffOn ℝ 1 (fderiv ℝ (fderiv ℝ u₂)) Ω :=
      (hu₂.fderiv_of_isOpen (m := 2) hΩo (by norm_num)).fderiv_of_isOpen (m := 1) hΩo
        (by norm_num)
    have d1 := ((hu₁2.contDiffAt (hΩo.mem_nhds hx)).differentiableAt one_ne_zero).hasFDerivAt
    have d2 := ((hu₂2.contDiffAt (hΩo.mem_nhds hx)).differentiableAt one_ne_zero).hasFDerivAt
    have h3 : fderiv ℝ (fderiv ℝ (fderiv ℝ (u₁ - u₂))) x =
        fderiv ℝ (fderiv ℝ (fderiv ℝ u₁)) x - fderiv ℝ (fderiv ℝ (fderiv ℝ u₂)) x := by
      rw [hd_eq2.fderiv_eq]
      exact fderiv_sub d1.differentiableAt d2.differentiableAt
    rw [← h3, ← norm_iteratedFDeriv_one (𝕜 := ℝ), norm_iteratedFDeriv_fderiv,
      norm_iteratedFDeriv_fderiv]
    exact hdu_sub 3 le_rfl x hx
  have hdA_b : ∀ i j, |A₁ i j - A₂ i j| ≤ C_A * δ := fun i j ↦ by
    have hres := matrix_inv_sub_inv (hdet₁ x hx) (hdet₂ x hx)
    have hent := congrFun (congrFun hres i) j
    change |(A₁ - A₂) i j| ≤ _
    rw [hent]
    simp only [Matrix.mul_apply, Matrix.sub_apply]
    have hsum_eq :
        ∑ s : Fin (m + 1), (∑ r : Fin (m + 1),
          A₁ i r * (mongeAmpereHessian u₂ x r s - mongeAmpereHessian u₁ x r s)) * A₂ s j =
        ∑ s : Fin (m + 1), ∑ r : Fin (m + 1),
          A₁ i r * (mongeAmpereHessian u₂ x r s - mongeAmpereHessian u₁ x r s) * A₂ s j :=
      Finset.sum_congr rfl fun s _ ↦ Finset.sum_mul _ _ _
    rw [hsum_eq]
    have hterm : ∀ r s,
        |A₁ i r * (mongeAmpereHessian u₂ x r s - mongeAmpereHessian u₁ x r s) * A₂ s j| ≤
          lam_H⁻¹ ^ 2 * δ := fun r s ↦ by
      rw [abs_mul, abs_mul]
      have hdH : |mongeAmpereHessian u₂ x r s - mongeAmpereHessian u₁ x r s| ≤ δ := by
        have hr : ‖(EuclideanSpace.single r (1 : ℝ) : Euc m)‖ = 1 := by simp [PiLp.norm_single]
        have hs : ‖(EuclideanSpace.single s (1 : ℝ) : Euc m)‖ = 1 := by simp [PiLp.norm_single]
        have heq : mongeAmpereHessian u₂ x r s - mongeAmpereHessian u₁ x r s =
            -(fderiv ℝ (fderiv ℝ u₁) x - fderiv ℝ (fderiv ℝ u₂) x)
              (EuclideanSpace.single r 1) (EuclideanSpace.single s 1) := by
          simp [mongeAmpereHessian_apply]
        rw [heq, abs_neg]
        exact ((ContinuousLinearMap.le_opNorm₂
          (fderiv ℝ (fderiv ℝ u₁) x - fderiv ℝ (fderiv ℝ u₂) x)
          (EuclideanSpace.single r 1) (EuclideanSpace.single s 1)).trans_eq
          (by rw [hr, hs, mul_one, mul_one])).trans hdu2
      calc |A₁ i r| * |mongeAmpereHessian u₂ x r s - mongeAmpereHessian u₁ x r s| * |A₂ s j|
          ≤ lam_H⁻¹ * δ * lam_H⁻¹ :=
            mul_le_mul (mul_le_mul (hA₁_b i r) hdH (abs_nonneg _) (by positivity))
              (hA₂_b s j) (abs_nonneg _) (by positivity)
        _ = lam_H⁻¹ ^ 2 * δ := by ring
    exact ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun _ _ ↦ Finset.abs_sum_le_sum_abs _ _)).trans
      ((Finset.sum_le_sum fun s _ ↦ Finset.sum_le_sum fun r _ ↦ hterm r s).trans_eq (by
        simp [C_A, n, Finset.sum_const, Finset.card_univ]; ring))
  have hH'₁_b : ∀ i j, |H'₁ i j| ≤ M₃ * B_X₂ := fun i j ↦ by
    have h1 : ‖fderiv ℝ (fderiv ℝ (fderiv ℝ u₁)) x‖ ≤ M₃ := by
      rw [← norm_iteratedFDeriv_one (𝕜 := ℝ), norm_iteratedFDeriv_fderiv,
        norm_iteratedFDeriv_fderiv]
      exact hu₁_b 3 (by norm_num) x hx
    have h2 : ‖(EuclideanSpace.single i (1 : ℝ) : Euc m)‖ = 1 := by simp [PiLp.norm_single]
    have h3 : ‖(EuclideanSpace.single j (1 : ℝ) : Euc m)‖ = 1 := by simp [PiLp.norm_single]
    have hle := ((fderiv ℝ (fderiv ℝ (fderiv ℝ u₁)) x (S₂.X x)).le_opNorm₂
      (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)).trans
      (mul_le_mul (mul_le_mul_of_nonneg_right
        ((fderiv ℝ (fderiv ℝ (fderiv ℝ u₁)) x).le_opNorm (S₂.X x)) (by positivity))
        h3.le (by positivity) (by positivity))
    rw [h2, mul_one, mul_one] at hle
    exact hle.trans (mul_le_mul h1 hX₂0 (norm_nonneg _) hM₃)
  have hH'₂_b : ∀ i j, |H'₂ i j| ≤ M₃ * B_X₂ := fun i j ↦ by
    have h1 : ‖fderiv ℝ (fderiv ℝ (fderiv ℝ u₂)) x‖ ≤ M₃ := by
      rw [← norm_iteratedFDeriv_one (𝕜 := ℝ), norm_iteratedFDeriv_fderiv,
        norm_iteratedFDeriv_fderiv]
      exact hu₂_b 3 (by norm_num) x hx
    have h2 : ‖(EuclideanSpace.single i (1 : ℝ) : Euc m)‖ = 1 := by simp [PiLp.norm_single]
    have h3 : ‖(EuclideanSpace.single j (1 : ℝ) : Euc m)‖ = 1 := by simp [PiLp.norm_single]
    have hle := ((fderiv ℝ (fderiv ℝ (fderiv ℝ u₂)) x (S₂.X x)).le_opNorm₂
      (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)).trans
      (mul_le_mul (mul_le_mul_of_nonneg_right
        ((fderiv ℝ (fderiv ℝ (fderiv ℝ u₂)) x).le_opNorm (S₂.X x)) (by positivity))
        h3.le (by positivity) (by positivity))
    rw [h2, mul_one, mul_one] at hle
    exact hle.trans (mul_le_mul h1 hX₂0 (norm_nonneg _) hM₃)
  have hdH'_b : ∀ i j, |H'₁ i j - H'₂ i j| ≤ δ * B_X₂ := fun i j ↦ by
    have heq : H'₁ i j - H'₂ i j =
        (fderiv ℝ (fderiv ℝ (fderiv ℝ u₁)) x - fderiv ℝ (fderiv ℝ (fderiv ℝ u₂)) x)
          (S₂.X x) (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
      simp [H'₁, H'₂]
    rw [heq]
    have h2 : ‖(EuclideanSpace.single i (1 : ℝ) : Euc m)‖ = 1 := by simp [PiLp.norm_single]
    have h3 : ‖(EuclideanSpace.single j (1 : ℝ) : Euc m)‖ = 1 := by simp [PiLp.norm_single]
    have hle := (((fderiv ℝ (fderiv ℝ (fderiv ℝ u₁)) x -
        fderiv ℝ (fderiv ℝ (fderiv ℝ u₂)) x) (S₂.X x)).le_opNorm₂
      (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)).trans
      (mul_le_mul (mul_le_mul_of_nonneg_right
        (((fderiv ℝ (fderiv ℝ (fderiv ℝ u₁)) x -
          fderiv ℝ (fderiv ℝ (fderiv ℝ u₂)) x)).le_opNorm (S₂.X x)) (by positivity))
        h3.le (by positivity) (by positivity))
    rw [h2, mul_one, mul_one] at hle
    exact hle.trans (mul_le_mul hdu3 hX₂0 (norm_nonneg _) hδ)
  have hA'₂_b : ∀ i j, |A'₂ i j| ≤ C_A' := fun i j ↦ by
    have heq : A'₂ i j = ∑ b : Fin (m + 1), ∑ a : Fin (m + 1), (-A₂ i a) * H'₂ a b * A₂ b j := by
      simp only [A'₂, Matrix.mul_apply, Matrix.neg_apply, Finset.sum_mul]
    rw [heq]
    have hterm : ∀ b a : Fin (m + 1), |(-A₂ i a) * H'₂ a b * A₂ b j| ≤ lam_H⁻¹ ^ 2 * M₃ * B_X₂ :=
      fun b a ↦ by
        rw [abs_mul, abs_mul, abs_neg]
        calc |A₂ i a| * |H'₂ a b| * |A₂ b j|
            ≤ lam_H⁻¹ * (M₃ * B_X₂) * lam_H⁻¹ :=
              mul_le_mul (mul_le_mul (hA₂_b i a) (hH'₂_b a b) (abs_nonneg _) (by positivity))
                (hA₂_b b j) (abs_nonneg _) (by positivity)
          _ = lam_H⁻¹ ^ 2 * M₃ * B_X₂ := by ring
    exact ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun _ _ ↦ Finset.abs_sum_le_sum_abs _ _)).trans
      ((Finset.sum_le_sum fun b _ ↦ Finset.sum_le_sum fun a _ ↦ hterm b a).trans_eq (by
        simp [C_A', n]; ring))
  have hdA'_b : ∀ i j, |A'₁ i j - A'₂ i j| ≤ C_dA' * δ := fun i j ↦ by
    have heq : A'₁ i j - A'₂ i j = ∑ b : Fin (m + 1), ∑ a : Fin (m + 1),
        (-(A₁ i a - A₂ i a) * H'₁ a b * A₁ b j +
         (-A₂ i a) * (H'₁ a b - H'₂ a b) * A₁ b j +
         (-A₂ i a) * H'₂ a b * (A₁ b j - A₂ b j)) := by
      simp only [A'₁, A'₂, Matrix.mul_apply, Matrix.neg_apply, Finset.sum_mul]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a _ ↦ by ring
    rw [heq]
    have hterm : ∀ b a : Fin (m + 1),
        |-(A₁ i a - A₂ i a) * H'₁ a b * A₁ b j +
          (-A₂ i a) * (H'₁ a b - H'₂ a b) * A₁ b j +
          (-A₂ i a) * H'₂ a b * (A₁ b j - A₂ b j)| ≤
          (2 * lam_H⁻¹ * C_A * M₃ * B_X₂ + lam_H⁻¹ ^ 2 * B_X₂) * δ := fun b a ↦ by
      have t1 : |-(A₁ i a - A₂ i a) * H'₁ a b * A₁ b j| ≤ lam_H⁻¹ * C_A * M₃ * B_X₂ * δ := by
        rw [abs_mul, abs_mul, abs_neg]
        calc |A₁ i a - A₂ i a| * |H'₁ a b| * |A₁ b j|
            ≤ (C_A * δ) * (M₃ * B_X₂) * lam_H⁻¹ :=
              mul_le_mul (mul_le_mul (hdA_b i a) (hH'₁_b a b) (abs_nonneg _) (by positivity))
                (hA₁_b b j) (abs_nonneg _) (by positivity)
          _ = lam_H⁻¹ * C_A * M₃ * B_X₂ * δ := by ring
      have t2 : |(-A₂ i a) * (H'₁ a b - H'₂ a b) * A₁ b j| ≤ lam_H⁻¹ ^ 2 * B_X₂ * δ := by
        rw [abs_mul, abs_mul, abs_neg]
        calc |A₂ i a| * |H'₁ a b - H'₂ a b| * |A₁ b j|
            ≤ lam_H⁻¹ * (δ * B_X₂) * lam_H⁻¹ :=
              mul_le_mul (mul_le_mul (hA₂_b i a) (hdH'_b a b) (abs_nonneg _) (by positivity))
                (hA₁_b b j) (abs_nonneg _) (by positivity)
          _ = lam_H⁻¹ ^ 2 * B_X₂ * δ := by ring
      have t3 : |(-A₂ i a) * H'₂ a b * (A₁ b j - A₂ b j)| ≤ lam_H⁻¹ * C_A * M₃ * B_X₂ * δ := by
        rw [abs_mul, abs_mul, abs_neg]
        calc |A₂ i a| * |H'₂ a b| * |A₁ b j - A₂ b j|
            ≤ lam_H⁻¹ * (M₃ * B_X₂) * (C_A * δ) :=
              mul_le_mul (mul_le_mul (hA₂_b i a) (hH'₂_b a b) (abs_nonneg _) (by positivity))
                (hdA_b b j) (abs_nonneg _) (by positivity)
          _ = lam_H⁻¹ * C_A * M₃ * B_X₂ * δ := by ring
      calc |-(A₁ i a - A₂ i a) * H'₁ a b * A₁ b j +
              (-A₂ i a) * (H'₁ a b - H'₂ a b) * A₁ b j +
              (-A₂ i a) * H'₂ a b * (A₁ b j - A₂ b j)|
          ≤ |-(A₁ i a - A₂ i a) * H'₁ a b * A₁ b j| +
              |(-A₂ i a) * (H'₁ a b - H'₂ a b) * A₁ b j| +
              |(-A₂ i a) * H'₂ a b * (A₁ b j - A₂ b j)| :=
            (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
        _ ≤ _ := by linarith
    exact ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun _ _ ↦ Finset.abs_sum_le_sum_abs _ _)).trans
      ((Finset.sum_le_sum fun b _ ↦ Finset.sum_le_sum fun a _ ↦ hterm b a).trans_eq (by
        simp [C_dA', n, Finset.sum_const, Finset.card_univ]; ring))
  have hq₂_1b : ‖fderiv ℝ q₂ x‖ ≤ 2 * M₃ * B_X₁ := by
    simpa [q₂, norm_iteratedFDeriv_one] using norm_iteratedFDeriv_fderiv_apply_open_le hΩo hM₃
      hBX₁ hu₂ (S₁.contDiff_X.of_le (by norm_num)).contDiffOn (k := 1) (m := 2) (by norm_num)
      (fun j hj z hz ↦ hu₂_b j (by omega) z hz)
      (fun j hj z hz ↦ hb₁ j (by omega) z hz) hx
  have hq₂_2b : ‖fderiv ℝ (fderiv ℝ q₂) x‖ ≤ 4 * M₃ * B_X₁ := by
    rw [← norm_iteratedFDeriv_one (𝕜 := ℝ), norm_iteratedFDeriv_fderiv]
    refine (norm_iteratedFDeriv_fderiv_apply_open_le hΩo hM₃
      hBX₁ hu₂ (S₁.contDiff_X.of_le (by norm_num)).contDiffOn (k := 2) (m := 2) le_rfl
      (fun j hj z hz ↦ hu₂_b j (by omega) z hz)
      (fun j hj z hz ↦ hb₁ j (by omega) z hz) hx).trans_eq (by ring)
  have hdq_eq : (fun y ↦ q₁ y - q₂ y) =ᶠ[𝓝 x] fun y ↦ fderiv ℝ (u₁ - u₂) y (S₁.X y) := by
    filter_upwards [hΩo.mem_nhds hx] with y hy
    have d1 := ((hu₁.contDiffAt (hΩo.mem_nhds hy)).differentiableAt (by norm_num)).hasFDerivAt
    have d2 := ((hu₂.contDiffAt (hΩo.mem_nhds hy)).differentiableAt (by norm_num)).hasFDerivAt
    have hsub := fderiv_sub d1.differentiableAt d2.differentiableAt
    change fderiv ℝ u₁ y (S₁.X y) - fderiv ℝ u₂ y (S₁.X y) = fderiv ℝ (u₁ - u₂) y (S₁.X y)
    rw [hsub, sub_apply]
  have hq₁_cd : ContDiffOn ℝ 2 q₁ Ω :=
    (hu₁.fderiv_of_isOpen (m := 2) hΩo (by norm_num)).clm_apply
      (S₁.contDiff_X.of_le (by norm_num)).contDiffOn
  have hq₂_cd : ContDiffOn ℝ 2 q₂ Ω :=
    (hu₂.fderiv_of_isOpen (m := 2) hΩo (by norm_num)).clm_apply
      (S₁.contDiff_X.of_le (by norm_num)).contDiffOn
  have hq1_sub : fderiv ℝ q₁ x - fderiv ℝ q₂ x =
      fderiv ℝ (fun y ↦ fderiv ℝ (u₁ - u₂) y (S₁.X y)) x := by
    have d1 := ((hq₁_cd.contDiffAt (hΩo.mem_nhds hx)).differentiableAt (by norm_num)).hasFDerivAt
    have d2 := ((hq₂_cd.contDiffAt (hΩo.mem_nhds hx)).differentiableAt (by norm_num)).hasFDerivAt
    rw [← hdq_eq.fderiv_eq, ← fderiv_sub d1.differentiableAt d2.differentiableAt]; rfl
  have hq2_sub : fderiv ℝ (fderiv ℝ q₁) x - fderiv ℝ (fderiv ℝ q₂) x =
      fderiv ℝ (fderiv ℝ (fun y ↦ fderiv ℝ (u₁ - u₂) y (S₁.X y))) x := by
    have hq₁1 := hq₁_cd.fderiv_of_isOpen (m := 1) hΩo (by norm_num)
    have hq₂1 := hq₂_cd.fderiv_of_isOpen (m := 1) hΩo (by norm_num)
    have hfe : (fun y ↦ fderiv ℝ q₁ y - fderiv ℝ q₂ y) =ᶠ[𝓝 x]
        fderiv ℝ (fun y ↦ fderiv ℝ (u₁ - u₂) y (S₁.X y)) := by
      filter_upwards [hΩo.mem_nhds hx] with y hy
      have d1 := ((hq₁_cd.contDiffAt (hΩo.mem_nhds hy)).differentiableAt (by norm_num)).hasFDerivAt
      have d2 := ((hq₂_cd.contDiffAt (hΩo.mem_nhds hy)).differentiableAt (by norm_num)).hasFDerivAt
      have hev : (fun z ↦ q₁ z - q₂ z) =ᶠ[𝓝 y] fun z ↦ fderiv ℝ (u₁ - u₂) z (S₁.X z) := by
        filter_upwards [hΩo.mem_nhds hy] with z hz
        have dz1 :=
          ((hu₁.contDiffAt (hΩo.mem_nhds hz)).differentiableAt (by norm_num)).hasFDerivAt
        have dz2 :=
          ((hu₂.contDiffAt (hΩo.mem_nhds hz)).differentiableAt (by norm_num)).hasFDerivAt
        change fderiv ℝ u₁ z (S₁.X z) - fderiv ℝ u₂ z (S₁.X z) = fderiv ℝ (u₁ - u₂) z (S₁.X z)
        rw [fderiv_sub dz1.differentiableAt dz2.differentiableAt, sub_apply]
      rw [← hev.fderiv_eq]; exact (fderiv_sub d1.differentiableAt d2.differentiableAt).symm
    have d1' := ((hq₁1.contDiffAt (hΩo.mem_nhds hx)).differentiableAt one_ne_zero).hasFDerivAt
    have d2' := ((hq₂1.contDiffAt (hΩo.mem_nhds hx)).differentiableAt one_ne_zero).hasFDerivAt
    rw [← hfe.fderiv_eq, ← fderiv_sub d1'.differentiableAt d2'.differentiableAt]; rfl
  have hdq1_b : ‖fderiv ℝ q₁ x - fderiv ℝ q₂ x‖ ≤ 2 * δ * B_X₁ := by
    rw [hq1_sub, ← norm_iteratedFDeriv_one (𝕜 := ℝ)]
    change ‖iteratedFDeriv ℝ 1 (fun y ↦ fderiv ℝ (fun z ↦ u₁ z - u₂ z) y (S₁.X y)) x‖ ≤
      2 * δ * B_X₁
    refine (norm_iteratedFDeriv_fderiv_apply_open_le hΩo hδ hBX₁ (hu₁.sub hu₂)
      (S₁.contDiff_X.of_le (by norm_num)).contDiffOn (k := 1) (m := 2) (by norm_num)
      (fun j hj z hz ↦ hdu_sub j (by omega) z hz)
      (fun j hj z hz ↦ hb₁ j (by omega) z hz) hx).trans_eq (by ring)
  have hdq2_b : ‖fderiv ℝ (fderiv ℝ q₁) x - fderiv ℝ (fderiv ℝ q₂) x‖ ≤ 4 * δ * B_X₁ := by
    rw [hq2_sub, ← norm_iteratedFDeriv_one (𝕜 := ℝ), norm_iteratedFDeriv_fderiv]
    change ‖iteratedFDeriv ℝ 2 (fun y ↦ fderiv ℝ (fun z ↦ u₁ z - u₂ z) y (S₁.X y)) x‖ ≤
      4 * δ * B_X₁
    refine (norm_iteratedFDeriv_fderiv_apply_open_le hΩo hδ hBX₁ (hu₁.sub hu₂)
      (S₁.contDiff_X.of_le (by norm_num)).contDiffOn (k := 2) (m := 2) le_rfl
      (fun j hj z hz ↦ hdu_sub j (by omega) z hz)
      (fun j hj z hz ↦ hb₁ j (by omega) z hz) hx).trans_eq (by ring)
  have hg₁_inv_b : |(g₁ x)⁻¹| ≤ c_g⁻¹ := by
    rw [abs_inv, abs_of_pos (lt_of_lt_of_le hcg (hg₁_low x hx))]
    exact inv_anti₀ hcg (hg₁_low x hx)
  have hg₂_inv_b : |(g₂ x)⁻¹| ≤ c_g⁻¹ := by
    rw [abs_inv, abs_of_pos (lt_of_lt_of_le hcg (hg₂_low x hx))]
    exact inv_anti₀ hcg (hg₂_low x hx)
  have hdg_inv : |(g₁ x)⁻¹ - (g₂ x)⁻¹| ≤ c_g⁻¹ ^ 2 * δ := by
    have h1 : 0 < g₁ x := lt_of_lt_of_le hcg (hg₁_low x hx)
    have h2 : 0 < g₂ x := lt_of_lt_of_le hcg (hg₂_low x hx)
    rw [inv_sub_inv h1.ne' h2.ne', abs_div, abs_mul]
    have hdenom : c_g ^ 2 ≤ |g₁ x| * |g₂ x| := by
      rw [abs_of_pos h1, abs_of_pos h2]
      exact mul_le_mul (hg₁_low x hx) (hg₂_low x hx) hcg.le h1.le |>.trans_eq' (by ring)
    calc |g₂ x - g₁ x| / (|g₁ x| * |g₂ x|)
        ≤ δ / (|g₁ x| * |g₂ x|) :=
          div_le_div_of_nonneg_right (by rw [abs_sub_comm]; exact hdg x hx) (by positivity)
      _ ≤ δ / c_g ^ 2 := div_le_div_of_nonneg_left hδ (by positivity) hdenom
      _ = c_g⁻¹ ^ 2 * δ := by ring
  have hdg2_eq : fderiv ℝ (fderiv ℝ g₁) x - fderiv ℝ (fderiv ℝ g₂) x =
      fderiv ℝ (fderiv ℝ (g₁ - g₂)) x := by
    have hg₁1 := hg₁_cd.fderiv_of_isOpen (m := 1) hΩo (by norm_num)
    have hg₂1 := hg₂_cd.fderiv_of_isOpen (m := 1) hΩo (by norm_num)
    have hfe : fderiv ℝ (g₁ - g₂) =ᶠ[𝓝 x] fun y ↦ fderiv ℝ g₁ y - fderiv ℝ g₂ y := by
      filter_upwards [hΩo.mem_nhds hx] with y hy
      have d1 := ((hg₁_cd.contDiffAt (hΩo.mem_nhds hy)).differentiableAt (by norm_num)).hasFDerivAt
      have d2 := ((hg₂_cd.contDiffAt (hΩo.mem_nhds hy)).differentiableAt (by norm_num)).hasFDerivAt
      exact (fderiv_sub d1.differentiableAt d2.differentiableAt)
    have d1' := ((hg₁1.contDiffAt (hΩo.mem_nhds hx)).differentiableAt one_ne_zero).hasFDerivAt
    have d2' := ((hg₂1.contDiffAt (hΩo.mem_nhds hx)).differentiableAt one_ne_zero).hasFDerivAt
    rw [hfe.fderiv_eq]; exact (fderiv_sub d1'.differentiableAt d2'.differentiableAt).symm
  have hT1_sub := jacobiShiftRHS_sub_T1 hΩo S₁ S₂ hcg hKg1 hBX₁ hBX₂ hδ
    hg₁_1b hg₂_1b (hg₁_cd.of_le le_rfl) (hg₂_cd.of_le le_rfl) hdg hdDg hx
    hX₁0 hX₁1 hX₂0 hg₁_inv_b hg₂_inv_b hdg_inv hdg2_eq
  have hsum_b : ∀ (f : Fin (m + 1) → Fin (m + 1) → ℝ) (B : ℝ),
      (∀ i j, |f i j| ≤ B) → |∑ i, ∑ j, f i j| ≤ n ^ 2 * B := fun f B hf ↦
    ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun _ _ ↦ Finset.abs_sum_le_sum_abs _ _)).trans
      ((Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hf i j).trans_eq (by
        simp [n, Finset.sum_const, Finset.card_univ]; ring))
  have hT3_sub : |∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
      (A'₁ i j * fderiv ℝ u₁ x (fderiv ℝ (fderiv ℝ S₁.X) x
          (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) -
        A'₂ i j * fderiv ℝ u₂ x (fderiv ℝ (fderiv ℝ S₁.X) x
          (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)))| ≤
      n ^ 2 * (C_dA' * M₃ * B_X₁ + C_A' * B_X₁) * δ := by
    refine (hsum_b _ ((C_dA' * M₃ * B_X₁ + C_A' * B_X₁) * δ) ?_).trans_eq (by ring)
    ·   intro i j
        let arg := fderiv ℝ (fderiv ℝ S₁.X) x (EuclideanSpace.single i 1)
          (EuclideanSpace.single j 1)
        have hi : ‖(EuclideanSpace.single i (1 : ℝ) : Euc m)‖ = 1 := by simp [PiLp.norm_single]
        have hj : ‖(EuclideanSpace.single j (1 : ℝ) : Euc m)‖ = 1 := by simp [PiLp.norm_single]
        have harg : ‖arg‖ ≤ B_X₁ := by
          refine ((fderiv ℝ (fderiv ℝ S₁.X) x).le_opNorm₂ _ _).trans ?_
          rw [hi, hj, mul_one, mul_one]; exact hX₁2
        have h1 : |fderiv ℝ u₁ x arg| ≤ M₃ * B_X₁ := by
          have hu1 := hu₁_b 1 (by norm_num) x hx
          rw [norm_iteratedFDeriv_one] at hu1
          exact ((fderiv ℝ u₁ x).le_opNorm _).trans (mul_le_mul hu1 harg (norm_nonneg _) hM₃)
        have h2 : |fderiv ℝ u₁ x arg - fderiv ℝ u₂ x arg| ≤ δ * B_X₁ := by
          have heq' : fderiv ℝ u₁ x arg - fderiv ℝ u₂ x arg =
              (fderiv ℝ u₁ x - fderiv ℝ u₂ x) arg := rfl
          rw [heq']
          exact ((fderiv ℝ u₁ x - fderiv ℝ u₂ x).le_opNorm _).trans
            (mul_le_mul hdu1 harg (norm_nonneg _) hδ)
        have hsplit : A'₁ i j * fderiv ℝ u₁ x arg - A'₂ i j * fderiv ℝ u₂ x arg =
            (A'₁ i j - A'₂ i j) * fderiv ℝ u₁ x arg +
              A'₂ i j * (fderiv ℝ u₁ x arg - fderiv ℝ u₂ x arg) := by ring
        rw [hsplit]
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul]
        exact (add_le_add (mul_le_mul (hdA'_b i j) h1 (abs_nonneg _) (by positivity))
          (mul_le_mul (hA'₂_b i j) h2 (abs_nonneg _) (by positivity))).trans_eq (by ring)
  have hT4_sub := jacobiShiftRHS_sub_T4 hlam_H hM₃ hBX₁ hBX₂ hδ (by positivity : 0 ≤ C_A)
    hu₁_b hx hX₁2 hX₁3 hX₂0 hdu1 hdu2 hA₂_b hdA_b
  have hT5_sub := jacobiShiftRHS_sub_T5 hΩo (u₁ := u₁) (u₂ := u₂) S₁ hM₃ hBX₁ hδ
    (by positivity : 0 ≤ C_A') (by positivity : 0 ≤ C_dA') hu₁ hu₁_b hb₁ hx
    hdq2_b hA'₂_b hdA'_b
  have hT6_sub := jacobiShiftRHS_sub_T6 hΩo (u₁ := u₁) (u₂ := u₂) S₁ S₂ hlam_H hM₃ hBX₁ hBX₂ hδ
    (by positivity : 0 ≤ C_A) hu₁ hu₁_b hb₁ hx hX₂1 hX₂2 hdq1_b hdq2_b hA₂_b hdA_b
  have h_sub_all : ∀ a1 a2 b1 c1 c2 d1 d2 e1 e2 f1 f2 : ℝ,
      (a1 + b1 + c1 + d1 - e1 + f1) - (a2 + b1 + c2 + d2 - e2 + f2) =
        (a1 - a2) + (c1 - c2) + (d1 - d2) - (e1 - e2) + (f1 - f2) := by
    intro a1 a2 b1 c1 c2 d1 d2 e1 e2 f1 f2; ring
  rw [h_sub_all]
  have hsum_sub : ∀ (F G : Fin (m + 1) → Fin (m + 1) → ℝ),
      (∑ i, ∑ j, F i j) - (∑ i, ∑ j, G i j) = ∑ i, ∑ j, (F i j - G i j) := fun F G ↦ by
    simp only [← Finset.sum_sub_distrib]
  rw [hsum_sub, hsum_sub, hsum_sub, hsum_sub]
  have htri5 : ∀ t1 t3 t4 t5 t6 : ℝ,
      |t1 + t3 + t4 - t5 + t6| ≤ |t1| + |t3| + |t4| + |t5| + |t6| := fun t1 t3 t4 t5 t6 ↦ by
    calc |t1 + t3 + t4 - t5 + t6| ≤ |t1 + t3 + t4 - t5| + |t6| := abs_add_le _ _
      _ ≤ |t1 + t3 + t4| + |t5| + |t6| := by linarith [abs_sub (t1 + t3 + t4) t5]
      _ ≤ |t1 + t3| + |t4| + |t5| + |t6| := by linarith [abs_add_le (t1 + t3) t4]
      _ ≤ |t1| + |t3| + |t4| + |t5| + |t6| := by linarith [abs_add_le t1 t3]
  have hcomb := (htri5 _ _ _ _ _).trans
    (add_le_add (add_le_add (add_le_add (add_le_add hT1_sub hT3_sub) hT4_sub) hT5_sub) hT6_sub)
  linarith

end TangentialW2s

end TauCeti.PDE

end
