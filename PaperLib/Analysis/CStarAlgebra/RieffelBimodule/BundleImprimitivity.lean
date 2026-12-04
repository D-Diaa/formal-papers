/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.CStarAlgebra.RieffelBimodule.BundleOps

import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Instances.Matrix

/-!
# Rieffel–Li Heisenberg Bimodules: Bundle Imprimitivity Bimodule and Fiber $K_0$-Naturality

Part 9 of the Rieffel–Li Heisenberg bimodule construction: proves positivity, boundedness, and
fullness on `BundleSpace X p q`, constructs the bundle pre-imprimitivity bimodule
`bundlePreImprimitivity` between the twisted transformation groupoid $C^*$-algebra bundles
$\mathcal{B} = C^*(\mathbb{Z}^n \times X, \omega_{\gamma'})$ and
$\mathcal{A} = C^*(\mathbb{Z}^n \times X, \omega_\gamma)$, and proves fiber $K_0$-naturality
$K_0(\mathrm{ev}_r)([\mathcal{E}]_0) = [\mathcal{E}_r]_0$ and the Pfaffian $K_0$-trace formula.
-/

@[expose] public section

open Complex MeasureTheory MulOpposite
open scoped CStarAlgebra ComplexOrder ENNReal InnerProductSpace Matrix Real SchwartzMap Topology

namespace CStarAlgebra

namespace RieffelHeisenberg

/-! ### Section 3: Positivity, Boundedness, and Fullness on `BundleSpace X p q` -/

section BundlePositivityAndFullness

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] [FirstCountableTopology X]
  {p q n : ℕ} (h : 2 * p + q = n) {D : X → SymplecticFrame p q}
  (hγ : Continuous fun r ↦ (D r).γFin h) (hT : Continuous fun r ↦ (D r).T₁₁)

/-- Right positivity on `BundleSpace X p q`: `0 ≤ ⟨f, f⟩_A` in `TwistedTorusBundle hγ`. -/
theorem bundleRightSmoothInner_self_nonneg (f : BundleSpace X p q) :
    (0 : TwistedTorusBundle hγ fun r ↦ (D r).isAlt_γFin h) ≤
      bundleSmoothToCStar hγ (fun r ↦ (D r).isAlt_γFin h)
        (bundleRightSmoothInner h hγ hT f f) := by
  refine nonneg_twistedTorusBundle_of_eval_nonneg hγ (fun r ↦ (D r).isAlt_γFin h) ?_ fun r ↦ ?_
  · rw [IsSelfAdjoint, ← map_star]
    congr 1
    exact BundleSmoothTorus.eq_of_eval_eq fun r ↦ by
      simp only [BundleSmoothTorus.eval_star, eval_bundleRightSmoothInner]
      exact star_rightSmoothInner h (D r) (f.fiber r) (f.fiber r)
  · rw [eval_bundleSmoothToCStar, eval_bundleRightSmoothInner]
    exact rightSmoothInner_self_nonneg h (D r) (f.fiber r)

/-- Left positivity on `BundleSpace X p q`: `0 ≤ _B⟨f, f⟩` in `TwistedTorusBundle`. -/
theorem bundleLeftSmoothInner_self_nonneg (f : BundleSpace X p q) :
    (0 : TwistedTorusBundle (continuous_γDualFin h hγ) fun r ↦ (D r).isAlt_γDualFin h) ≤
      bundleSmoothToCStar (continuous_γDualFin h hγ) (fun r ↦ (D r).isAlt_γDualFin h)
        (bundleLeftSmoothInner h hγ hT f f) := by
  refine nonneg_twistedTorusBundle_of_eval_nonneg (continuous_γDualFin h hγ)
    (fun r ↦ (D r).isAlt_γDualFin h) ?_ fun r ↦ ?_
  · rw [IsSelfAdjoint, ← map_star]
    congr 1
    exact BundleSmoothTorus.eq_of_eval_eq fun r ↦ by
      simp only [BundleSmoothTorus.eval_star, eval_bundleLeftSmoothInner]
      exact star_leftSmoothInner h (D r) (f.fiber r) (f.fiber r)
  · rw [eval_bundleSmoothToCStar, eval_bundleLeftSmoothInner]
    exact leftSmoothInner_self_nonneg h (D r) (f.fiber r)

/-- Right boundedness on `BundleSpace X p q`:
`⟨b · f, b · f⟩_A ≤ ‖b‖² • ⟨f, f⟩_A` in `TwistedTorusBundle`. -/
theorem bundleRightSmoothInner_leftSmoothAct_le
    (b : BundleSmoothTorus (continuous_γDualFin h hγ)) (f : BundleSpace X p q) :
    bundleSmoothToCStar hγ (fun r ↦ (D r).isAlt_γFin h)
        (bundleRightSmoothInner h hγ hT (bundleLeftSmoothAct h hγ hT b f)
          (bundleLeftSmoothAct h hγ hT b f)) ≤
      (‖bundleSmoothToCStar (continuous_γDualFin h hγ) (fun r ↦ (D r).isAlt_γDualFin h) b‖ ^ 2) •
        bundleSmoothToCStar hγ (fun r ↦ (D r).isAlt_γFin h)
          (bundleRightSmoothInner h hγ hT f f) := by
  rw [← sub_nonneg]
  set cB := ‖bundleSmoothToCStar (continuous_γDualFin h hγ) (fun r ↦ (D r).isAlt_γDualFin h) b‖ ^ 2
  have hsa1 : IsSelfAdjoint (bundleSmoothToCStar hγ (fun r ↦ (D r).isAlt_γFin h)
      (bundleRightSmoothInner h hγ hT f f)) :=
    (bundleRightSmoothInner_self_nonneg h hγ hT f).isSelfAdjoint
  have hsa2 : IsSelfAdjoint (bundleSmoothToCStar hγ (fun r ↦ (D r).isAlt_γFin h)
      (bundleRightSmoothInner h hγ hT (bundleLeftSmoothAct h hγ hT b f)
        (bundleLeftSmoothAct h hγ hT b f))) :=
    (bundleRightSmoothInner_self_nonneg h hγ hT _).isSelfAdjoint
  have hsa_smul : IsSelfAdjoint (cB • bundleSmoothToCStar hγ (fun r ↦ (D r).isAlt_γFin h)
      (bundleRightSmoothInner h hγ hT f f)) := by
    rw [IsSelfAdjoint, star_smul, star_trivial, hsa1.star_eq]
  refine nonneg_twistedTorusBundle_of_eval_nonneg hγ (fun r ↦ (D r).isAlt_γFin h)
    (hsa_smul.sub hsa2) fun r ↦ ?_
  rw [map_sub, ← Complex.coe_smul cB, map_smul, Complex.coe_smul, eval_bundleSmoothToCStar,
    eval_bundleSmoothToCStar, eval_bundleRightSmoothInner, eval_bundleRightSmoothInner,
    fiber_bundleLeftSmoothAct, sub_nonneg]
  have hfib := rightSmoothInner_leftSmoothAct_le h (D r) (b.eval r) (f.fiber r)
  have hnorm_le : ‖smoothToTwistedGroupCStar ((D r).isAlt_γDualFin h) (b.eval r)‖ ^ 2 ≤ cB := by
    have h1 : ‖smoothToTwistedGroupCStar ((D r).isAlt_γDualFin h) (b.eval r)‖ ≤
        ‖bundleSmoothToCStar (continuous_γDualFin h hγ) (fun r ↦ (D r).isAlt_γDualFin h) b‖ := by
      rw [← eval_bundleSmoothToCStar (continuous_γDualFin h hγ) (fun r ↦ (D r).isAlt_γDualFin h)]
      exact NonUnitalStarAlgHom.norm_apply_le
        (TwistedTorusBundle.eval (continuous_γDualFin h hγ)
          (fun r ↦ (D r).isAlt_γDualFin h) r).toNonUnitalStarAlgHom _
    exact pow_le_pow_left₀ (norm_nonneg _) h1 2
  refine hfib.trans ?_
  rw [← sub_nonneg, ← sub_smul]
  exact smul_nonneg (sub_nonneg.mpr hnorm_le) (rightSmoothInner_self_nonneg h (D r) (f.fiber r))

/-- Left boundedness on `BundleSpace X p q`:
`_B⟨f · a, f · a⟩ ≤ ‖a‖² • _B⟨f, f⟩` in `TwistedTorusBundle`. -/
theorem bundleLeftSmoothInner_rightSmoothAct_le
    (a : BundleSmoothTorus hγ) (f : BundleSpace X p q) :
    bundleSmoothToCStar (continuous_γDualFin h hγ) (fun r ↦ (D r).isAlt_γDualFin h)
        (bundleLeftSmoothInner h hγ hT (bundleRightSmoothAct h hγ hT f a)
          (bundleRightSmoothAct h hγ hT f a)) ≤
      (‖bundleSmoothToCStar hγ (fun r ↦ (D r).isAlt_γFin h) a‖ ^ 2) •
        bundleSmoothToCStar (continuous_γDualFin h hγ) (fun r ↦ (D r).isAlt_γDualFin h)
          (bundleLeftSmoothInner h hγ hT f f) := by
  rw [← sub_nonneg]
  set cA := ‖bundleSmoothToCStar hγ (fun r ↦ (D r).isAlt_γFin h) a‖ ^ 2
  have hsa1 : IsSelfAdjoint (bundleSmoothToCStar (continuous_γDualFin h hγ)
      (fun r ↦ (D r).isAlt_γDualFin h) (bundleLeftSmoothInner h hγ hT f f)) :=
    (bundleLeftSmoothInner_self_nonneg h hγ hT f).isSelfAdjoint
  have hsa2 : IsSelfAdjoint (bundleSmoothToCStar (continuous_γDualFin h hγ)
      (fun r ↦ (D r).isAlt_γDualFin h)
      (bundleLeftSmoothInner h hγ hT (bundleRightSmoothAct h hγ hT f a)
        (bundleRightSmoothAct h hγ hT f a))) :=
    (bundleLeftSmoothInner_self_nonneg h hγ hT _).isSelfAdjoint
  have hsa_smul : IsSelfAdjoint (cA • bundleSmoothToCStar (continuous_γDualFin h hγ)
      (fun r ↦ (D r).isAlt_γDualFin h) (bundleLeftSmoothInner h hγ hT f f)) := by
    rw [IsSelfAdjoint, star_smul, star_trivial, hsa1.star_eq]
  refine nonneg_twistedTorusBundle_of_eval_nonneg (continuous_γDualFin h hγ)
    (fun r ↦ (D r).isAlt_γDualFin h) (hsa_smul.sub hsa2) fun r ↦ ?_
  rw [map_sub, ← Complex.coe_smul cA, map_smul, Complex.coe_smul, eval_bundleSmoothToCStar,
    eval_bundleSmoothToCStar, eval_bundleLeftSmoothInner, eval_bundleLeftSmoothInner,
    fiber_bundleRightSmoothAct, sub_nonneg]
  have hfib := leftSmoothInner_rightSmoothAct_le h (D r) (a.eval r) (f.fiber r)
  have hnorm_le : ‖smoothToTwistedGroupCStar ((D r).isAlt_γFin h) (a.eval r)‖ ^ 2 ≤ cA := by
    have h1 : ‖smoothToTwistedGroupCStar ((D r).isAlt_γFin h) (a.eval r)‖ ≤
        ‖bundleSmoothToCStar hγ (fun r ↦ (D r).isAlt_γFin h) a‖ := by
      rw [← eval_bundleSmoothToCStar hγ (fun r ↦ (D r).isAlt_γFin h)]
      exact NonUnitalStarAlgHom.norm_apply_le
        (TwistedTorusBundle.eval hγ (fun r ↦ (D r).isAlt_γFin h) r).toNonUnitalStarAlgHom _
    exact pow_le_pow_left₀ (norm_nonneg _) h1 2
  refine hfib.trans ?_
  rw [← sub_nonneg, ← sub_smul]
  exact smul_nonneg (sub_nonneg.mpr hnorm_le) (leftSmoothInner_self_nonneg h (D r) (f.fiber r))

omit [CompactSpace X] [T2Space X] [FirstCountableTopology X] in
private lemma continuous_rightGaugeVec (hT : Continuous fun r ↦ (D r).T₁₁) (z : Fin n → ℝ) :
    Continuous fun r : X ↦ rightGaugeVec h (D r) z := by
  have hTinv : Continuous fun r : X ↦ ((D r).T₁₁ᵀ)⁻¹ :=
    continuous_matrix_inv_of_det_ne_zero hT.matrix_transpose fun r ↦ by
      rw [Matrix.det_transpose]; exact (D r).det_ne_zero
  have htop : Continuous fun r : X ↦
      -(PaperLib.Matrix.symplecticSplit ℝ p * ((D r).T₁₁ᵀ)⁻¹) *ᵥ
        (fun i : Fin (2 * p) ↦ z (blockFinEquiv h (Sum.inl i))) :=
    continuous_mulVec_const_real (continuous_const.mul hTinv).neg _
  exact continuous_pi fun s ↦ by
    rcases s with i | (j | j)
    · exact (continuous_apply i).comp htop
    · exact continuous_const
    · exact continuous_const

omit [CompactSpace X] [T2Space X] [FirstCountableTopology X] in
private lemma continuous_leftGaugeVec (hγ : Continuous fun r ↦ (D r).γFin h)
    (hT : Continuous fun r ↦ (D r).T₁₁) (z : Fin n → ℝ) :
    Continuous fun r : X ↦ leftGaugeVec h (D r) z := by
  have hγB := continuous_γ_of_γFin h hγ
  have h21 : Continuous fun r : X ↦ (D r).γ.toBlocks₂₁ :=
    continuous_matrix fun i j ↦ (continuous_apply (Sum.inl j)).comp
      ((continuous_apply (Sum.inr i)).comp hγB)
  have htop : Continuous fun r : X ↦
      (D r).T₁₁ *ᵥ (fun i : Fin (2 * p) ↦ z (blockFinEquiv h (Sum.inl i))) :=
    continuous_mulVec_const_real hT _
  have hbot : Continuous fun r : X ↦
      (D r).γ.toBlocks₂₁ *ᵥ (fun i : Fin (2 * p) ↦ z (blockFinEquiv h (Sum.inl i))) -
        (fun j : Fin q ↦ z (blockFinEquiv h (Sum.inr j))) :=
    (continuous_mulVec_const_real h21 _).sub continuous_const
  exact continuous_pi fun s ↦ by
    rcases s with i | (j | j)
    · exact (continuous_apply i).comp htop
    · exact continuous_const
    · exact (continuous_apply j).comp hbot

/-- Continuous family of right-gauge shifts of `unitGaussianSpace p q` over `X`. -/
private noncomputable def bundleRightGaugeShift (hT : Continuous fun r ↦ (D r).T₁₁)
    (z : Fin n → ℝ) : BundleSpace X p q where
  fiber r := rightGaugeShift h (D r) z (unitGaussianSpace p q)
  eval_continuous m x := by
    have hv := continuous_rightGaugeVec h hT z
    have ha_c := continuous_projReal hv
    have hξ_c := continuous_projDualReal hv
    have hη_c := continuous_projDualDisc hv
    have heq : (fun r : X ↦ (rightGaugeShift h (D r) z (unitGaussianSpace p q)).eval x m) =
        fun r : X ↦
          Complex.exp (2 * Real.pi * Complex.I *
              ((⟪x, projDualReal (rightGaugeVec h (D r) z)⟫_ℝ +
                ∑ j : Fin q, (m j : ℝ) * projDualDisc (rightGaugeVec h (D r) z) j : ℝ) : ℂ)) *
            (unitGaussianSpace p q).eval (x - projReal (rightGaugeVec h (D r) z)) m :=
      funext fun r ↦ by
        rw [rightGaugeShift_def, heisenbergOp_eval, ePhase_eq_exp, sub_zero]
    rw [heq]
    refine (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
      ((continuous_const.inner hξ_c).add (continuous_finsetSum _ fun j _ ↦
        continuous_const.mul ((continuous_apply j).comp hη_c)))))).mul ?_
    exact (((unitGaussianSpace p q).slice m).smooth ⊤).continuous.comp (continuous_const.sub ha_c)
  rapid_unif d a₀ b₀ := by
    obtain ⟨C, hC, hheis⟩ := exists_seminorm_heisenbergOp_bound (p := p) (q := q) a₀ b₀
    have hv_cont := continuous_rightGaugeVec h hT z
    have hna : Continuous fun r : X ↦ 1 + ‖projReal (rightGaugeVec h (D r) z)‖ :=
      continuous_const.add (continuous_projReal hv_cont).norm
    have hnξ : Continuous fun r : X ↦ 1 + ‖projDualReal (rightGaugeVec h (D r) z)‖ :=
      continuous_const.add (continuous_projDualReal hv_cont).norm
    obtain ⟨Ma, hMa⟩ := isCompact_univ.exists_bound_of_continuousOn hna.continuousOn
    obtain ⟨Mξ, hMξ⟩ := isCompact_univ.exists_bound_of_continuousOn hnξ.continuousOn
    choose C_a hCa using fun j : ℕ ↦ (unitGaussianSpace p q).rapid d a₀ j
    choose C_0 hC0 using fun j : ℕ ↦ (unitGaussianSpace p q).rapid d 0 j
    let Mf : ℝ := ∑ j ∈ Finset.range (b₀ + 1), (max 0 (C_a j) + max 0 (C_0 j))
    refine ⟨C * (max 1 Ma) ^ a₀ * (max 1 Mξ) ^ b₀ * Mf, fun r m ↦ ?_⟩
    have ha_le : 1 + ‖projReal (rightGaugeVec h (D r) z)‖ ≤ max 1 Ma :=
      (le_abs_self _).trans ((hMa r (Set.mem_univ r)).trans (le_max_right 1 Ma))
    have hξ_le : 1 + ‖projDualReal (rightGaugeVec h (D r) z)‖ ≤ max 1 Mξ :=
      (le_abs_self _).trans ((hMξ r (Set.mem_univ r)).trans (le_max_right 1 Mξ))
    have hsum_f : (1 + (latLen m : ℝ)) ^ d *
        ∑ j ∈ Finset.range (b₀ + 1),
          (SchwartzMap.seminorm ℝ a₀ j ((unitGaussianSpace p q).slice m) +
            SchwartzMap.seminorm ℝ 0 j ((unitGaussianSpace p q).slice m)) ≤ Mf := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      rw [mul_add]
      exact add_le_add ((hCa j m).trans (le_max_right 0 _)) ((hC0 j m).trans (le_max_right 0 _))
    have hbd := hheis (projReal (rightGaugeVec h (D r) z)) (projDualReal (rightGaugeVec h (D r) z))
      0 m (projDualDisc (rightGaugeVec h (D r) z)) (unitGaussianSpace p q)
    simp only [sub_zero] at hbd
    calc (1 + (latLen m : ℝ)) ^ d *
            SchwartzMap.seminorm ℝ a₀ b₀
              ((rightGaugeShift h (D r) z (unitGaussianSpace p q)).slice m)
        ≤ (1 + (latLen m : ℝ)) ^ d *
            (C * (1 + ‖projReal (rightGaugeVec h (D r) z)‖) ^ a₀ *
              (1 + ‖projDualReal (rightGaugeVec h (D r) z)‖) ^ b₀ *
              ∑ j ∈ Finset.range (b₀ + 1),
                (SchwartzMap.seminorm ℝ a₀ j ((unitGaussianSpace p q).slice m) +
                  SchwartzMap.seminorm ℝ 0 j ((unitGaussianSpace p q).slice m))) :=
          mul_le_mul_of_nonneg_left hbd (by positivity)
      _ = C * (1 + ‖projReal (rightGaugeVec h (D r) z)‖) ^ a₀ *
            (1 + ‖projDualReal (rightGaugeVec h (D r) z)‖) ^ b₀ *
            ((1 + (latLen m : ℝ)) ^ d *
              ∑ j ∈ Finset.range (b₀ + 1),
                (SchwartzMap.seminorm ℝ a₀ j ((unitGaussianSpace p q).slice m) +
                  SchwartzMap.seminorm ℝ 0 j ((unitGaussianSpace p q).slice m))) := by ring
      _ ≤ C * (max 1 Ma) ^ a₀ * (max 1 Mξ) ^ b₀ * Mf := by
          have hnn : 0 ≤ (1 + (latLen m : ℝ)) ^ d *
              ∑ j ∈ Finset.range (b₀ + 1),
                (SchwartzMap.seminorm ℝ a₀ j ((unitGaussianSpace p q).slice m) +
                  SchwartzMap.seminorm ℝ 0 j ((unitGaussianSpace p q).slice m)) :=
            mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ by positivity)
          gcongr

/-- Continuous family of left-gauge shifts of `unitGaussianSpace p q` over `X`. -/
private noncomputable def bundleLeftGaugeShift (hγ : Continuous fun r ↦ (D r).γFin h)
    (hT : Continuous fun r ↦ (D r).T₁₁) (z : Fin n → ℝ) : BundleSpace X p q where
  fiber r := leftGaugeShift h (D r) z (unitGaussianSpace p q)
  eval_continuous m x := by
    have hv_cont := continuous_leftGaugeVec h hγ hT z
    have ha_c := continuous_projReal hv_cont
    have hξ_c := continuous_projDualReal hv_cont
    have hη_c := continuous_projDualDisc hv_cont
    have heq : (fun r : X ↦ (leftGaugeShift h (D r) z (unitGaussianSpace p q)).eval x m) =
        fun r : X ↦
          Complex.exp (2 * Real.pi * Complex.I *
              ((⟪x, projDualReal (leftGaugeVec h (D r) z)⟫_ℝ +
                ∑ j : Fin q, (m j : ℝ) * projDualDisc (leftGaugeVec h (D r) z) j : ℝ) : ℂ)) *
            (unitGaussianSpace p q).eval (x - projReal (leftGaugeVec h (D r) z)) m :=
      funext fun r ↦ by
        rw [leftGaugeShift_def, heisenbergOp_eval, ePhase_eq_exp, sub_zero]
    rw [heq]
    refine (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
      ((continuous_const.inner hξ_c).add (continuous_finsetSum _ fun j _ ↦
        continuous_const.mul ((continuous_apply j).comp hη_c)))))).mul ?_
    exact (((unitGaussianSpace p q).slice m).smooth ⊤).continuous.comp (continuous_const.sub ha_c)
  rapid_unif d a₀ b₀ := by
    obtain ⟨C, hC, hheis⟩ := exists_seminorm_heisenbergOp_bound (p := p) (q := q) a₀ b₀
    have hv_cont := continuous_leftGaugeVec h hγ hT z
    have hna : Continuous fun r : X ↦ 1 + ‖projReal (leftGaugeVec h (D r) z)‖ :=
      continuous_const.add (continuous_projReal hv_cont).norm
    have hnξ : Continuous fun r : X ↦ 1 + ‖projDualReal (leftGaugeVec h (D r) z)‖ :=
      continuous_const.add (continuous_projDualReal hv_cont).norm
    obtain ⟨Ma, hMa⟩ := isCompact_univ.exists_bound_of_continuousOn hna.continuousOn
    obtain ⟨Mξ, hMξ⟩ := isCompact_univ.exists_bound_of_continuousOn hnξ.continuousOn
    choose C_a hCa using fun j : ℕ ↦ (unitGaussianSpace p q).rapid d a₀ j
    choose C_0 hC0 using fun j : ℕ ↦ (unitGaussianSpace p q).rapid d 0 j
    let Mf : ℝ := ∑ j ∈ Finset.range (b₀ + 1), (max 0 (C_a j) + max 0 (C_0 j))
    refine ⟨C * (max 1 Ma) ^ a₀ * (max 1 Mξ) ^ b₀ * Mf, fun r m ↦ ?_⟩
    have ha_le : 1 + ‖projReal (leftGaugeVec h (D r) z)‖ ≤ max 1 Ma :=
      (le_abs_self _).trans ((hMa r (Set.mem_univ r)).trans (le_max_right 1 Ma))
    have hξ_le : 1 + ‖projDualReal (leftGaugeVec h (D r) z)‖ ≤ max 1 Mξ :=
      (le_abs_self _).trans ((hMξ r (Set.mem_univ r)).trans (le_max_right 1 Mξ))
    have hsum_f : (1 + (latLen m : ℝ)) ^ d *
        ∑ j ∈ Finset.range (b₀ + 1),
          (SchwartzMap.seminorm ℝ a₀ j ((unitGaussianSpace p q).slice m) +
            SchwartzMap.seminorm ℝ 0 j ((unitGaussianSpace p q).slice m)) ≤ Mf := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      rw [mul_add]
      exact add_le_add ((hCa j m).trans (le_max_right 0 _)) ((hC0 j m).trans (le_max_right 0 _))
    have hbd := hheis (projReal (leftGaugeVec h (D r) z)) (projDualReal (leftGaugeVec h (D r) z))
      0 m (projDualDisc (leftGaugeVec h (D r) z)) (unitGaussianSpace p q)
    simp only [sub_zero] at hbd
    calc (1 + (latLen m : ℝ)) ^ d *
            SchwartzMap.seminorm ℝ a₀ b₀
              ((leftGaugeShift h (D r) z (unitGaussianSpace p q)).slice m)
        ≤ (1 + (latLen m : ℝ)) ^ d *
            (C * (1 + ‖projReal (leftGaugeVec h (D r) z)‖) ^ a₀ *
              (1 + ‖projDualReal (leftGaugeVec h (D r) z)‖) ^ b₀ *
              ∑ j ∈ Finset.range (b₀ + 1),
                (SchwartzMap.seminorm ℝ a₀ j ((unitGaussianSpace p q).slice m) +
                  SchwartzMap.seminorm ℝ 0 j ((unitGaussianSpace p q).slice m))) :=
          mul_le_mul_of_nonneg_left hbd (by positivity)
      _ = C * (1 + ‖projReal (leftGaugeVec h (D r) z)‖) ^ a₀ *
            (1 + ‖projDualReal (leftGaugeVec h (D r) z)‖) ^ b₀ *
            ((1 + (latLen m : ℝ)) ^ d *
              ∑ j ∈ Finset.range (b₀ + 1),
                (SchwartzMap.seminorm ℝ a₀ j ((unitGaussianSpace p q).slice m) +
                  SchwartzMap.seminorm ℝ 0 j ((unitGaussianSpace p q).slice m))) := by ring
      _ ≤ C * (max 1 Ma) ^ a₀ * (max 1 Mξ) ^ b₀ * Mf := by
          have hnn : 0 ≤ (1 + (latLen m : ℝ)) ^ d *
              ∑ j ∈ Finset.range (b₀ + 1),
                (SchwartzMap.seminorm ℝ a₀ j ((unitGaussianSpace p q).slice m) +
                  SchwartzMap.seminorm ℝ 0 j ((unitGaussianSpace p q).slice m)) :=
            mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ by positivity)
          gcongr

/-- **Right fullness** of the bundle Rieffel–Li pre-imprimitivity bimodule in
`TwistedTorusBundle hγ`. -/
theorem full_right_bundle :
    (Submodule.span ℂ
      (Set.range fun pr : BundleSpace X p q × BundleSpace X p q ↦
        bundleSmoothToCStar hγ (fun r ↦ (D r).isAlt_γFin h)
          (bundleRightSmoothInner h hγ hT pr.1 pr.2))).topologicalClosure = ⊤ := by
  let halt := fun r ↦ (D r).isAlt_γFin h
  let A := TwistedTorusBundle hγ halt
  let S : Submodule ℂ A := Submodule.span ℂ
    (Set.range fun pr : BundleSpace X p q × BundleSpace X p q ↦
      bundleSmoothToCStar hγ halt (bundleRightSmoothInner h hγ hT pr.1 pr.2))
  let I : Submodule ℂ A := S.topologicalClosure
  have hI_cl : IsClosed (I : Set A) := S.isClosed_topologicalClosure
  let f₀ : BundleSpace X p q := BundleSpace.const X (unitGaussianSpace p q)
  let a₀ := bundleRightSmoothInner h hγ hT f₀ f₀
  have h0_mem : TwistedTorusBundle.centerIncl hγ halt (a₀.coeff 0) * bundleBasis hγ halt 0 ∈ I := by
    refine coeff_zero_mem_of_torus_gauge_mem (n := n) (E := A) (I := I) hI_cl
      (a := fun k ↦ TwistedTorusBundle.centerIncl hγ halt (a₀.coeff k) * bundleBasis hγ halt k)
      (summable_bundleSmoothToCStar_term hγ halt a₀) fun z ↦ ?_
    have heq : (∑' k : Fin n → ℤ, ePhase (∑ i : Fin n, (k i : ℝ) * z i) •
          (TwistedTorusBundle.centerIncl hγ halt (a₀.coeff k) * bundleBasis hγ halt k)) =
        bundleSmoothToCStar hγ halt
          (bundleRightSmoothInner h hγ hT (bundleRightGaugeShift h hT z)
            (bundleRightGaugeShift h hT z)) := by
      refine eq_of_eval_twistedTorusBundle hγ halt fun r ↦ ?_
      have hcont : Continuous (TwistedTorusBundle.eval hγ halt r) :=
        map_continuous (TwistedTorusBundle.eval hγ halt r).toNonUnitalStarAlgHom
      have hsum_z : Summable fun k : Fin n → ℤ ↦ ePhase (∑ i : Fin n, (k i : ℝ) * z i) •
          (TwistedTorusBundle.centerIncl hγ halt (a₀.coeff k) * bundleBasis hγ halt k) :=
        ((summable_bundleSmoothToCStar_term hγ halt a₀).congr fun k ↦ by
          rw [norm_smul, norm_ePhase, one_mul]).of_norm
      rw [(hsum_z.hasSum.map (TwistedTorusBundle.eval hγ halt r) hcont).tsum_eq.symm,
        eval_bundleSmoothToCStar, eval_bundleRightSmoothInner, smoothToTwistedGroupCStar_apply]
      refine tsum_congr fun k ↦ ?_
      change TwistedTorusBundle.eval hγ halt r (ePhase (∑ i : Fin n, (k i : ℝ) * z i) •
          (TwistedTorusBundle.centerIncl hγ halt (a₀.coeff k) * bundleBasis hγ halt k)) = _
      rw [map_smul, map_mul, TwistedTorusBundle.eval_centerIncl, eval_bundleBasis,
        smul_mul_assoc, one_mul, smul_smul]
      congr 1
      exact (rightSmoothInner_rightGaugeShift_coeff h (D r) z (unitGaussianSpace p q) k).symm
    rw [heq]
    exact Submodule.le_topologicalClosure S
      (Submodule.subset_span ⟨(bundleRightGaugeShift h hT z,
        bundleRightGaugeShift h hT z), rfl⟩)
  set c₀ : ℂ := l2Inner (unitGaussianSpace p q) (unitGaussianSpace p q)
  have hc_eq : TwistedTorusBundle.centerIncl hγ halt (a₀.coeff 0) * bundleBasis hγ halt 0 =
      c₀ • (1 : A) := by
    refine eq_of_eval_twistedTorusBundle hγ halt fun r ↦ ?_
    rw [map_mul, TwistedTorusBundle.eval_centerIncl, eval_bundleBasis, map_smul, map_one,
      smul_mul_assoc, one_mul, ofAdd_zero, twistedLeftRegular_one]
    congr 1
    change rightInnerCoeff (D r) (unitGaussianSpace p q) (unitGaussianSpace p q)
      (ofFinLat h 0) = c₀
    rw [ofFinLat_zero, rightInnerCoeff_zero]
  have hc_ne : c₀ ≠ 0 := by
    intro h0
    have hpos := l2Inner_unitGaussianSpace_pos p q
    rw [show (l2Inner (unitGaussianSpace p q) (unitGaussianSpace p q)) = 0 from h0,
      Complex.zero_re] at hpos
    exact lt_irrefl 0 hpos
  have hone_mem : (1 : A) ∈ I := by
    rw [hc_eq] at h0_mem
    simpa [smul_smul, inv_mul_cancel₀ hc_ne] using I.smul_mem c₀⁻¹ h0_mem
  have hmul_right : ∀ x ∈ I, ∀ a : BundleSmoothTorus hγ,
      x * bundleSmoothToCStar hγ halt a ∈ I := by
    intro x hx a
    have hS : ∀ y ∈ S, y * bundleSmoothToCStar hγ halt a ∈ I := by
      intro y hy
      refine Submodule.span_induction
        (p := fun y _ ↦ y * bundleSmoothToCStar hγ halt a ∈ I)
        ?_ (by simp)
        (fun u v _ _ hu hv ↦ by rw [add_mul]; exact I.add_mem hu hv)
        (fun c u _ hu ↦ by rw [smul_mul_assoc]; exact I.smul_mem c hu) hy
      rintro _ ⟨⟨f, g⟩, rfl⟩
      rw [← map_mul]
      have hact : bundleRightSmoothInner h hγ hT f g * a =
          bundleRightSmoothInner h hγ hT f (bundleRightSmoothAct h hγ hT g a) :=
        BundleSmoothTorus.eq_of_eval_eq fun r ↦ by
          simp only [BundleSmoothTorus.eval_mul, eval_bundleRightSmoothInner,
            fiber_bundleRightSmoothAct]
          exact (rightSmoothInner_rightSmoothAct h (D r) (f.fiber r) (g.fiber r) (a.eval r)).symm
      rw [hact]
      exact Submodule.le_topologicalClosure S
        (Submodule.subset_span ⟨(f, bundleRightSmoothAct h hγ hT g a), rfl⟩)
    exact (hI_cl.preimage (continuous_id.mul continuous_const)).closure_subset_iff.mpr hS hx
  rw [eq_top_iff]
  intro y _
  exact (denseRange_bundleSmoothToCStar hγ halt).induction
    (fun _ ⟨a, ha⟩ ↦ by rw [← ha]; simpa using hmul_right 1 hone_mem a) hI_cl y

/-- **Left fullness** of the bundle Rieffel–Li pre-imprimitivity bimodule in
`TwistedTorusBundle (continuous_γDualFin h hγ)`. -/
theorem full_left_bundle :
    (Submodule.span ℂ
      (Set.range fun pr : BundleSpace X p q × BundleSpace X p q ↦
        bundleSmoothToCStar (continuous_γDualFin h hγ) (fun r ↦ (D r).isAlt_γDualFin h)
          (bundleLeftSmoothInner h hγ hT pr.1 pr.2))).topologicalClosure = ⊤ := by
  let hγD := continuous_γDualFin h hγ
  let haltD := fun r ↦ (D r).isAlt_γDualFin h
  let B := TwistedTorusBundle hγD haltD
  let S : Submodule ℂ B := Submodule.span ℂ
    (Set.range fun pr : BundleSpace X p q × BundleSpace X p q ↦
      bundleSmoothToCStar hγD haltD (bundleLeftSmoothInner h hγ hT pr.1 pr.2))
  let I : Submodule ℂ B := S.topologicalClosure
  have hI_cl : IsClosed (I : Set B) := S.isClosed_topologicalClosure
  let f₀ : BundleSpace X p q := BundleSpace.const X (unitGaussianSpace p q)
  let b₀ := bundleLeftSmoothInner h hγ hT f₀ f₀
  have h0_mem :
      TwistedTorusBundle.centerIncl hγD haltD (b₀.coeff 0) * bundleBasis hγD haltD 0 ∈ I := by
    refine coeff_zero_mem_of_torus_gauge_mem (n := n) (E := B) (I := I) hI_cl
      (a := fun k ↦ TwistedTorusBundle.centerIncl hγD haltD (b₀.coeff k) * bundleBasis hγD haltD k)
      (summable_bundleSmoothToCStar_term hγD haltD b₀) fun z ↦ ?_
    have heq : (∑' k : Fin n → ℤ, ePhase (∑ i : Fin n, (k i : ℝ) * z i) •
          (TwistedTorusBundle.centerIncl hγD haltD (b₀.coeff k) * bundleBasis hγD haltD k)) =
        bundleSmoothToCStar hγD haltD
          (bundleLeftSmoothInner h hγ hT (bundleLeftGaugeShift h hγ hT z)
            (bundleLeftGaugeShift h hγ hT z)) := by
      refine eq_of_eval_twistedTorusBundle hγD haltD fun r ↦ ?_
      have hcont : Continuous (TwistedTorusBundle.eval hγD haltD r) :=
        map_continuous (TwistedTorusBundle.eval hγD haltD r).toNonUnitalStarAlgHom
      have hsum_z : Summable fun k : Fin n → ℤ ↦ ePhase (∑ i : Fin n, (k i : ℝ) * z i) •
          (TwistedTorusBundle.centerIncl hγD haltD (b₀.coeff k) * bundleBasis hγD haltD k) :=
        ((summable_bundleSmoothToCStar_term hγD haltD b₀).congr fun k ↦ by
          rw [norm_smul, norm_ePhase, one_mul]).of_norm
      rw [(hsum_z.hasSum.map (TwistedTorusBundle.eval hγD haltD r) hcont).tsum_eq.symm,
        eval_bundleSmoothToCStar, eval_bundleLeftSmoothInner, smoothToTwistedGroupCStar_apply]
      refine tsum_congr fun k ↦ ?_
      change TwistedTorusBundle.eval hγD haltD r (ePhase (∑ i : Fin n, (k i : ℝ) * z i) •
          (TwistedTorusBundle.centerIncl hγD haltD (b₀.coeff k) * bundleBasis hγD haltD k)) = _
      rw [map_smul, map_mul, TwistedTorusBundle.eval_centerIncl, eval_bundleBasis,
        smul_mul_assoc, one_mul, smul_smul]
      congr 1
      exact (leftSmoothInner_leftGaugeShift_coeff h (D r) z (unitGaussianSpace p q) k).symm
    rw [heq]
    exact Submodule.le_topologicalClosure S
      (Submodule.subset_span ⟨(bundleLeftGaugeShift h hγ hT z,
        bundleLeftGaugeShift h hγ hT z), rfl⟩)
  have hmul_left : ∀ b : BundleSmoothTorus hγD, ∀ x ∈ I,
      bundleSmoothToCStar hγD haltD b * x ∈ I := by
    intro b x hx
    have hS : ∀ y ∈ S, bundleSmoothToCStar hγD haltD b * y ∈ I := by
      intro y hy
      refine Submodule.span_induction
        (p := fun y _ ↦ bundleSmoothToCStar hγD haltD b * y ∈ I)
        ?_ (by simp)
        (fun u v _ _ hu hv ↦ by rw [mul_add]; exact I.add_mem hu hv)
        (fun c u _ hu ↦ by rw [mul_smul_comm]; exact I.smul_mem c hu) hy
      rintro _ ⟨⟨f, g⟩, rfl⟩
      rw [← map_mul]
      have hact : b * bundleLeftSmoothInner h hγ hT f g =
          bundleLeftSmoothInner h hγ hT (bundleLeftSmoothAct h hγ hT b f) g :=
        BundleSmoothTorus.eq_of_eval_eq fun r ↦ by
          simp only [BundleSmoothTorus.eval_mul, eval_bundleLeftSmoothInner,
            fiber_bundleLeftSmoothAct]
          exact (leftSmoothInner_leftSmoothAct h (D r) (b.eval r) (f.fiber r) (g.fiber r)).symm
      rw [hact]
      exact Submodule.le_topologicalClosure S
        (Submodule.subset_span ⟨(bundleLeftSmoothAct h hγ hT b f, g), rfl⟩)
    exact (hI_cl.preimage (continuous_const.mul continuous_id)).closure_subset_iff.mpr hS hx
  set c₀ : ℂ := l2Inner (unitGaussianSpace p q) (unitGaussianSpace p q)
  have hc_ne : c₀ ≠ 0 := by
    intro h0
    have hpos := l2Inner_unitGaussianSpace_pos p q
    rw [show (l2Inner (unitGaussianSpace p q) (unitGaussianSpace p q)) = 0 from h0,
      Complex.zero_re] at hpos
    exact lt_irrefl 0 hpos
  let invDet : C(X, ℂ) :=
    ⟨fun r ↦ ((|(D r).T₁₁.det| : ℝ) : ℂ) * c₀⁻¹,
      (Complex.continuous_ofReal.comp (continuous_abs.comp hT.matrix_det)).mul continuous_const⟩
  have hone_eq : bundleSmoothToCStar hγD haltD (BundleSmoothTorus.single hγD invDet 0) *
      (TwistedTorusBundle.centerIncl hγD haltD (b₀.coeff 0) * bundleBasis hγD haltD 0) =
      (1 : B) := by
    refine eq_of_eval_twistedTorusBundle hγD haltD fun r ↦ ?_
    rw [map_mul, map_mul, bundleSmoothToCStar_single, map_mul, TwistedTorusBundle.eval_centerIncl,
      TwistedTorusBundle.eval_centerIncl, eval_bundleBasis, ofAdd_zero,
      twistedLeftRegular_one, map_one, smul_mul_assoc, smul_mul_assoc, one_mul, one_mul,
      mul_one, smul_smul]
    have hcoeff : b₀.coeff 0 r = ((|(D r).T₁₁.det|⁻¹ : ℝ) : ℂ) * c₀ := by
      change leftInnerCoeff (D r) (unitGaussianSpace p q) (unitGaussianSpace p q) (ofFinLat h 0) = _
      rw [ofFinLat_zero, leftInnerCoeff_zero, Complex.real_smul]
    have hmul1 : invDet r * b₀.coeff 0 r = 1 := by
      rw [hcoeff]
      change (((|(D r).T₁₁.det| : ℝ) : ℂ) * c₀⁻¹) * (((|(D r).T₁₁.det|⁻¹ : ℝ) : ℂ) * c₀) = 1
      have hdet_ne : ((|(D r).T₁₁.det| : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (abs_ne_zero.mpr (D r).det_ne_zero)
      calc (((|(D r).T₁₁.det| : ℝ) : ℂ) * c₀⁻¹) * (((|(D r).T₁₁.det|⁻¹ : ℝ) : ℂ) * c₀)
          = (((|(D r).T₁₁.det| : ℝ) : ℂ) * ((|(D r).T₁₁.det| : ℝ) : ℂ)⁻¹) * (c₀⁻¹ * c₀) := by
            rw [Complex.ofReal_inv]; ring
        _ = 1 := by rw [mul_inv_cancel₀ hdet_ne, inv_mul_cancel₀ hc_ne, mul_one]
    rw [hmul1, one_smul]
  have hone_mem : (1 : B) ∈ I := by
    rw [← hone_eq]
    exact hmul_left (BundleSmoothTorus.single hγD invDet 0) _ h0_mem
  rw [eq_top_iff]
  intro y _
  exact (denseRange_bundleSmoothToCStar hγD haltD).induction
    (fun _ ⟨b, hb⟩ ↦ by rw [← hb]; simpa using hmul_left b 1 hone_mem) hI_cl y

end BundlePositivityAndFullness

/-! ### Section 4: `bundlePreImprimitivity`, Fiber $K_0$-Naturality, and Pfaffian Trace -/

section BundleImprimitivityAndNaturality

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] [FirstCountableTopology X]
  {p q n : ℕ} (h : 2 * p + q = n) {D : X → SymplecticFrame p q}
  (hγ : Continuous fun r ↦ (D r).γFin h) (hT : Continuous fun r ↦ (D r).T₁₁)

/-- Left module structure on `BundleSpace X p q` over
`bundleSmoothSubalgebra (continuous_γDualFin h hγ) (fun r ↦ (D r).isAlt_γDualFin h)`. -/
@[instance_reducible] noncomputable def bundleLeftModule :
    Module (bundleSmoothSubalgebra (continuous_γDualFin h hγ) (fun r ↦ (D r).isAlt_γDualFin h))
      (BundleSpace X p q) where
  smul b f := bundleLeftSmoothAct h hγ hT
    ((bundleSmoothSubalgebraEquiv (continuous_γDualFin h hγ)
      (fun r ↦ (D r).isAlt_γDualFin h)).symm b) f
  one_smul f := BundleSpace.ext fun r ↦ by
    let e := (bundleSmoothSubalgebraEquiv (continuous_γDualFin h hγ)
      (fun r ↦ (D r).isAlt_γDualFin h)).symm
    change leftSmoothAct h (D r) ((e 1).eval r) (f.fiber r) = _
    rw [map_one, BundleSmoothTorus.eval_one, leftSmoothAct_one]
  mul_smul b₁ b₂ f := BundleSpace.ext fun r ↦ by
    let e := (bundleSmoothSubalgebraEquiv (continuous_γDualFin h hγ)
      (fun r ↦ (D r).isAlt_γDualFin h)).symm
    change leftSmoothAct h (D r) ((e (b₁ * b₂)).eval r) (f.fiber r) =
      leftSmoothAct h (D r) ((e b₁).eval r) (leftSmoothAct h (D r) ((e b₂).eval r) (f.fiber r))
    rw [map_mul, BundleSmoothTorus.eval_mul, leftSmoothAct_mul]
  smul_zero b := BundleSpace.ext fun r ↦ leftSmoothAct_zero_right h (D r) _
  smul_add b f g := BundleSpace.ext fun r ↦
    leftSmoothAct_add_right h (D r) _ (f.fiber r) (g.fiber r)
  add_smul b₁ b₂ f := BundleSpace.ext fun r ↦ by
    let e := (bundleSmoothSubalgebraEquiv (continuous_γDualFin h hγ)
      (fun r ↦ (D r).isAlt_γDualFin h)).symm
    change leftSmoothAct h (D r) ((e (b₁ + b₂)).eval r) (f.fiber r) =
      leftSmoothAct h (D r) ((e b₁).eval r) (f.fiber r) +
        leftSmoothAct h (D r) ((e b₂).eval r) (f.fiber r)
    rw [map_add, BundleSmoothTorus.eval_add, leftSmoothAct_add_left]
  zero_smul f := BundleSpace.ext fun r ↦ by
    let e := (bundleSmoothSubalgebraEquiv (continuous_γDualFin h hγ)
      (fun r ↦ (D r).isAlt_γDualFin h)).symm
    change leftSmoothAct h (D r) ((e 0).eval r) (f.fiber r) = 0
    rw [map_zero, BundleSmoothTorus.eval_zero, leftSmoothAct_zero_left]

/-- Right module structure on `BundleSpace X p q` over
`(bundleSmoothSubalgebra hγ (fun r ↦ (D r).isAlt_γFin h))ᵐᵒᵖ`. -/
@[instance_reducible] noncomputable def bundleRightModule :
    Module (bundleSmoothSubalgebra hγ (fun r ↦ (D r).isAlt_γFin h))ᵐᵒᵖ (BundleSpace X p q) where
  smul a f := bundleRightSmoothAct h hγ hT f
    ((bundleSmoothSubalgebraEquiv hγ (fun r ↦ (D r).isAlt_γFin h)).symm (unop a))
  one_smul f := BundleSpace.ext fun r ↦ by
    let e := (bundleSmoothSubalgebraEquiv hγ (fun r ↦ (D r).isAlt_γFin h)).symm
    change rightSmoothAct h (D r) (f.fiber r) ((e (unop 1)).eval r) = _
    rw [unop_one, map_one, BundleSmoothTorus.eval_one, rightSmoothAct_one]
  mul_smul a₁ a₂ f := BundleSpace.ext fun r ↦ by
    let e := (bundleSmoothSubalgebraEquiv hγ (fun r ↦ (D r).isAlt_γFin h)).symm
    change rightSmoothAct h (D r) (f.fiber r) ((e (unop (a₁ * a₂))).eval r) =
      rightSmoothAct h (D r) (rightSmoothAct h (D r) (f.fiber r) ((e (unop a₂)).eval r))
        ((e (unop a₁)).eval r)
    rw [unop_mul, map_mul, BundleSmoothTorus.eval_mul, rightSmoothAct_mul]
  smul_zero a := BundleSpace.ext fun r ↦ rightSmoothAct_zero_left h (D r) _
  smul_add a f g := BundleSpace.ext fun r ↦
    rightSmoothAct_add_left h (D r) (f.fiber r) (g.fiber r) _
  add_smul a₁ a₂ f := BundleSpace.ext fun r ↦ by
    let e := (bundleSmoothSubalgebraEquiv hγ (fun r ↦ (D r).isAlt_γFin h)).symm
    change rightSmoothAct h (D r) (f.fiber r) ((e (unop (a₁ + a₂))).eval r) =
      rightSmoothAct h (D r) (f.fiber r) ((e (unop a₁)).eval r) +
        rightSmoothAct h (D r) (f.fiber r) ((e (unop a₂)).eval r)
    rw [unop_add, map_add, BundleSmoothTorus.eval_add, rightSmoothAct_add_right]
  zero_smul f := BundleSpace.ext fun r ↦ by
    let e := (bundleSmoothSubalgebraEquiv hγ (fun r ↦ (D r).isAlt_γFin h)).symm
    change rightSmoothAct h (D r) (f.fiber r) ((e (unop 0)).eval r) = 0
    rw [unop_zero, map_zero, BundleSmoothTorus.eval_zero, rightSmoothAct_zero_right]

/-- **Rieffel–Li bundle pre-imprimitivity bimodule** on `BundleSpace X p q` between the twisted
transformation groupoid $C^*$-algebra bundles $\mathcal{B} = C^*(\mathbb{Z}^n \times X,
\omega_{\gamma'})$ and $\mathcal{A} = C^*(\mathbb{Z}^n \times X, \omega_\gamma)$. -/
noncomputable def bundlePreImprimitivity :
    PreImprimitivityBimodule
      (TwistedTorusBundle (continuous_γDualFin h hγ) (fun r ↦ (D r).isAlt_γDualFin h))
      (TwistedTorusBundle hγ (fun r ↦ (D r).isAlt_γFin h))
      (bundleSmoothSubalgebra (continuous_γDualFin h hγ) (fun r ↦ (D r).isAlt_γDualFin h))
      (bundleSmoothSubalgebra hγ (fun r ↦ (D r).isAlt_γFin h))
      (BundleSpace X p q) := by
  let hγD := continuous_γDualFin h hγ
  let haltD := fun r ↦ (D r).isAlt_γDualFin h
  let halt := fun r ↦ (D r).isAlt_γFin h
  let eB := bundleSmoothSubalgebraEquiv hγD haltD
  let eA := bundleSmoothSubalgebraEquiv hγ halt
  exact PreImprimitivityBimodule.mk
    (denseRange_bundleSmoothToCStar hγD haltD)
    (denseRange_bundleSmoothToCStar hγ halt)
    (bundleLeftModule h hγ hT)
    (@IsScalarTower.mk ℂ (bundleSmoothSubalgebra hγD haltD) (BundleSpace X p q) _
      (bundleLeftModule h hγ hT).toSMul _ fun c b f ↦ BundleSpace.ext fun r ↦ by
        change leftSmoothAct h (D r) ((eB.symm (c • b)).eval r) (f.fiber r) =
          c • leftSmoothAct h (D r) ((eB.symm b).eval r) (f.fiber r)
        rw [map_smul, BundleSmoothTorus.eval_smul, leftSmoothAct_smul_left])
    (bundleRightModule h hγ hT)
    (@IsScalarTower.mk ℂ (bundleSmoothSubalgebra hγ halt)ᵐᵒᵖ (BundleSpace X p q) _
      (bundleRightModule h hγ hT).toSMul _ fun c a f ↦ BundleSpace.ext fun r ↦ by
        change rightSmoothAct h (D r) (f.fiber r) ((eA.symm (unop (c • a))).eval r) =
          c • rightSmoothAct h (D r) (f.fiber r) ((eA.symm (unop a)).eval r)
        rw [unop_smul, map_smul, BundleSmoothTorus.eval_smul, rightSmoothAct_smul_right])
    (@SMulCommClass.mk (bundleSmoothSubalgebra hγD haltD) (bundleSmoothSubalgebra hγ halt)ᵐᵒᵖ
      (BundleSpace X p q) (bundleLeftModule h hγ hT).toSMul (bundleRightModule h hγ hT).toSMul
      fun b a f ↦ BundleSpace.ext fun r ↦ leftSmoothAct_rightSmoothAct_comm h (D r) _ (f.fiber r) _)
    (fun f g ↦ eB (bundleLeftSmoothInner h hγ hT f g))
    (fun f g ↦ eA (bundleRightSmoothInner h hγ hT f g))
    (fun f g z ↦ (congrArg eB (BundleSmoothTorus.eq_of_eval_eq fun r ↦ by
      simp only [BundleSmoothTorus.eval_add, eval_bundleLeftSmoothInner]
      exact leftSmoothInner_add_left h (D r) (f.fiber r) (g.fiber r) (z.fiber r))).trans
      (map_add ..))
    (fun b f g ↦ (congrArg eB (BundleSmoothTorus.eq_of_eval_eq fun r ↦ by
      change (bundleLeftSmoothInner h hγ hT (bundleLeftSmoothAct h hγ hT (eB.symm b) f) g).eval r =
        ((eB.symm b) * bundleLeftSmoothInner h hγ hT f g).eval r
      simp only [BundleSmoothTorus.eval_mul, eval_bundleLeftSmoothInner, fiber_bundleLeftSmoothAct]
      exact leftSmoothInner_leftSmoothAct h (D r) _ (f.fiber r) (g.fiber r))).trans
      ((map_mul ..).trans (congrArg (· * _) (eB.apply_symm_apply b))))
    (fun c f g ↦ (congrArg eB (BundleSmoothTorus.eq_of_eval_eq fun r ↦ by
      change (bundleLeftSmoothInner h hγ hT (c • f) g).eval r =
        (c • bundleLeftSmoothInner h hγ hT f g).eval r
      simp only [BundleSmoothTorus.eval_smul, eval_bundleLeftSmoothInner, BundleSpace.fiber_smul]
      exact leftSmoothInner_smul_left_complex h (D r) c (f.fiber r) (g.fiber r))).trans
      (map_smul ..))
    (fun f g ↦ (map_star eB _).symm.trans (congrArg eB (BundleSmoothTorus.eq_of_eval_eq fun r ↦ by
      simp only [BundleSmoothTorus.eval_star, eval_bundleLeftSmoothInner]
      exact star_leftSmoothInner h (D r) (f.fiber r) (g.fiber r))))
    (fun f ↦ bundleLeftSmoothInner_self_nonneg h hγ hT f)
    (fun f g z ↦ (congrArg eA (BundleSmoothTorus.eq_of_eval_eq fun r ↦ by
      simp only [BundleSmoothTorus.eval_add, eval_bundleRightSmoothInner]
      exact rightSmoothInner_add_right h (D r) (f.fiber r) (g.fiber r) (z.fiber r))).trans
      (map_add ..))
    (fun a f g ↦ (congrArg eA (BundleSmoothTorus.eq_of_eval_eq fun r ↦ by
      change (bundleRightSmoothInner h hγ hT f
          (bundleRightSmoothAct h hγ hT g (eA.symm a))).eval r =
        (bundleRightSmoothInner h hγ hT f g * (eA.symm a)).eval r
      simp only [BundleSmoothTorus.eval_mul, eval_bundleRightSmoothInner,
        fiber_bundleRightSmoothAct]
      exact rightSmoothInner_rightSmoothAct h (D r) (f.fiber r) (g.fiber r) _)).trans
      ((map_mul ..).trans (congrArg (_ * ·) (eA.apply_symm_apply a))))
    (fun c f g ↦ (congrArg eA (BundleSmoothTorus.eq_of_eval_eq fun r ↦ by
      change (bundleRightSmoothInner h hγ hT f (c • g)).eval r =
        (c • bundleRightSmoothInner h hγ hT f g).eval r
      simp only [BundleSmoothTorus.eval_smul, eval_bundleRightSmoothInner, BundleSpace.fiber_smul]
      exact rightSmoothInner_smul_right_complex h (D r) c (f.fiber r) (g.fiber r))).trans
      (map_smul ..))
    (fun f g ↦ (map_star eA _).symm.trans (congrArg eA (BundleSmoothTorus.eq_of_eval_eq fun r ↦ by
      simp only [BundleSmoothTorus.eval_star, eval_bundleRightSmoothInner]
      exact star_rightSmoothInner h (D r) (f.fiber r) (g.fiber r))))
    (fun f ↦ bundleRightSmoothInner_self_nonneg h hγ hT f)
    (fun x y z ↦ BundleSpace.ext fun r ↦ by
      change leftSmoothAct h (D r)
          ((eB.symm (eB (bundleLeftSmoothInner h hγ hT x y))).eval r) (z.fiber r) =
        rightSmoothAct h (D r) (x.fiber r)
          ((eA.symm (eA (bundleRightSmoothInner h hγ hT y z))).eval r)
      rw [eB.symm_apply_apply, eA.symm_apply_apply,
        eval_bundleLeftSmoothInner, eval_bundleRightSmoothInner]
      exact rieffel_assoc h (D r) (x.fiber r) (y.fiber r) (z.fiber r))
    (fun b f ↦ by
      have hb : (b : TwistedTorusBundle hγD haltD) = bundleSmoothToCStar hγD haltD (eB.symm b) :=
        (congrArg Subtype.val (eB.apply_symm_apply b)).symm
      rw [coe_bundleSmoothSubalgebraEquiv, coe_bundleSmoothSubalgebraEquiv, hb]
      exact bundleRightSmoothInner_leftSmoothAct_le h hγ hT _ f)
    (fun a f ↦ by
      have ha : (a : TwistedTorusBundle hγ halt) = bundleSmoothToCStar hγ halt (eA.symm a) :=
        (congrArg Subtype.val (eA.apply_symm_apply a)).symm
      rw [coe_bundleSmoothSubalgebraEquiv, coe_bundleSmoothSubalgebraEquiv, ha]
      exact bundleLeftSmoothInner_rightSmoothAct_le h hγ hT _ f)
    (full_right_bundle h hγ hT)
    (full_left_bundle h hγ hT)

/-- Canonical $K_0$-class $[\mathcal{E}]_0 \in K_0(C^*(\mathbb{Z}^n \times X, \omega_\gamma))$ of
the completed Rieffel–Li Heisenberg bundle imprimitivity bimodule. -/
noncomputable def bundleK0Class :
    StarProjection.OrderedK0 (TwistedTorusBundle hγ (fun r ↦ (D r).isAlt_γFin h)) :=
  ImprimitivityBimodule.k0Class
    (TwistedTorusBundle (continuous_γDualFin h hγ) (fun r ↦ (D r).isAlt_γDualFin h))
    (TwistedTorusBundle hγ (fun r ↦ (D r).isAlt_γFin h))
    (bundlePreImprimitivity h hγ hT).Completion

/-- Contractive fiber-evaluation map from the completed bundle imprimitivity bimodule to the
completed fiber imprimitivity bimodule at `r ∈ X`. -/
noncomputable def bundleEvalCLM (r : X) :
    (bundlePreImprimitivity h hγ hT).Completion →L[ℂ]
      (fiberPreImprimitivity h (D r)).Completion := by
  let P := bundlePreImprimitivity h hγ hT
  let Pr := fiberPreImprimitivity h (D r)
  let evA := TwistedTorusBundle.eval hγ (fun s ↦ (D s).isAlt_γFin h) r
  let gPre : P.PreSpace →ₗ[ℂ] Pr.Completion :=
    { toFun := fun z ↦ Pr.toCompletion ((P.toPreSpace.symm z).fiber r)
      map_add' := fun z₁ z₂ ↦ by
        rw [map_add, BundleSpace.fiber_add, map_add]
      map_smul' := fun c z ↦ by
        rw [map_smul, BundleSpace.fiber_smul, map_smul, RingHom.id_apply] }
  let gPreCLM : P.PreSpace →L[ℂ] Pr.Completion :=
    gPre.mkContinuous 1 fun z ↦ by
      rw [one_mul]
      let f : BundleSpace X p q := P.toPreSpace.symm z
      have hz : z = P.toPreSpace f := (P.toPreSpace.apply_symm_apply z).symm
      rw [hz]
      change ‖Pr.toCompletion (f.fiber r)‖ ≤ ‖P.toPreSpace f‖
      rw [Pr.norm_toCompletion, P.norm_toPreSpace]
      refine Real.sqrt_le_sqrt ?_
      have hev : (Pr.rightInner₀ (f.fiber r) (f.fiber r) :
            TwistedGroupCStar (Multiplicative (Fin n → ℤ)) (torusCocycle ((D r).γFin h))) =
          evA (P.rightInner₀ f f : TwistedTorusBundle hγ (fun s ↦ (D s).isAlt_γFin h)) := by
        change smoothToTwistedGroupCStar ((D r).isAlt_γFin h)
            (rightSmoothInner h (D r) (f.fiber r) (f.fiber r)) =
          evA (bundleSmoothToCStar hγ (fun s ↦ (D s).isAlt_γFin h)
            (bundleRightSmoothInner h hγ hT f f))
        rw [eval_bundleSmoothToCStar, eval_bundleRightSmoothInner]
      calc ‖(Pr.rightInner₀ (f.fiber r) (f.fiber r) :
              TwistedGroupCStar (Multiplicative (Fin n → ℤ)) (torusCocycle ((D r).γFin h)))‖
          = ‖evA (P.rightInner₀ f f : TwistedTorusBundle hγ (fun s ↦ (D s).isAlt_γFin h))‖ := by
            rw [hev]
        _ ≤ ‖(P.rightInner₀ f f : TwistedTorusBundle hγ (fun s ↦ (D s).isAlt_γFin h))‖ :=
            NonUnitalStarAlgHom.norm_apply_le evA.toNonUnitalStarAlgHom _
  exact gPreCLM.fromCompletion

@[simp] lemma bundleEvalCLM_toCompletion (r : X) (f : BundleSpace X p q) :
    bundleEvalCLM h hγ hT r ((bundlePreImprimitivity h hγ hT).toCompletion f) =
      (fiberPreImprimitivity h (D r)).toCompletion (f.fiber r) := by
  let P := bundlePreImprimitivity h hγ hT
  dsimp only [bundleEvalCLM]
  change (LinearMap.mkContinuous _ 1 _).fromCompletion (P.toPreSpace f : P.Completion) = _
  rw [ContinuousLinearMap.fromCompletion_apply_coe]
  rfl

/-- **Fiber $K_0$-naturality of the Rieffel–Li bundle bimodule:** for every $r \in X$,
$K_0(\mathrm{ev}_r)([\mathcal{E}]_0) = [\mathcal{E}_r]_0$. -/
theorem orderedK0_map_bundleK0Class (r : X) :
    StarProjection.OrderedK0.map
        (TwistedTorusBundle.eval hγ (fun s ↦ (D s).isAlt_γFin h) r)
        (bundleK0Class h hγ hT) =
      fiberK0Class h (D r) := by
  let P := bundlePreImprimitivity h hγ hT
  let Pr := fiberPreImprimitivity h (D r)
  let B := TwistedTorusBundle (continuous_γDualFin h hγ) (fun s ↦ (D s).isAlt_γDualFin h)
  let A := TwistedTorusBundle hγ (fun s ↦ (D s).isAlt_γFin h)
  let Br := TwistedGroupCStar (Multiplicative (Fin n → ℤ)) (torusCocycle ((D r).γDualFin h))
  let Ar := TwistedGroupCStar (Multiplicative (Fin n → ℤ)) (torusCocycle ((D r).γFin h))
  let evB : B →⋆ₐ[ℂ] Br := TwistedTorusBundle.eval (continuous_γDualFin h hγ)
    (fun s ↦ (D s).isAlt_γDualFin h) r
  let evA : A →⋆ₐ[ℂ] Ar := TwistedTorusBundle.eval hγ (fun s ↦ (D s).isAlt_γFin h) r
  let Φ := bundleEvalCLM h hγ hT r
  have hΦ_dense : DenseRange P.toCompletion := P.denseRange_toCompletion
  have h_right : ∀ x y : P.Completion,
      rightInner Ar (Φ x) (Φ y) = evA (rightInner A x y) := by
    have hcontL : Continuous fun p : P.Completion × P.Completion ↦
        rightInner Ar (Φ p.1) (Φ p.2) :=
      (continuous_rightInner (A := Ar) (E := Pr.Completion)).comp
        (Φ.continuous.prodMap Φ.continuous)
    have hcontR : Continuous fun p : P.Completion × P.Completion ↦
        evA (rightInner A p.1 p.2) :=
      (map_continuous evA.toNonUnitalStarAlgHom).comp
        (continuous_rightInner (A := A) (E := P.Completion))
    intro x y
    exact congrFun ((hΦ_dense.prodMap hΦ_dense).equalizer hcontL hcontR <| funext fun ⟨f, g⟩ ↦ by
      change rightInner Ar (Φ (P.toCompletion f)) (Φ (P.toCompletion g)) =
        evA (rightInner A (P.toCompletion f) (P.toCompletion g))
      rw [bundleEvalCLM_toCompletion, bundleEvalCLM_toCompletion,
        Pr.rightInner_toCompletion, P.rightInner_toCompletion]
      change smoothToTwistedGroupCStar ((D r).isAlt_γFin h)
          (rightSmoothInner h (D r) (f.fiber r) (g.fiber r)) =
        evA (bundleSmoothToCStar hγ (fun s ↦ (D s).isAlt_γFin h)
          (bundleRightSmoothInner h hγ hT f g))
      rw [eval_bundleSmoothToCStar, eval_bundleRightSmoothInner]) (x, y)
  have h_left : ∀ x y : P.Completion,
      leftInner Br (Φ x) (Φ y) = evB (leftInner B x y) := by
    have hcontL : Continuous fun p : P.Completion × P.Completion ↦
        leftInner Br (Φ p.1) (Φ p.2) :=
      (continuous_leftInner (B := Br) (E := Pr.Completion)).comp
        (Φ.continuous.prodMap Φ.continuous)
    have hcontR : Continuous fun p : P.Completion × P.Completion ↦
        evB (leftInner B p.1 p.2) :=
      (map_continuous evB.toNonUnitalStarAlgHom).comp
        (continuous_leftInner (B := B) (E := P.Completion))
    intro x y
    exact congrFun ((hΦ_dense.prodMap hΦ_dense).equalizer hcontL hcontR <| funext fun ⟨f, g⟩ ↦ by
      change leftInner Br (Φ (P.toCompletion f)) (Φ (P.toCompletion g)) =
        evB (leftInner B (P.toCompletion f) (P.toCompletion g))
      rw [bundleEvalCLM_toCompletion, bundleEvalCLM_toCompletion,
        Pr.leftInner_toCompletion, P.leftInner_toCompletion]
      change smoothToTwistedGroupCStar ((D r).isAlt_γDualFin h)
          (leftSmoothInner h (D r) (f.fiber r) (g.fiber r)) =
        evB (bundleSmoothToCStar (continuous_γDualFin h hγ) (fun s ↦ (D s).isAlt_γDualFin h)
          (bundleLeftSmoothInner h hγ hT f g))
      rw [eval_bundleSmoothToCStar, eval_bundleLeftSmoothInner]) (x, y)
  exact ImprimitivityBimodule.orderedK0_map_k0Class
    (B := B) (A := A) (E := P.Completion) (B' := Br) (A' := Ar) (E' := Pr.Completion)
    evA evB Φ h_left h_right

/-- **Fiberwise Pfaffian $K_0$-trace of the bundle bimodule:**
`Tr_{A_{γ(r)}}(K₀(ev_r)([ℰ]₀)) = pf(γ(r)₁₁)` whenever `pf(γ(r)₁₁) > 0`. -/
theorem k0TraceHom_eval_bundleK0Class_pfaffian (r : X)
    (hpf : 0 < ((D r).isAlt.submatrix Sum.inl).pfaffian) :
    (twistedGroupTrace_isTracialState (torusCocycle ((D r).γFin h))).k0TraceHom
        (StarProjection.OrderedK0.map
          (TwistedTorusBundle.eval hγ (fun s ↦ (D s).isAlt_γFin h) r)
          (bundleK0Class h hγ hT)) =
      ((D r).isAlt.submatrix Sum.inl).pfaffian := by
  rw [orderedK0_map_bundleK0Class, k0TraceHom_fiberK0Class_pfaffian h (D r) hpf]

end BundleImprimitivityAndNaturality

/-! ### Section 5: Non-Vacuity Witnesses -/

section NonVacuity

/-- Positive non-vacuity witness: on `X = unitInterval`, `p = 1`, `q = 0`, `n = 2`, the constant
symplectic frame `T₁₁ = I₂` yields a nontrivial bundle imprimitivity bimodule whose fiber
$K_0$-class has trace `1 ≠ 0`. -/
theorem exists_bundleK0Class_trace_eq_one :
    ∃ (D : unitInterval → SymplecticFrame 1 0)
      (hγ : Continuous fun r ↦ (D r).γFin (by norm_num : 2 * 1 + 0 = 2))
      (hT : Continuous fun r ↦ (D r).T₁₁),
      ∀ r : unitInterval,
        (twistedGroupTrace_isTracialState
            (torusCocycle ((D r).γFin (by norm_num : 2 * 1 + 0 = 2)))).k0TraceHom
          (StarProjection.OrderedK0.map
            (TwistedTorusBundle.eval hγ (fun s ↦ (D s).isAlt_γFin (by norm_num)) r)
            (bundleK0Class (by norm_num : 2 * 1 + 0 = 2) hγ hT)) = 1 := by
  let D₀ : SymplecticFrame 1 0 :=
    { γ := Matrix.fromBlocks (PaperLib.Matrix.symplecticSplit ℝ 1) 0 0 0
      isAlt := Matrix.isAlternating_iff.mpr ⟨by
        rw [Matrix.fromBlocks_transpose, Matrix.fromBlocks_neg,
          (PaperLib.Matrix.isAlternating_symplecticSplit ℝ 1).transpose_eq_neg]
        simp, fun i ↦ by
        rcases i with i | i
        · exact (PaperLib.Matrix.isAlternating_symplecticSplit ℝ 1).diag_eq_zero i
        · exact Fin.elim0 i⟩
      T₁₁ := 1
      det_ne_zero := by simp
      factor := by simp }
  refine ⟨fun _ ↦ D₀, continuous_const, continuous_const, fun r ↦ ?_⟩
  rw [orderedK0_map_bundleK0Class, k0TraceHom_fiberK0Class]
  simp [D₀]

/-- Sharpness witness: on `X = unitInterval`, `p = 1`, `q = 0`, `n = 2`, rescaling the constant
symplectic factor by `2` gives a distinct fiber $K_0$-trace `4 ≠ 1`, confirming that
`bundleK0Class` depends nontrivially on the symplectic block Pfaffian. -/
theorem exists_bundleK0Class_trace_eq_four :
    ∃ (D : unitInterval → SymplecticFrame 1 0)
      (hγ : Continuous fun r ↦ (D r).γFin (by norm_num : 2 * 1 + 0 = 2))
      (hT : Continuous fun r ↦ (D r).T₁₁),
      ∀ r : unitInterval,
        (twistedGroupTrace_isTracialState
            (torusCocycle ((D r).γFin (by norm_num : 2 * 1 + 0 = 2)))).k0TraceHom
          (StarProjection.OrderedK0.map
            (TwistedTorusBundle.eval hγ (fun s ↦ (D s).isAlt_γFin (by norm_num)) r)
            (bundleK0Class (by norm_num : 2 * 1 + 0 = 2) hγ hT)) = 4 := by
  let D₂ : SymplecticFrame 1 0 :=
    { γ := Matrix.fromBlocks ((2 : ℝ) • ((2 : ℝ) • PaperLib.Matrix.symplecticSplit ℝ 1)) 0 0 0
      isAlt := Matrix.isAlternating_iff.mpr ⟨by
        rw [Matrix.fromBlocks_transpose, Matrix.fromBlocks_neg,
          Matrix.transpose_smul, Matrix.transpose_smul,
          (PaperLib.Matrix.isAlternating_symplecticSplit ℝ 1).transpose_eq_neg]
        simp, fun i ↦ by
        rcases i with i | i
        · simp
        · exact Fin.elim0 i⟩
      T₁₁ := (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
      det_ne_zero := by simp
      factor := by simp }
  refine ⟨fun _ ↦ D₂, continuous_const, continuous_const, fun r ↦ ?_⟩
  rw [orderedK0_map_bundleK0Class, k0TraceHom_fiberK0Class]
  norm_num [D₂]

end NonVacuity

end RieffelHeisenberg

end CStarAlgebra
