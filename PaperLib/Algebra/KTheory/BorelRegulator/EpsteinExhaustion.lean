/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.KTheory.BorelRegulator.EpsteinZeta
public import PaperLib.Algebra.KTheory.BorelRegulator.SiegelVoronoiFinite

import all PaperLib.Algebra.KTheory.BorelRegulator.SiegelVoronoiFinite
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Compactly-Supported Epstein-Zeta Cutoff Family on Congruence Fundamental Domains

Constructs under standard Lean axioms (`[propext, Classical.choice, Quot.sound]`), building on
`EpsteinZeta`, `SiegelVoronoiFinite`, and `ProjectiveHaarBox`, the smooth `SL_N(𝓞 F₀)`-invariant
cutoff family `epsteinCutoff R` on `ArchPosCone F₀ N`:

1. **Smooth Cutoff Family `epsteinCutoff R`**: defines
   `χ_R(P) = 1 - Real.smoothTransition (Real.log (epsteinZeta P) / R - 1)`, proves `C¹`
   regularity, `SL_N(𝓞 F₀)`-invariance, `0 ≤ χ_R ≤ 1`, and pointwise convergence `χ_R → 1`.
2. **Uniform `O(1/R)` Cartan-Frame Gradient Bound (`epsteinCutoff_fderiv_archHermAct_le`)**:
   combines `contDiffOn_epsteinZeta_and_grad` with the bounded derivative of
   `Real.smoothTransition` to prove `|dχ_R(q • I₀)[q V qᴴ]| ≤ (C_χ / R) * ‖V‖` uniformly in `q`.
3. **Compact Support on `C.fundDom` (`compact_support_epsteinCutoff_fundDom`)**: using
   `cusp_archMat_eq_diag_mul_ratMat`, `C.natClear`, `BalSiegel`, and `compact_slBox`, produces a
   compact set `K_R ⊆ ArchProd F₀ N` outside which both `χ_R` and `fderiv ℝ χ_R` vanish on
   `C.fundDom`.
-/

public noncomputable section

open Filter Function Matrix MeasureTheory Metric Module NumberField Set Topology
open PaperLib.Algebra.KTheory.BorelRegulator.CartanCoframe
open PaperLib.Algebra.KTheory.BorelRegulator.CongruenceVoronoiBridge
open PaperLib.Algebra.KTheory.BorelRegulator.EpsteinZeta
open PaperLib.Algebra.KTheory.BorelRegulator.PosDefPolar
open PaperLib.Algebra.KTheory.BorelRegulator.SiegelVoronoiFinite
open PaperLib.Algebra.KTheory.BorelRegulator.SymmetricConeForms
open PaperLib.Algebra.KTheory.GarlandSiegel.ArchimedeanProductSiegel
open PaperLib.Algebra.KTheory.GarlandSiegel.CongruenceRootLift
open PaperLib.Algebra.KTheory.GarlandSiegel.CongruenceSiegelDomain
open PaperLib.Algebra.KTheory.GarlandSiegel.ProjectiveHaarBox
open scoped BigOperators ContDiff ENNReal InnerProductSpace Matrix MatrixGroups
  Matrix.Norms.L2Operator NNReal NumberField
open scoped PaperLib.Algebra.KTheory.GarlandSiegel.ArchimedeanProductSiegel

attribute [local instance] Matrix.l2OpNormedAlgebraReal

namespace PaperLib.Algebra.KTheory.BorelRegulator.EpsteinExhaustion

/-! ### 1. Smooth `SL_N(𝓞 F₀)`-Invariant Cutoffs `epsteinCutoff R` -/

section EpsteinCutoff

variable {F₀ : Type} [Field F₀] [NumberField F₀] {N : ℕ}

/-- Smooth `SL_N(𝓞 F₀)`-invariant cutoff `χ_R(P) = 1 - smoothTransition (log (Ψ P) / R - 1)`
on `ArchHermSpace F₀ N` (`\label{def:br-ee-cutoff}`). -/
@[expose]
def epsteinCutoff (R : ℝ) (P : ArchHermSpace F₀ N) : ℝ :=
  1 - Real.smoothTransition (Real.log (epsteinZeta P) / R - 1)

/-- `epsteinCutoff R P ∈ [0, 1]` everywhere (`\label{lem:br-ee-basic}`). -/
theorem epsteinCutoff_mem_Icc (R : ℝ) (P : ArchHermSpace F₀ N) :
    0 ≤ epsteinCutoff R P ∧ epsteinCutoff R P ≤ 1 := by
  unfold epsteinCutoff
  exact ⟨sub_nonneg.mpr (Real.smoothTransition.le_one _),
    sub_le_self 1 (Real.smoothTransition.nonneg _)⟩

/-- `SL_N(𝓞 F₀)`-invariance of `epsteinCutoff R` (`\label{lem:br-ee-basic}`). -/
theorem epsteinCutoff_sl_inv (R : ℝ) (γ : Matrix.SpecialLinearGroup (Fin N) (𝓞 F₀))
    (P : ArchPosCone F₀ N) :
    epsteinCutoff R (archConeAct (archEmbed F₀ N γ) P).1 = epsteinCutoff R P.1 := by
  unfold epsteinCutoff; rw [epsteinZeta_sl_inv]

/-- `C¹` regularity of `epsteinCutoff R` on `archPosConeOpens F₀ N`
(`\label{lem:br-ee-basic}`). -/
theorem contDiffOn_epsteinCutoff (hN : 1 ≤ N) (R : ℝ) :
    ContDiffOn ℝ 1 (epsteinCutoff (F₀ := F₀) (N := N) R)
      (archPosConeOpens F₀ N : Set (ArchHermSpace F₀ N)) := by
  unfold epsteinCutoff
  have hlog : ContDiffOn ℝ 1 (fun x ↦ Real.log (epsteinZeta (F₀ := F₀) (N := N) x))
      (archPosConeOpens F₀ N : Set (ArchHermSpace F₀ N)) :=
    contDiffOn_epsteinZeta_and_grad.1.log fun x hx ↦ (epsteinZeta_pos hN ⟨x, hx⟩).ne'
  exact contDiffOn_const.sub ((Real.smoothTransition.contDiff (n := 1)).comp_contDiffOn
    ((hlog.div_const R).sub contDiffOn_const))

/-- Pointwise convergence `epsteinCutoff R P → 1` as `R → ∞` (`\label{lem:br-ee-basic}`). -/
theorem epsteinCutoff_tendsto_one (P : ArchPosCone F₀ N) :
    Tendsto (fun R : ℝ ↦ epsteinCutoff R P.1) atTop (𝓝 1) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop (max 1 (Real.log (epsteinZeta P.1)))] with R hR
  have hR_pos : 0 < R := lt_of_lt_of_le one_pos ((le_max_left _ _).trans hR)
  have hle : Real.log (epsteinZeta P.1) / R - 1 ≤ 0 := by
    rw [sub_nonpos, div_le_one hR_pos]; exact (le_max_right _ _).trans hR
  unfold epsteinCutoff
  rw [Real.smoothTransition.zero_of_nonpos hle, sub_zero]

end EpsteinCutoff

private lemma epsteinExp_pos_real (F₀ : Type) [Field F₀] [NumberField F₀] (N : ℕ) :
    (0 : ℝ) < (epsteinExp F₀ N : ℝ) :=
  Nat.cast_pos.mpr (Nat.succ_pos (N * Module.finrank ℚ F₀))

/-- Uniform `O(1/R)` Cartan-frame gradient bound for `epsteinCutoff R`
(`\label{thm:br-ee-grad}`). -/
theorem epsteinCutoff_fderiv_archHermAct_le (F₀ : Type) [Field F₀] [NumberField F₀]
    {N : ℕ} (hN : 1 ≤ N) :
    ∃ C_χ > 0, ∀ {R : ℝ}, 0 < R → ∀ (q : ArchProd F₀ N) (V : ArchHermSpace F₀ N),
      |fderiv ℝ (epsteinCutoff (F₀ := F₀) (N := N) R)
          (archConeAct q (archConeBasepoint F₀ N)).1 (archHermAct q V)| ≤
        (C_χ / R) * ‖V‖ := by
  have htr_c : Continuous (deriv Real.smoothTransition) :=
    (Real.smoothTransition.contDiff (n := 1)).continuous_deriv le_rfl
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Set.Icc (0 : ℝ) 1) htr_c.continuousOn
  let M : ℝ := max M₀ 0 + 1
  have hM_pos : 0 < M := by positivity
  have hderiv_bd : ∀ t : ℝ, |deriv Real.smoothTransition t| ≤ M := fun t ↦ by
    by_cases ht0 : t < 0
    · have h0 : deriv Real.smoothTransition t = 0 := by
        have hev : Real.smoothTransition =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) :=
          Filter.eventually_of_mem (Iio_mem_nhds ht0) fun y hy ↦
            Real.smoothTransition.zero_of_nonpos (le_of_lt hy)
        rw [hev.deriv_eq, deriv_const]
      rw [h0, abs_zero]; exact hM_pos.le
    · by_cases ht1 : 1 < t
      · have h0 : deriv Real.smoothTransition t = 0 := by
          have hev : Real.smoothTransition =ᶠ[𝓝 t] fun _ ↦ (1 : ℝ) :=
            Filter.eventually_of_mem (Ioi_mem_nhds ht1) fun y hy ↦
              Real.smoothTransition.one_of_one_le (le_of_lt hy)
          rw [hev.deriv_eq, deriv_const]
        rw [h0, abs_zero]; exact hM_pos.le
      · have hm : t ∈ Set.Icc (0 : ℝ) 1 := ⟨not_lt.mp ht0, not_lt.mp ht1⟩
        have h1 := hM₀ t hm; rw [Real.norm_eq_abs] at h1
        dsimp only [M]; linarith [le_max_left M₀ 0]
  let D : ℝ := (epsteinExp F₀ N : ℝ)
  have hD_pos : 0 < D := epsteinExp_pos_real F₀ N
  refine ⟨M * D, mul_pos hM_pos hD_pos, fun {R} hR q V ↦ ?_⟩
  let P := archConeAct q (archConeBasepoint F₀ N)
  have hΨ_pos : 0 < epsteinZeta P.1 := epsteinZeta_pos hN P
  have hΨ_diff : DifferentiableAt ℝ (epsteinZeta (F₀ := F₀) (N := N)) P.1 :=
    (contDiffOn_epsteinZeta_and_grad.1.contDiffAt
      ((archPosConeOpens F₀ N).isOpen.mem_nhds P.2)).differentiableAt one_ne_zero
  have hlog_fd : HasFDerivAt (fun x ↦ Real.log (epsteinZeta (F₀ := F₀) (N := N) x) / R - 1)
      ((R⁻¹ * (epsteinZeta P.1)⁻¹) • fderiv ℝ (epsteinZeta (F₀ := F₀) (N := N)) P.1) P.1 := by
    have h1 : HasFDerivAt (fun x ↦ Real.log (epsteinZeta (F₀ := F₀) (N := N) x))
        ((epsteinZeta P.1)⁻¹ • fderiv ℝ (epsteinZeta (F₀ := F₀) (N := N)) P.1) P.1 :=
      (Real.hasDerivAt_log hΨ_pos.ne').comp_hasFDerivAt P.1 hΨ_diff.hasFDerivAt
    have hfun : (fun x ↦ Real.log (epsteinZeta (F₀ := F₀) (N := N) x) / R - 1) =
        fun x ↦ R⁻¹ * Real.log (epsteinZeta (F₀ := F₀) (N := N) x) - 1 :=
      funext fun x ↦ by ring
    rw [hfun]
    have h2 := (h1.const_mul R⁻¹).sub_const 1
    refine h2.congr_fderiv ?_
    rw [smul_smul]
  have htr_d : HasDerivAt Real.smoothTransition
      (deriv Real.smoothTransition (Real.log (epsteinZeta P.1) / R - 1))
      (Real.log (epsteinZeta P.1) / R - 1) :=
    ((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero _).hasDerivAt
  have hcut_fd : HasFDerivAt (epsteinCutoff (F₀ := F₀) (N := N) R)
      (-(deriv Real.smoothTransition (Real.log (epsteinZeta P.1) / R - 1) •
        ((R⁻¹ * (epsteinZeta P.1)⁻¹) •
          fderiv ℝ (epsteinZeta (F₀ := F₀) (N := N)) P.1))) P.1 := by
    unfold epsteinCutoff
    exact ((hasFDerivAt_const (1 : ℝ) P.1).sub
      (htr_d.comp_hasFDerivAt P.1 hlog_fd)).congr_fderiv (zero_sub _)
  rw [hcut_fd.fderiv]
  simp only [neg_apply, _root_.smul_apply, smul_eq_mul, abs_neg,
    abs_mul, abs_of_pos (inv_pos.mpr hR), abs_of_pos (inv_pos.mpr hΨ_pos)]
  have hgr := contDiffOn_epsteinZeta_and_grad.2 q V
  calc |deriv Real.smoothTransition (Real.log (epsteinZeta P.1) / R - 1)| *
        (R⁻¹ * (epsteinZeta P.1)⁻¹ *
          |fderiv ℝ (epsteinZeta (F₀ := F₀) (N := N)) P.1 (archHermAct q V)|)
      ≤ M * (R⁻¹ * (epsteinZeta P.1)⁻¹ * (D * ‖V‖ * epsteinZeta P.1)) :=
          mul_le_mul (hderiv_bd _) (mul_le_mul_of_nonneg_left hgr (by positivity))
            (by positivity) hM_pos.le
    _ = (M * D / R) * ‖V‖ := by field_simp [hΨ_pos.ne', hR.ne']

/-! ### 2. Compact Support of `epsteinCutoff R` on `C.fundDom` -/

private theorem iwasawa_inv_e0_normSq {𝕜 : Type*} [RCLike 𝕜] {N : ℕ} (hN1 : 1 ≤ N)
    (g : Matrix.SpecialLinearGroup (Fin N) 𝕜) (u : GL (Fin N) 𝕜) (d : Fin N → ℝ)
    (k : GL (Fin N) 𝕜) (hu : u ∈ TauCeti.upperUnitriangularGroup (Fin N) 𝕜)
    (hd : ∀ i, 0 < d i) (hk : k ∈ unitarySubgroup (GL (Fin N) 𝕜))
    (hg : g.1 = (u : Matrix (Fin N) (Fin N) 𝕜) * Matrix.diagonal (fun i ↦ (d i : 𝕜)) *
      (k : Matrix (Fin N) (Fin N) 𝕜)) :
    ∑ i : Fin N, ‖(g⁻¹.1 *ᵥ Pi.single ⟨0, hN1⟩ (1 : 𝕜)) i‖ ^ 2 = (d ⟨0, hN1⟩)⁻¹ ^ 2 := by
  have hu_ut := TauCeti.UpperUnitriangularGroup.mem_iff.mp (inv_mem hu)
  let uInv : Matrix (Fin N) (Fin N) 𝕜 := ((u⁻¹ : GL (Fin N) 𝕜) : Matrix (Fin N) (Fin N) 𝕜)
  let kInv : Matrix (Fin N) (Fin N) 𝕜 := ((k⁻¹ : GL (Fin N) 𝕜) : Matrix (Fin N) (Fin N) 𝕜)
  have hg_inv : g⁻¹.1 = kInv * Matrix.diagonal (fun i ↦ ((d i)⁻¹ : 𝕜)) * uInv := by
    have hmul : (kInv * Matrix.diagonal (fun i ↦ ((d i)⁻¹ : 𝕜)) * uInv) * g.1 = 1 := by
      rw [hg]
      have hd1 : Matrix.diagonal (fun i : Fin N ↦ ((d i)⁻¹ : 𝕜)) *
          Matrix.diagonal (fun i : Fin N ↦ (d i : 𝕜)) = 1 := by
        rw [Matrix.diagonal_mul_diagonal]; ext i j
        by_cases hij : i = j
        · subst hij
          rw [Matrix.diagonal_apply_eq, Matrix.one_apply_eq,
            inv_mul_cancel₀ (RCLike.ofReal_ne_zero (K := 𝕜).mpr (hd i).ne')]
        · simp [hij]
      calc kInv * Matrix.diagonal (fun i ↦ ((d i)⁻¹ : 𝕜)) * uInv *
            ((u : Matrix (Fin N) (Fin N) 𝕜) * Matrix.diagonal (fun i ↦ (d i : 𝕜)) *
              (k : Matrix (Fin N) (Fin N) 𝕜))
          = kInv * (Matrix.diagonal (fun i ↦ ((d i)⁻¹ : 𝕜)) *
                ((uInv * (u : Matrix (Fin N) (Fin N) 𝕜)) *
                  Matrix.diagonal (fun i ↦ (d i : 𝕜)))) *
              (k : Matrix (Fin N) (Fin N) 𝕜) := by simp only [Matrix.mul_assoc]
        _ = kInv * (k : Matrix (Fin N) (Fin N) 𝕜) := by
              rw [show uInv * (u : Matrix (Fin N) (Fin N) 𝕜) = 1 from Units.inv_mul u,
                Matrix.one_mul, hd1, Matrix.mul_one]
        _ = 1 := Units.inv_mul k
    calc g⁻¹.1 = 1 * g⁻¹.1 := (Matrix.one_mul _).symm
      _ = ((kInv * Matrix.diagonal (fun i ↦ ((d i)⁻¹ : 𝕜)) * uInv) * g.1) * g⁻¹.1 := by rw [hmul]
      _ = kInv * Matrix.diagonal (fun i ↦ ((d i)⁻¹ : 𝕜)) * uInv := by
            rw [Matrix.mul_assoc, show g.1 * g⁻¹.1 = 1 from by
              change (g * g⁻¹).1 = 1; rw [mul_inv_cancel]; rfl, Matrix.mul_one]
  have hue0 : uInv *ᵥ Pi.single ⟨0, hN1⟩ (1 : 𝕜) = Pi.single ⟨0, hN1⟩ 1 := funext fun i ↦ by
    simp only [mulVec, dotProduct]
    rw [Finset.sum_eq_single ⟨0, hN1⟩]
    · rw [Pi.single_eq_same, mul_one]
      by_cases hi : i = ⟨0, hN1⟩
      · subst hi; rw [Pi.single_eq_same]; exact hu_ut.apply_diag _
      · rw [Pi.single_eq_of_ne hi]
        have hgt : (⟨0, hN1⟩ : Fin N) < i := by
          rcases Nat.eq_zero_or_pos i.1 with h0 | hp
          · exact absurd (Fin.ext h0) hi
          · exact hp
        exact hu_ut.isUpperTriangular hgt
    · intro j _ hj; rw [Pi.single_eq_of_ne hj, mul_zero]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  have hde0 : Matrix.diagonal (fun i ↦ ((d i)⁻¹ : 𝕜)) *ᵥ Pi.single ⟨0, hN1⟩ (1 : 𝕜) =
      ((d ⟨0, hN1⟩)⁻¹ : 𝕜) • Pi.single ⟨0, hN1⟩ 1 := funext fun i ↦ by
    rw [Matrix.mulVec_diagonal]; by_cases hi : i = ⟨0, hN1⟩
    · subst hi; simp
    · simp [Pi.single_eq_of_ne hi]
  rw [hg_inv, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hue0, hde0,
    Matrix.mulVec_smul]
  have hk_inv : kInv ∈ Matrix.unitaryGroup (Fin N) 𝕜 :=
    TauCeti.mem_unitarySubgroup_GL_iff_mem_unitaryGroup.mp (inv_mem hk)
  have hk_col : ∑ i : Fin N, ‖(kInv *ᵥ Pi.single ⟨0, hN1⟩ 1) i‖ ^ 2 = 1 := by
    have h1 := congrArg (fun M : Matrix (Fin N) (Fin N) 𝕜 ↦ RCLike.re (M ⟨0, hN1⟩ ⟨0, hN1⟩))
      (Matrix.mem_unitaryGroup_iff'.mp hk_inv)
    simp only [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
      Matrix.one_apply_eq, RCLike.one_re, map_sum] at h1
    rw [← h1]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hcol : (kInv *ᵥ Pi.single ⟨0, hN1⟩ 1) i = kInv i ⟨0, hN1⟩ := by
      simp only [mulVec, dotProduct]
      rw [Finset.sum_eq_single ⟨0, hN1⟩]
      · simp
      · intro j _ hj; rw [Pi.single_eq_of_ne hj, mul_zero]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    rw [hcol, RCLike.star_def, RCLike.conj_mul, ← RCLike.ofReal_pow, RCLike.ofReal_re]
  calc ∑ i : Fin N, ‖(((d ⟨0, hN1⟩)⁻¹ : 𝕜) • (kInv *ᵥ Pi.single ⟨0, hN1⟩ 1)) i‖ ^ 2
      = ((d ⟨0, hN1⟩)⁻¹) ^ 2 * ∑ i : Fin N, ‖(kInv *ᵥ Pi.single ⟨0, hN1⟩ 1) i‖ ^ 2 := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Pi.smul_apply, norm_smul, mul_pow, norm_inv, RCLike.norm_ofReal,
          abs_of_pos (hd ⟨0, hN1⟩)]
    _ = (d ⟨0, hN1⟩)⁻¹ ^ 2 := by rw [hk_col, mul_one]

private theorem iwasawa_entry_le {𝕜 : Type*} [RCLike 𝕜] {N : ℕ} (hN1 : 1 ≤ N)
    {M₀ B₀ M_top : ℝ} (hB₀_pos : 0 < B₀) (hMtop_pos : 0 < M_top) {t : Fin N → ℝ}
    (hti_le : ∀ i : Fin N, t i ≤ M_top) (g : Matrix.SpecialLinearGroup (Fin N) 𝕜)
    (u : GL (Fin N) 𝕜) (d : Fin N → ℝ) (k : GL (Fin N) 𝕜)
    (hu : u ∈ TauCeti.upperUnitriangularGroup (Fin N) 𝕜)
    (hupM : ∀ i j : Fin N, i < j → ‖(u : Matrix (Fin N) (Fin N) 𝕜) i j‖ ≤ M₀)
    (hd_pos : ∀ i, 0 < d i) (hdb : ∀ i, B₀⁻¹ * t i ≤ d i ∧ d i ≤ B₀ * t i)
    (hk : k ∈ unitarySubgroup (GL (Fin N) 𝕜))
    (hg : g.1 = (u : Matrix (Fin N) (Fin N) 𝕜) * Matrix.diagonal (fun i ↦ (d i : 𝕜)) *
      (k : Matrix (Fin N) (Fin N) 𝕜)) (i j : Fin N) :
    ‖g.1 i j‖ ≤ (N : ℝ) ^ 2 * max 1 M₀ * (B₀ * M_top) + 1 := by
  have hu_ut := TauCeti.UpperUnitriangularGroup.mem_iff.mp hu
  have hk_mat := Matrix.mem_unitaryGroup_iff'.mp
    (TauCeti.mem_unitarySubgroup_GL_iff_mem_unitaryGroup.mp hk)
  have hu_le : ∀ a b : Fin N, ‖(u : Matrix (Fin N) (Fin N) 𝕜) a b‖ ≤ max 1 M₀ := fun a b ↦ by
    rcases lt_trichotomy a b with hab | rfl | hba
    · exact (hupM a b hab).trans (le_max_right _ _)
    · rw [hu_ut.apply_diag a, norm_one]; exact le_max_left _ _
    · rw [hu_ut.isUpperTriangular hba, norm_zero]; exact zero_le_one.trans (le_max_left _ _)
  have hk_le : ∀ a b : Fin N, ‖(k : Matrix (Fin N) (Fin N) 𝕜) a b‖ ≤ 1 := fun a b ↦ by
    have hbb := congrArg (fun M : Matrix (Fin N) (Fin N) 𝕜 ↦ RCLike.re (M b b)) hk_mat
    simp only [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
      Matrix.one_apply_eq, RCLike.one_re, map_sum] at hbb
    have hterm : ∀ l : Fin N,
        RCLike.re (star ((k : Matrix (Fin N) (Fin N) 𝕜) l b) *
          (k : Matrix (Fin N) (Fin N) 𝕜) l b) = ‖(k : Matrix (Fin N) (Fin N) 𝕜) l b‖ ^ 2 :=
      fun l ↦ by rw [RCLike.star_def, RCLike.conj_mul, ← RCLike.ofReal_pow, RCLike.ofReal_re]
    simp_rw [hterm] at hbb
    have hsq : ‖(k : Matrix (Fin N) (Fin N) 𝕜) a b‖ ^ 2 ≤ 1 := by
      rw [← hbb]
      exact Finset.single_le_sum (f := fun l : Fin N ↦ ‖(k : Matrix (Fin N) (Fin N) 𝕜) l b‖ ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ a)
    nlinarith [norm_nonneg ((k : Matrix (Fin N) (Fin N) 𝕜) a b)]
  rw [hg, Matrix.mul_apply]
  calc ‖∑ l : Fin N, ((u : Matrix (Fin N) (Fin N) 𝕜) *
          Matrix.diagonal (fun m ↦ (d m : 𝕜))) i l * (k : Matrix (Fin N) (Fin N) 𝕜) l j‖
      ≤ ∑ l : Fin N, ‖((u : Matrix (Fin N) (Fin N) 𝕜) *
          Matrix.diagonal (fun m ↦ (d m : 𝕜))) i l‖ * ‖(k : Matrix (Fin N) (Fin N) 𝕜) l j‖ :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ ↦ by rw [norm_mul])
    _ ≤ ∑ _l : Fin N, (max 1 M₀ * (B₀ * M_top)) * 1 := by
        refine Finset.sum_le_sum fun l _ ↦ mul_le_mul ?_ (hk_le l j) (norm_nonneg _) (by positivity)
        rw [Matrix.mul_diagonal, norm_mul, RCLike.norm_ofReal, abs_of_pos (hd_pos l)]
        exact mul_le_mul (hu_le i l)
          ((hdb l).2.trans (mul_le_mul_of_nonneg_left (hti_le l) hB₀_pos.le))
          (hd_pos l).le (by positivity)
    _ = (N : ℝ) * (max 1 M₀ * (B₀ * M_top)) := by simp
    _ ≤ (N : ℝ) ^ 2 * max 1 M₀ * (B₀ * M_top) + 1 := by
        have hN_le : (N : ℝ) ≤ (N : ℝ) ^ 2 := by
          have : (1 : ℝ) ≤ N := by exact_mod_cast hN1
          nlinarith
        have hnn : 0 ≤ max 1 M₀ * (B₀ * M_top) := by positivity
        nlinarith

section EpsteinSupport

variable {F₀ : Type} [Field F₀] {N : ℕ}

private lemma realVec_apply_eq (w : RealPlace F₀) (v : Fin N → 𝓞 F₀) (j : Fin N) :
    realVec w v j = realFieldHom w (algebraMap (𝓞 F₀) F₀ (v j)) :=
  rfl

private lemma cpxVec_apply_eq (w : ComplexPlace F₀) (v : Fin N → 𝓞 F₀) (j : Fin N) :
    cpxVec w v j = cpxFieldHom w (algebraMap (𝓞 F₀) F₀ (v j)) :=
  rfl

variable [NumberField F₀]

/-- **Compact Support of `epsteinCutoff R` on `C.fundDom`**: for `2 ≤ N`, `C : CongCover F₀ N`,
and `R > 0`, there is a compact `K_R ⊆ ArchProd F₀ N` outside which both `epsteinCutoff R (q • I₀)`
and its Fréchet derivative vanish identically for all `q ∈ C.fundDom`
(`\label{thm:br-ee-compact}`). -/
theorem compact_support_epsteinCutoff_fundDom (hN : 2 ≤ N) (C : CongCover F₀ N)
    {R : ℝ} (hR : 0 < R) :
    ∃ K : Set (ArchProd F₀ N), IsCompact K ∧
      ∀ q ∈ C.fundDom, q ∉ K →
        epsteinCutoff R (archConeAct q (archConeBasepoint F₀ N)).1 = 0 ∧
        fderiv ℝ (epsteinCutoff (F₀ := F₀) (N := N) R)
          (archConeAct q (archConeBasepoint F₀ N)).1 = 0 := by
  classical
  have hN1 : 1 ≤ N := by omega
  have hB0_pos : 0 < C.balParam := lt_of_lt_of_le zero_lt_one C.oneLeBal
  let e₀ : Fin N → F₀ := Pi.single ⟨0, hN1⟩ 1
  have hcusp : ∀ a : Fin C.numCusps,
      ∃ K_a : Set (ArchProd F₀ N), IsCompact K_a ∧
        ∀ s ∈ BalSiegel F₀ N C.ratioParam C.unipParam C.balParam,
          epsteinZeta (archConeAct ((C.archMat a)⁻¹ * s) (archConeBasepoint F₀ N)).1 ≤
            Real.exp (3 * R) →
          (C.archMat a)⁻¹ * s ∈ K_a := fun a ↦ by
    obtain ⟨μR, μC, hμR, hμC⟩ := cusp_archMat_eq_diag_mul_ratMat hN C a
    let d_a : ℕ := C.natDenom a
    have hda_pos : 0 < d_a := C.natPos a
    choose v_a hv_a using fun i : Fin N ↦ (C.natClear a i ⟨0, hN1⟩).2
    let ratInv : Matrix (Fin N) (Fin N) F₀ :=
      (((C.ratMat a)⁻¹ : GL (Fin N) F₀) : Matrix (Fin N) (Fin N) F₀)
    have hva_ne : v_a ≠ 0 := fun h0 ↦ by
      have hcol0 : ratInv *ᵥ e₀ = 0 := funext fun i ↦ by
        have h1 : ratInv i ⟨0, hN1⟩ = 0 := by
          have h2 := hv_a i
          rw [h0, Pi.zero_apply, map_zero] at h2
          exact (mul_eq_zero.mp h2).resolve_left (Nat.cast_ne_zero.mpr hda_pos.ne')
        simp only [mulVec, dotProduct, e₀]
        rw [Finset.sum_eq_single ⟨0, hN1⟩]
        · rw [Pi.single_eq_same, mul_one]; exact h1
        · intro j _ hj; rw [Pi.single_eq_of_ne hj, mul_zero]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      have he0 : e₀ = 0 := by
        have h1 := congrArg ((C.ratMat a : Matrix (Fin N) (Fin N) F₀) *ᵥ ·) hcol0
        rw [Matrix.mulVec_mulVec, Matrix.mulVec_zero] at h1
        have hmul : (C.ratMat a : Matrix (Fin N) (Fin N) F₀) * ratInv = 1 :=
          Units.mul_inv (C.ratMat a)
        rwa [hmul, Matrix.one_mulVec] at h1
      have := congrFun he0 ⟨0, hN1⟩; simp [e₀] at this
    let C_a : ℝ := ((d_a : ℝ) ^ 2) * ((∑ w : RealPlace F₀, ‖(μR w ⟨0, hN1⟩ : ℝ)‖ ^ 2) +
      2 * ∑ w : ComplexPlace F₀, ‖(μC w ⟨0, hN1⟩ : ℂ)‖ ^ 2) * C.balParam ^ 2 + 1
    have hCa_pos : 0 < C_a := by
      have h1 : 0 ≤ ∑ w : RealPlace F₀, ‖(μR w ⟨0, hN1⟩ : ℝ)‖ ^ 2 :=
        Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      have h2 : 0 ≤ ∑ w : ComplexPlace F₀, ‖(μC w ⟨0, hN1⟩ : ℂ)‖ ^ 2 :=
        Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      positivity
    let T_hi : ℝ := max 1 (Real.sqrt (C_a * (Real.exp (3 * R)) ^ ((epsteinExp F₀ N : ℝ)⁻¹)))
    have hThi_pos : 0 < T_hi := lt_of_lt_of_le one_pos (le_max_left _ _)
    let M_top : ℝ := max 1 (T_hi * (min 1 C.ratioParam)⁻¹ ^ N)
    have hMtop_pos : 0 < M_top := lt_of_lt_of_le one_pos (le_max_left _ _)
    let R_s : ℝ := (N : ℝ) ^ 2 * max 1 C.unipParam * (C.balParam * M_top) + 1
    let Box : Set (ArchProd F₀ N) :=
      (Set.univ.pi fun _ : RealPlace F₀ ↦
          { g : Matrix.SpecialLinearGroup (Fin N) ℝ | ∀ i j : Fin N, ‖g.1 i j‖ ≤ R_s }) ×ˢ
      (Set.univ.pi fun _ : ComplexPlace F₀ ↦
          { g : Matrix.SpecialLinearGroup (Fin N) ℂ | ∀ i j : Fin N, ‖g.1 i j‖ ≤ R_s })
    have hBox_c : IsCompact Box :=
      (isCompact_univ_pi fun _ ↦ compact_slBox ℝ N R_s).prod
        (isCompact_univ_pi fun _ ↦ compact_slBox ℂ N R_s)
    refine ⟨(fun s ↦ (C.archMat a)⁻¹ * s) '' Box,
      hBox_c.image (continuous_const.mul continuous_id), fun s hs hΨ_le ↦ ?_⟩
    refine Set.mem_image_of_mem _ ?_
    obtain ⟨t, ht_pos, ht_rat, _, hsR, hsC⟩ := hs
    have hquad_le : epsteinQuadAmb v_a
          (archConeAct ((C.archMat a)⁻¹ * s) (archConeBasepoint F₀ N)).1 ≤
        C_a * (t ⟨0, hN1⟩)⁻¹ ^ 2 := by
      rw [epsteinQuadAmb_archConeAct_basepoint]
      have hvecR : ∀ w : RealPlace F₀,
          (((C.archMat a)⁻¹ * s).1 w)⁻¹.1 *ᵥ realVec w v_a =
            ((d_a : ℝ) * (μR w ⟨0, hN1⟩ : ℝ)) • ((s.1 w)⁻¹.1 *ᵥ Pi.single ⟨0, hN1⟩ 1) := fun w ↦ by
        have hinv_eq : (((C.archMat a)⁻¹ * s).1 w)⁻¹.1 =
            (s.1 w)⁻¹.1 * ((C.archMat a).1 w).1 := by
          have : (((C.archMat a)⁻¹ * s).1 w)⁻¹ = (s.1 w)⁻¹ * (C.archMat a).1 w := by
            change (((C.archMat a).1 w)⁻¹ * s.1 w)⁻¹ = _; rw [_root_.mul_inv_rev, inv_inv]
          rw [this]; rfl
        rw [hinv_eq, hμR w, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
        have hrat : (Matrix.GeneralLinearGroup.map (realFieldHom w) (C.ratMat a) :
              Matrix (Fin N) (Fin N) ℝ) *ᵥ realVec w v_a = (d_a : ℝ) • Pi.single ⟨0, hN1⟩ 1 := by
          have hrv : realVec w v_a = (d_a : ℝ) •
              (ratInv.map (realFieldHom w) *ᵥ Pi.single ⟨0, hN1⟩ 1) := funext fun j ↦ by
            simp only [realVec_apply_eq, ← hv_a j, map_mul, map_natCast, Pi.smul_apply, smul_eq_mul,
              mulVec, dotProduct, Matrix.map_apply]
            congr 1; rw [Finset.sum_eq_single ⟨0, hN1⟩]
            · rw [Pi.single_eq_same, mul_one]
            · intro k _ hk; rw [Pi.single_eq_of_ne hk, mul_zero]
            · intro hm; exact absurd (Finset.mem_univ _) hm
          rw [hrv, Matrix.mulVec_smul, Matrix.mulVec_mulVec]
          have hmul : (Matrix.GeneralLinearGroup.map (realFieldHom w) (C.ratMat a) :
                Matrix (Fin N) (Fin N) ℝ) * ratInv.map (realFieldHom w) = 1 := by
            have h1 : (C.ratMat a : Matrix (Fin N) (Fin N) F₀) * ratInv = 1 :=
              Units.mul_inv (C.ratMat a)
            have h2 := congrArg (Matrix.map · (realFieldHom w)) h1
            rw [Matrix.map_mul, Matrix.map_one _ (map_zero _) (map_one _)] at h2; exact h2
          rw [hmul, Matrix.one_mulVec]
        have hdiag : (Matrix.diagonal fun i ↦ (μR w i : ℝ)) *ᵥ Pi.single ⟨0, hN1⟩ (1 : ℝ) =
            (μR w ⟨0, hN1⟩ : ℝ) • Pi.single ⟨0, hN1⟩ 1 := funext fun i ↦ by
          rw [Matrix.mulVec_diagonal]
          by_cases hi : i = ⟨0, hN1⟩
          · subst hi; simp
          · simp [Pi.single_eq_of_ne hi]
        rw [hrat, Matrix.mulVec_smul, hdiag, Matrix.mulVec_smul, Matrix.mulVec_smul, smul_smul]
      have hvecC : ∀ w : ComplexPlace F₀,
          (((C.archMat a)⁻¹ * s).2 w)⁻¹.1 *ᵥ cpxVec w v_a =
            ((d_a : ℂ) * (μC w ⟨0, hN1⟩ : ℂ)) • ((s.2 w)⁻¹.1 *ᵥ Pi.single ⟨0, hN1⟩ 1) := fun w ↦ by
        have hinv_eq : (((C.archMat a)⁻¹ * s).2 w)⁻¹.1 =
            (s.2 w)⁻¹.1 * ((C.archMat a).2 w).1 := by
          have : (((C.archMat a)⁻¹ * s).2 w)⁻¹ = (s.2 w)⁻¹ * (C.archMat a).2 w := by
            change (((C.archMat a).2 w)⁻¹ * s.2 w)⁻¹ = _; rw [_root_.mul_inv_rev, inv_inv]
          rw [this]; rfl
        rw [hinv_eq, hμC w, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
        have hrat : (Matrix.GeneralLinearGroup.map (cpxFieldHom w) (C.ratMat a) :
              Matrix (Fin N) (Fin N) ℂ) *ᵥ cpxVec w v_a = (d_a : ℂ) • Pi.single ⟨0, hN1⟩ 1 := by
          have hrv : cpxVec w v_a = (d_a : ℂ) •
              (ratInv.map (cpxFieldHom w) *ᵥ Pi.single ⟨0, hN1⟩ 1) := funext fun j ↦ by
            simp only [cpxVec_apply_eq, ← hv_a j, map_mul, map_natCast, Pi.smul_apply, smul_eq_mul,
              mulVec, dotProduct, Matrix.map_apply]
            congr 1; rw [Finset.sum_eq_single ⟨0, hN1⟩]
            · rw [Pi.single_eq_same, mul_one]
            · intro k _ hk; rw [Pi.single_eq_of_ne hk, mul_zero]
            · intro hm; exact absurd (Finset.mem_univ _) hm
          rw [hrv, Matrix.mulVec_smul, Matrix.mulVec_mulVec]
          have hmul : (Matrix.GeneralLinearGroup.map (cpxFieldHom w) (C.ratMat a) :
                Matrix (Fin N) (Fin N) ℂ) * ratInv.map (cpxFieldHom w) = 1 := by
            have h1 : (C.ratMat a : Matrix (Fin N) (Fin N) F₀) * ratInv = 1 :=
              Units.mul_inv (C.ratMat a)
            have h2 := congrArg (Matrix.map · (cpxFieldHom w)) h1
            rw [Matrix.map_mul, Matrix.map_one _ (map_zero _) (map_one _)] at h2; exact h2
          rw [hmul, Matrix.one_mulVec]
        have hdiag : (Matrix.diagonal fun i ↦ (μC w i : ℂ)) *ᵥ Pi.single ⟨0, hN1⟩ (1 : ℂ) =
            (μC w ⟨0, hN1⟩ : ℂ) • Pi.single ⟨0, hN1⟩ 1 := funext fun i ↦ by
          rw [Matrix.mulVec_diagonal]
          by_cases hi : i = ⟨0, hN1⟩
          · subst hi; simp
          · simp [Pi.single_eq_of_ne hi]
        rw [hrat, Matrix.mulVec_smul, hdiag, Matrix.mulVec_smul, Matrix.mulVec_smul, smul_smul]
      have hR_sum : ∑ w : RealPlace F₀, ∑ i : Fin N,
            ‖((((C.archMat a)⁻¹ * s).1 w)⁻¹.1 *ᵥ realVec w v_a) i‖ ^ 2 ≤
          (d_a : ℝ) ^ 2 * (∑ w : RealPlace F₀, ‖(μR w ⟨0, hN1⟩ : ℝ)‖ ^ 2) *
            C.balParam ^ 2 * (t ⟨0, hN1⟩)⁻¹ ^ 2 := by
        rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_le_sum fun w _ ↦ ?_
        obtain ⟨u, d, k, hu, _, hd_pos, _, hdb, hk, hg⟩ := hsR w
        rw [hvecR w]
        have hpull : ∑ i : Fin N, ‖(((d_a : ℝ) * (μR w ⟨0, hN1⟩ : ℝ)) •
              ((s.1 w)⁻¹.1 *ᵥ Pi.single ⟨0, hN1⟩ 1)) i‖ ^ 2 =
            (d_a : ℝ) ^ 2 * ‖(μR w ⟨0, hN1⟩ : ℝ)‖ ^ 2 * (d ⟨0, hN1⟩)⁻¹ ^ 2 := by
          rw [← iwasawa_inv_e0_normSq hN1 (s.1 w) u d k hu hd_pos hk hg, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp only [Pi.smul_apply, norm_smul, norm_mul, Real.norm_natCast, mul_pow]
        rw [hpull]
        have hd_inv : (d ⟨0, hN1⟩)⁻¹ ≤ C.balParam * (t ⟨0, hN1⟩)⁻¹ := by
          have h1 : (C.balParam⁻¹ * t ⟨0, hN1⟩)⁻¹ ≥ (d ⟨0, hN1⟩)⁻¹ :=
            inv_anti₀ (mul_pos (inv_pos.mpr hB0_pos) (ht_pos _)) (hdb ⟨0, hN1⟩).1
          rwa [mul_inv, inv_inv] at h1
        have hsq := pow_le_pow_left₀ (inv_nonneg.mpr (hd_pos _).le) hd_inv 2
        rw [mul_pow] at hsq
        calc (d_a : ℝ) ^ 2 * ‖(μR w ⟨0, hN1⟩ : ℝ)‖ ^ 2 * (d ⟨0, hN1⟩)⁻¹ ^ 2
            ≤ (d_a : ℝ) ^ 2 * ‖(μR w ⟨0, hN1⟩ : ℝ)‖ ^ 2 *
                (C.balParam ^ 2 * (t ⟨0, hN1⟩)⁻¹ ^ 2) :=
              mul_le_mul_of_nonneg_left hsq (by positivity)
          _ = (d_a : ℝ) ^ 2 * ‖(μR w ⟨0, hN1⟩ : ℝ)‖ ^ 2 *
                C.balParam ^ 2 * (t ⟨0, hN1⟩)⁻¹ ^ 2 := by ring
      have hC_sum : ∑ w : ComplexPlace F₀, ∑ i : Fin N,
            ‖((((C.archMat a)⁻¹ * s).2 w)⁻¹.1 *ᵥ cpxVec w v_a) i‖ ^ 2 ≤
          (d_a : ℝ) ^ 2 * (∑ w : ComplexPlace F₀, ‖(μC w ⟨0, hN1⟩ : ℂ)‖ ^ 2) *
            C.balParam ^ 2 * (t ⟨0, hN1⟩)⁻¹ ^ 2 := by
        rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_le_sum fun w _ ↦ ?_
        obtain ⟨u, d, k, hu, _, hd_pos, _, hdb, hk, hg⟩ := hsC w
        rw [hvecC w]
        have hpull : ∑ i : Fin N, ‖(((d_a : ℂ) * (μC w ⟨0, hN1⟩ : ℂ)) •
              ((s.2 w)⁻¹.1 *ᵥ Pi.single ⟨0, hN1⟩ 1)) i‖ ^ 2 =
            (d_a : ℝ) ^ 2 * ‖(μC w ⟨0, hN1⟩ : ℂ)‖ ^ 2 * (d ⟨0, hN1⟩)⁻¹ ^ 2 := by
          rw [← iwasawa_inv_e0_normSq hN1 (s.2 w) u d k hu hd_pos hk hg, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp only [Pi.smul_apply, norm_smul, norm_mul, Complex.norm_natCast, mul_pow]
        rw [hpull]
        have hd_inv : (d ⟨0, hN1⟩)⁻¹ ≤ C.balParam * (t ⟨0, hN1⟩)⁻¹ := by
          have h1 : (C.balParam⁻¹ * t ⟨0, hN1⟩)⁻¹ ≥ (d ⟨0, hN1⟩)⁻¹ :=
            inv_anti₀ (mul_pos (inv_pos.mpr hB0_pos) (ht_pos _)) (hdb ⟨0, hN1⟩).1
          rwa [mul_inv, inv_inv] at h1
        have hsq := pow_le_pow_left₀ (inv_nonneg.mpr (hd_pos _).le) hd_inv 2
        rw [mul_pow] at hsq
        calc (d_a : ℝ) ^ 2 * ‖(μC w ⟨0, hN1⟩ : ℂ)‖ ^ 2 * (d ⟨0, hN1⟩)⁻¹ ^ 2
            ≤ (d_a : ℝ) ^ 2 * ‖(μC w ⟨0, hN1⟩ : ℂ)‖ ^ 2 *
                (C.balParam ^ 2 * (t ⟨0, hN1⟩)⁻¹ ^ 2) :=
              mul_le_mul_of_nonneg_left hsq (by positivity)
          _ = (d_a : ℝ) ^ 2 * ‖(μC w ⟨0, hN1⟩ : ℂ)‖ ^ 2 *
                C.balParam ^ 2 * (t ⟨0, hN1⟩)⁻¹ ^ 2 := by ring
      calc _ ≤ (d_a : ℝ) ^ 2 * (∑ w : RealPlace F₀, ‖(μR w ⟨0, hN1⟩ : ℝ)‖ ^ 2) *
              C.balParam ^ 2 * (t ⟨0, hN1⟩)⁻¹ ^ 2 +
            2 * ((d_a : ℝ) ^ 2 * (∑ w : ComplexPlace F₀, ‖(μC w ⟨0, hN1⟩ : ℂ)‖ ^ 2) *
              C.balParam ^ 2 * (t ⟨0, hN1⟩)⁻¹ ^ 2) :=
            add_le_add hR_sum (mul_le_mul_of_nonneg_left hC_sum (by norm_num))
        _ ≤ C_a * (t ⟨0, hN1⟩)⁻¹ ^ 2 := by
            have hnn : 0 ≤ (t ⟨0, hN1⟩)⁻¹ ^ 2 := sq_nonneg _
            dsimp only [C_a]; nlinarith
    have ht0_le : t ⟨0, hN1⟩ ≤ T_hi := by
      let Pq := archConeAct ((C.archMat a)⁻¹ * s) (archConeBasepoint F₀ N)
      have hterm_le : (epsteinQuadAmb v_a Pq.1) ^ (-(epsteinExp F₀ N : ℝ)) ≤ Real.exp (3 * R) :=
        ((epsteinZeta_summable Pq).le_tsum ⟨v_a, hva_ne⟩ fun v _ ↦
          Real.rpow_nonneg (epsteinQuadAmb_pos v.2 Pq).le _).trans hΨ_le
      have hD_pos : (0 : ℝ) < (epsteinExp F₀ N : ℝ) := epsteinExp_pos_real F₀ N
      have hq_pos : 0 < epsteinQuadAmb v_a Pq.1 := epsteinQuadAmb_pos hva_ne Pq
      have hq_inv : (Real.exp (3 * R)) ^ (-(epsteinExp F₀ N : ℝ)⁻¹) ≤ epsteinQuadAmb v_a Pq.1 := by
        have h1 := Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hq_pos _) hterm_le
          (neg_nonpos.mpr (inv_nonneg.mpr hD_pos.le))
        rw [← Real.rpow_mul hq_pos.le, neg_mul_neg, mul_inv_cancel₀ hD_pos.ne',
          Real.rpow_one] at h1
        exact h1
      have hsq_le : (t ⟨0, hN1⟩) ^ 2 ≤ C_a * (Real.exp (3 * R)) ^ ((epsteinExp F₀ N : ℝ)⁻¹) := by
        have hcomb := hq_inv.trans hquad_le
        have hexp_pos : 0 < (Real.exp (3 * R)) ^ ((epsteinExp F₀ N : ℝ)⁻¹) :=
          Real.rpow_pos_of_pos (Real.exp_pos _) _
        have h1 := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hcomb (sq_nonneg (t ⟨0, hN1⟩))) hexp_pos.le
        rw [inv_pow, mul_assoc, inv_mul_cancel₀ (pow_ne_zero 2 (ht_pos _).ne'), mul_one,
          ← mul_assoc, Real.rpow_neg (Real.exp_pos _).le, mul_inv_cancel₀ hexp_pos.ne',
          one_mul] at h1
        exact h1.trans_eq (mul_comm _ _)
      exact ((Real.le_sqrt (ht_pos _).le (by positivity)).mpr hsq_le).trans (le_max_right _ _)
    have hti_le : ∀ i : Fin N, t i ≤ M_top := fun i ↦ by
      have hstep : ∀ k : ℕ, (hk : k < N) → t ⟨k, hk⟩ ≤ T_hi * (min 1 C.ratioParam)⁻¹ ^ k :=
        fun k ↦ by
          induction k with
          | zero => intro _; simpa using ht0_le
          | succ k ih =>
              intro hk
              have hk' : k < N := Nat.lt_of_succ_lt hk
              have hrat := ht_rat k hk
              have hmin_pos : 0 < min 1 C.ratioParam := lt_min one_pos C.posRatio
              have hmin_le : min 1 C.ratioParam * t ⟨k + 1, hk⟩ ≤ t ⟨k, hk'⟩ :=
                (mul_le_mul_of_nonneg_right (min_le_right _ _) (ht_pos _).le).trans hrat
              have hdiv : t ⟨k + 1, hk⟩ ≤ (min 1 C.ratioParam)⁻¹ * t ⟨k, hk'⟩ := by
                have := mul_le_mul_of_nonneg_left hmin_le (inv_nonneg.mpr hmin_pos.le)
                rwa [← mul_assoc, inv_mul_cancel₀ hmin_pos.ne', one_mul] at this
              calc t ⟨k + 1, hk⟩ ≤ (min 1 C.ratioParam)⁻¹ * (T_hi * (min 1 C.ratioParam)⁻¹ ^ k) :=
                    hdiv.trans (mul_le_mul_of_nonneg_left (ih hk') (inv_nonneg.mpr hmin_pos.le))
                _ = T_hi * (min 1 C.ratioParam)⁻¹ ^ (k + 1) := by rw [pow_succ']; ring
      have h1 : (1 : ℝ) ≤ (min 1 C.ratioParam)⁻¹ :=
        one_le_inv₀ (lt_min one_pos C.posRatio) |>.mpr (min_le_left _ _)
      calc t i ≤ T_hi * (min 1 C.ratioParam)⁻¹ ^ i.1 := hstep i.1 i.2
        _ ≤ T_hi * (min 1 C.ratioParam)⁻¹ ^ N :=
              mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1 i.2.le) hThi_pos.le
        _ ≤ M_top := le_max_right _ _
    refine ⟨fun w _ ↦ ?_, fun w _ ↦ ?_⟩
    · obtain ⟨u, d, k, hu, hupM, hd_pos, _, hdb, hk, hg⟩ := hsR w
      exact iwasawa_entry_le hN1 hB0_pos hMtop_pos hti_le (s.1 w) u d k hu hupM hd_pos hdb hk hg
    · obtain ⟨u, d, k, hu, hupM, hd_pos, _, hdb, hk, hg⟩ := hsC w
      exact iwasawa_entry_le hN1 hB0_pos hMtop_pos hti_le (s.2 w) u d k hu hupM hd_pos hdb hk hg
  choose K_a hKa_c hKa_sub using hcusp
  refine ⟨⋃ a : Fin C.numCusps, K_a a, isCompact_iUnion hKa_c, fun q hq hqK ↦ ?_⟩
  have hgt : Real.exp (3 * R) < epsteinZeta (archConeAct q (archConeBasepoint F₀ N)).1 := by
    by_contra hle; push Not at hle
    let a := C.cuspIdx q
    let s := C.archMat a * q
    have hs : s ∈ BalSiegel F₀ N C.ratioParam C.unipParam C.balParam := C.fundSiegel q hq
    have hq_eq : (C.archMat a)⁻¹ * s = q := inv_mul_cancel_left (C.archMat a) q
    rw [← hq_eq] at hle
    exact hqK (Set.mem_iUnion.mpr ⟨a, hq_eq ▸ hKa_sub a s hs hle⟩)
  have hlog_gt : 3 * R < Real.log (epsteinZeta (archConeAct q (archConeBasepoint F₀ N)).1) := by
    rw [← Real.log_exp (3 * R)]
    exact Real.log_lt_log (Real.exp_pos _) hgt
  have hU_open : IsOpen { x : ArchHermSpace F₀ N | x ∈ archPosConeOpens F₀ N ∧
      2 * R < Real.log (epsteinZeta x) } := by
    have hcont_log : ContinuousOn (fun x ↦ Real.log (epsteinZeta (F₀ := F₀) (N := N) x))
        (archPosConeOpens F₀ N : Set (ArchHermSpace F₀ N)) :=
      (contDiffOn_epsteinZeta_and_grad.1.continuousOn).log fun x hx ↦
        (epsteinZeta_pos hN1 ⟨x, hx⟩).ne'
    exact hcont_log.isOpen_inter_preimage (archPosConeOpens F₀ N).isOpen isOpen_Ioi
  have hqU : (archConeAct q (archConeBasepoint F₀ N)).1 ∈
      { x : ArchHermSpace F₀ N | x ∈ archPosConeOpens F₀ N ∧ 2 * R < Real.log (epsteinZeta x) } :=
    ⟨(archConeAct q (archConeBasepoint F₀ N)).2, by linarith⟩
  have hvan_on : ∀ x ∈ { x : ArchHermSpace F₀ N | x ∈ archPosConeOpens F₀ N ∧
      2 * R < Real.log (epsteinZeta x) }, epsteinCutoff R x = 0 := fun x hx ↦ by
    unfold epsteinCutoff
    have hge1 : 1 ≤ Real.log (epsteinZeta x) / R - 1 := by
      rw [le_sub_iff_add_le, one_add_one_eq_two, le_div_iff₀ hR]; linarith [hx.2]
    rw [Real.smoothTransition.one_of_one_le hge1, sub_self]
  refine ⟨hvan_on _ hqU, ?_⟩
  have hev : epsteinCutoff (F₀ := F₀) (N := N) R =ᶠ[𝓝 (archConeAct q (archConeBasepoint F₀ N)).1]
      fun _ ↦ (0 : ℝ) :=
    Filter.eventually_of_mem (hU_open.mem_nhds hqU) hvan_on
  rw [hev.fderiv_eq]; exact fderiv_const_apply 0

end EpsteinSupport

/-! ### 3. Ground Realization over `ℚ` at Rank `12` -/

/-- Ground witness over `ℚ` at rank `12` exercising `epsteinCutoff_mem_Icc` and
`epsteinCutoff_tendsto_one` (`\label{prop:br-ee-ground}`). -/
theorem ground_epstein_exhaustion :
    0 ≤ epsteinCutoff 1 (archConeBasepoint ℚ 12).1 ∧
      epsteinCutoff 1 (archConeBasepoint ℚ 12).1 ≤ 1 ∧
      Tendsto (fun R : ℝ ↦ epsteinCutoff R (archConeBasepoint ℚ 12).1) atTop (𝓝 1) :=
  ⟨(epsteinCutoff_mem_Icc 1 (archConeBasepoint ℚ 12).1).1,
   (epsteinCutoff_mem_Icc 1 (archConeBasepoint ℚ 12).1).2,
   epsteinCutoff_tendsto_one (archConeBasepoint ℚ 12)⟩

end PaperLib.Algebra.KTheory.BorelRegulator.EpsteinExhaustion

end
