/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.LinearAlgebra.Trace
public import PaperLib.AlgebraicGeometry.Arithmetic.HermitianLatticeDegree.BostFrameSlope
public import PaperLib.AlgebraicGeometry.Arithmetic.HermitianLatticeDegree.BostMorphismSlope
public import PaperLib.AlgebraicGeometry.Arithmetic.HermitianLatticeDegree.SlopeFiltration
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
/-!
# Harder–Narasimhan Slope Horizons, Gram Whitening, and Exposed Frame Corank Bounds

Harder–Narasimhan slope horizons and cutoff subspaces, Bost–Arakelov frame slope-loss functional,
spectral Gram-matrix whitening with Horn–Johnson stability, orthogonal-complement energy
concentration, and exposed Hilbert–Schmidt near-Parseval and whitened frame corank bounds under
standard Lean axioms.

## References
* J.-B. Bost, *Sém. Bourbaki* 795, Astérisque **237** (1996); *Publ. Math. IHÉS* **93** (2001).
* D. R. Grayson, *Comment. Math. Helv.* **59** (1984); U. Stuhler, *Arch. Math.* **27** (1976).
* R. A. Horn and C. R. Johnson, *Matrix Analysis*, 2nd ed., Cambridge Univ. Press, 2013.
-/
noncomputable section
public section

open Finset LinearMap Module NumberField Real
open Module.Finite (of_isFullLattice)
open FiniteDimensional (completeSpace)
open Submodule (IsArakelovDegree HarderNarasimhanFiltration harderNarasimhanFiltration
  arakelovSlope_le_maximalArakelovSlope maximalArakelovSlope quotientArakelovDegree
  quotientArakelovSlope quotientArakelovSlope_def finrank_le finrank_add_finrank_orthogonal
  finrank_sup_add_finrank_inf_eq top_orthogonal_eq_bot mem_bot)
open scoped RealInnerProductSpace InnerProductSpace
namespace PaperLib.AlgebraicGeometry.Hermitian
open HermitianLattice (muMax_def normMuMax_def normMuMin_def)
/-! ### Section 1: Harder–Narasimhan Slope Filtration Horizons and Loss Function -/
/-- Positive slope excess $(u - H_{\mathrm{hor}})_+ = \max(0, u - H_{\mathrm{hor}})$. -/
@[expose] def slopeHorizonSpread (u H_hor : ℝ) : ℝ := max 0 (u - H_hor)

/-- Defining equation of `slopeHorizonSpread`. -/
theorem slopeHorizonSpread_def (u H_hor : ℝ) : slopeHorizonSpread u H_hor = max 0 (u - H_hor) := rfl

/-- Nonnegativity of `slopeHorizonSpread`. -/
theorem slopeHorizonSpread_nonneg (u H_hor : ℝ) : 0 ≤ slopeHorizonSpread u H_hor := le_max_left _ _

/-- `slopeHorizonSpread u H_hor = 0` iff `u ≤ H_hor`. -/
theorem slopeHorizonSpread_eq_zero_iff (u H_hor : ℝ) :
    slopeHorizonSpread u H_hor = 0 ↔ u ≤ H_hor := by
  rw [slopeHorizonSpread, max_eq_left_iff]; exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Monotonicity of `slopeHorizonSpread` (increasing in `u`, decreasing in `H_hor`). -/
theorem slopeHorizonSpread_mono {u₁ u₂ H₁ H₂ : ℝ} (hu : u₁ ≤ u₂) (hH : H₂ ≤ H₁) :
    slopeHorizonSpread u₁ H₁ ≤ slopeHorizonSpread u₂ H₂ := max_le_max le_rfl (by linarith)

/-- Explicit Bost–Arakelov frame slope-loss functional $\mathcal{L}(u, H, \delta, \eta, e)$. -/
@[expose] def frameSlopeLoss (u H δ η e : ℝ) : ℝ :=
  (1 - δ)⁻¹ * (4 * u * log (1 + H / u) + (η + 4 * sqrt e) * H)

/-- Defining equation of `frameSlopeLoss`. -/
theorem frameSlopeLoss_def (u H δ η e : ℝ) :
    frameSlopeLoss u H δ η e = (1 - δ)⁻¹ * (4 * u * log (1 + H / u) + (η + 4 * sqrt e) * H) := rfl

private lemma mul_log_nn {u H : ℝ} (hu : 0 ≤ u) (hH : 0 ≤ H) : 0 ≤ u * log (1 + H / u) :=
  mul_nonneg hu (log_nonneg (by linarith [div_nonneg hH hu]))

private lemma mul_log_mono_l {u₁ u₂ H : ℝ} (hu₁ : 0 ≤ u₁) (hu : u₁ ≤ u₂) (hH : 0 ≤ H) :
    u₁ * log (1 + H / u₁) ≤ u₂ * log (1 + H / u₂) := by
  rcases hu₁.eq_or_lt with rfl | hp
  · simpa using mul_log_nn hu hH
  · have hd : ∀ t ∈ Set.Ioi (0 : ℝ), HasDerivAt (fun x : ℝ ↦ x * log (1 + H / x))
        (log (1 + H / t) - H / (t + H)) t := fun t (ht : 0 < t) ↦ (show 1 * log (1 + H / t) +
        t * ((-H / t ^ 2) / (1 + H / t)) = log (1 + H / t) - H / (t + H) by
          field_simp [ht.ne', show t + H ≠ 0 by linarith]; ring) ▸ (hasDerivAt_id t).mul
        ((show HasDerivAt (fun x : ℝ ↦ 1 + H / x) (-H / t ^ 2) t by simpa [div_eq_mul_inv,
          neg_div] using ((hasDerivAt_inv ht.ne').const_mul H).const_add 1).log
          (by linarith [div_nonneg hH ht.le]))
    refine monotoneOn_of_deriv_nonneg (convex_Ioi 0) (fun t ht ↦ (hd t ht).continuousAt
      |>.continuousWithinAt) (fun t ht ↦ (hd t (by rwa [interior_Ioi] at ht)).differentiableAt
      |>.differentiableWithinAt) (fun t ht ↦ by
        rw [interior_Ioi] at ht; rw [(hd t ht).deriv]; have ht0 : 0 < t := ht
        have hlog := log_le_sub_one_of_pos (inv_pos.mpr (by linarith [div_nonneg hH ht0.le] :
          0 < 1 + H / t)); rw [log_inv] at hlog
        linarith [show 1 - (1 + H / t)⁻¹ = H / (t + H) by
          field_simp [ht0.ne', show t + H ≠ 0 by linarith]; ring]) hp (hp.trans_le hu) hu

/-- Nonnegativity of `frameSlopeLoss`. -/
theorem frameSlopeLoss_nonneg {u H δ η e : ℝ} (hu : 0 ≤ u) (hH : 0 ≤ H) (hδ1 : δ < 1)
    (hη : 0 ≤ η) : 0 ≤ frameSlopeLoss u H δ η e := by
  rw [frameSlopeLoss, mul_assoc 4]; exact mul_nonneg (inv_nonneg.mpr (by linarith)) (add_nonneg
    (mul_nonneg (by norm_num) (mul_log_nn hu hH)) (mul_nonneg (by linarith [sqrt_nonneg e]) hH))

/-- Zero-spread (`u = 0`) simplification of `frameSlopeLoss`. -/
@[simp] theorem frameSlopeLoss_zero_spread (H δ η e : ℝ) :
    frameSlopeLoss 0 H δ η e = (1 - δ)⁻¹ * ((η + 4 * sqrt e) * H) := by simp [frameSlopeLoss]

/-- Zero-defect (`δ = η = e = 0`) simplification of `frameSlopeLoss`. -/
@[simp] theorem frameSlopeLoss_zero_defects (u H : ℝ) :
    frameSlopeLoss u H 0 0 0 = 4 * u * log (1 + H / u) := by simp [frameSlopeLoss]

/-- Exact orthonormal zero-spread limiting case (`u = δ = η = e = 0`). -/
theorem frameSlopeLoss_exact_orthonormal (H : ℝ) : frameSlopeLoss 0 H 0 0 0 = 0 := by
  simp [frameSlopeLoss]

/-- Joint monotonicity of `frameSlopeLoss` in `(u, H, δ, η, e)`. -/
theorem frameSlopeLoss_mono {u₁ u₂ H₁ H₂ δ₁ δ₂ η₁ η₂ e₁ e₂ : ℝ} (hu₁ : 0 ≤ u₁) (hu : u₁ ≤ u₂)
    (hH₁ : 0 ≤ H₁) (hH : H₁ ≤ H₂) (hδ : δ₁ ≤ δ₂) (hδ₂ : δ₂ < 1) (hη₁ : 0 ≤ η₁) (hη : η₁ ≤ η₂)
    (he : e₁ ≤ e₂) : frameSlopeLoss u₁ H₁ δ₁ η₁ e₁ ≤ frameSlopeLoss u₂ H₂ δ₂ η₂ e₂ := by
  rw [frameSlopeLoss, frameSlopeLoss, mul_assoc 4, mul_assoc 4]
  have hr : u₂ * log (1 + H₁ / u₂) ≤ u₂ * log (1 + H₂ / u₂) := (hu₁.trans hu).eq_or_lt.elim
    (fun h0 ↦ by rw [← h0]; simp) fun hp ↦ mul_le_mul_of_nonneg_left (log_le_log (by
      linarith [div_nonneg hH₁ hp.le]) (by linarith [div_le_div_of_nonneg_right hH hp.le])) hp.le
  exact mul_le_mul (inv_anti₀ (by linarith) (by linarith)) (add_le_add (mul_le_mul_of_nonneg_left
    ((mul_log_mono_l hu₁ hu hH₁).trans hr) (by norm_num)) (mul_le_mul (add_le_add hη
    (mul_le_mul_of_nonneg_left (sqrt_le_sqrt he) (by norm_num))) hH hH₁
    (by linarith [sqrt_nonneg e₂]))) (add_nonneg (mul_nonneg (by norm_num) (mul_log_nn hu₁ hH₁))
    (mul_nonneg (by linarith [sqrt_nonneg e₁]) hH₁)) (inv_nonneg.mpr (by linarith))
section AbstractHorizonSubspaces
variable {K W : Type*} [DivisionRing K] [AddCommGroup W] [Module K W] [FiniteDimensional K W]
  (deg : Submodule K W → ℝ) [IsArakelovDegree deg]
/-- Canonical target slope horizon $\max(0, s - \mu_{\min}(\mathrm{deg}))$. -/
@[expose] def canonicalSlopeHorizon (s : ℝ) : ℝ := max 0 (s - minimalArakelovSlope deg)

/-- Canonical Harder–Narasimhan cutoff subspace at absolute slope threshold `t`. -/
@[expose] def hnCutoffSubspace (t : ℝ) : Submodule K W := hnSlopeSubspace deg 0 (-t)

/-- Antitonicity of `hnCutoffSubspace` in the threshold `t`. -/
theorem hnCutoffSubspace_antitone : Antitone (hnCutoffSubspace deg) :=
  fun _ _ ht ↦ hnSlopeSubspace_mono deg 0 (neg_le_neg ht)

/-- Exact corank identity for `hnCutoffSubspace deg t`. -/
theorem finrank_sub_hnCutoffSubspace_eq (t : ℝ) : (finrank K W : ℝ) -
    (finrank K (hnCutoffSubspace deg t) : ℝ) = ∑ i : Fin (harderNarasimhanFiltration deg).length,
      if (harderNarasimhanFiltration deg).slope i < t then
        ((finrank K ((harderNarasimhanFiltration deg).step i.succ) : ℝ) -
          (finrank K ((harderNarasimhanFiltration deg).step i.castSucc) : ℝ)) else 0 := by
  rw [hnCutoffSubspace]
  simpa only [zero_sub, neg_neg] using finrank_sub_hnSlopeSubspace_eq deg 0 (-t)

/-- Every nonzero quotient of `W ⧸ hnCutoffSubspace deg t` has slope strictly less than `t`. -/
theorem maximalArakelovSlope_quotient_hnCutoffSubspace_lt {t : ℝ} (h : hnCutoffSubspace deg t < ⊤) :
    maximalArakelovSlope (quotientArakelovDegree deg (hnCutoffSubspace deg t)) ⊤ < t := by
  rw [hnCutoffSubspace] at h ⊢
  simpa only [zero_sub, neg_neg] using maximalArakelovSlope_quotient_hnSlopeSubspace_lt deg 0 (-t) h

/-- Universal maximality of `hnCutoffSubspace` for subspaces with all quotient slopes $\ge t$. -/
theorem le_hnCutoffSubspace_of_quotientSlope_ge {U : Submodule K W} {t : ℝ}
    (hU : ∀ S : Submodule K W, S < U → t ≤ quotientArakelovSlope deg S U) :
    U ≤ hnCutoffSubspace deg t := by
  let M := hnCutoffSubspace deg t; by_contra hnot
  have hM : M < U ⊔ M := lt_of_le_of_ne le_sup_right fun h ↦ hnot (le_sup_left.trans h.symm.le)
  have hUM : U ⊓ M < U := lt_of_le_of_ne inf_le_left fun h ↦ hnot (h.symm.le.trans inf_le_right)
  have hnat : (finrank K (U ⊔ M : Submodule K W) : ℝ) + (finrank K (U ⊓ M : Submodule K W) : ℝ) =
      (finrank K U : ℝ) + (finrank K M : ℝ) := by exact_mod_cast finrank_sup_add_finrank_inf_eq U M
  have hq : quotientArakelovSlope deg (U ⊓ M) U ≤ quotientArakelovSlope deg M (U ⊔ M) := by
    rw [quotientArakelovSlope_def, quotientArakelovSlope_def, show (finrank K U : ℝ) -
      (finrank K (U ⊓ M : Submodule K W) : ℝ) = (finrank K (U ⊔ M : Submodule K W) : ℝ) -
      (finrank K M : ℝ) by linarith]
    exact div_le_div_of_nonneg_right (by linarith [IsArakelovDegree.supermodular (d := deg) U M])
      (sub_nonneg.mpr (Nat.cast_le.mpr (Submodule.finrank_mono hM.le)))
  have hQ : (U ⊔ M).map M.mkQ ≠ ⊥ := fun hb ↦ hM.ne (le_antisymm hM.le fun x hx ↦
    (Submodule.Quotient.mk_eq_zero M).mp ((mem_bot K).mp (hb ▸ Submodule.mem_map_of_mem hx)))
  linarith [hU (U ⊓ M) hUM, Submodule.arakelovSlope_quotientArakelovDegree_map deg hM,
    maximalArakelovSlope_quotient_hnCutoffSubspace_lt deg (lt_of_lt_of_le hM le_top),
    arakelovSlope_le_maximalArakelovSlope (d := quotientArakelovDegree deg M) hQ le_top]

/-- When `t` is bounded above by every Harder–Narasimhan slope, `hnCutoffSubspace deg t = ⊤`. -/
theorem hnCutoffSubspace_eq_top_of_forall_le_slope {t : ℝ} (ht : ∀ i :
    Fin (harderNarasimhanFiltration deg).length, t ≤ (harderNarasimhanFiltration deg).slope i) :
    hnCutoffSubspace deg t = ⊤ := by
  have hcor := finrank_sub_hnCutoffSubspace_eq deg t
  rw [sum_eq_zero fun i _ ↦ ite_eq_right (not_lt.mpr (ht i))] at hcor
  exact Submodule.eq_top_of_finrank_eq (by exact_mod_cast (sub_eq_zero.mp hcor).symm)

/-- When `maximalArakelovSlope deg ⊤ < t`, `hnCutoffSubspace deg t = ⊥`. -/
theorem hnCutoffSubspace_eq_bot_of_maximal_lt (hW : 0 < finrank K W) {t : ℝ}
    (ht : maximalArakelovSlope deg ⊤ < t) : hnCutoffSubspace deg t = ⊥ := by
  let F := harderNarasimhanFiltration deg; have _ : Nontrivial W := finrank_pos_iff.mp hW
  have hcor := finrank_sub_hnCutoffSubspace_eq deg t
  have hlt : ∀ i : Fin F.length, F.slope i < t := fun i ↦ lt_of_le_of_lt (by
    rw [← F.slope_zero_eq_maximalArakelovSlope]; simp_rw [HarderNarasimhanFiltration.slope_def]
    exact F.strictAnti_slope.antitone (Nat.zero_le i.1)) ht
  have htel : ∀ k (hk : k ≤ F.length), (∑ i : Fin k, ((finrank K (F.step ⟨i.1 + 1, by omega⟩) : ℝ)
      - (finrank K (F.step ⟨i.1, by omega⟩) : ℝ))) = (finrank K (F.step ⟨k, by omega⟩) : ℝ) :=
    Nat.rec (fun _ ↦ by rw [show (⟨0, _⟩ : Fin (F.length + 1)) = 0 from rfl, F.step_zero]; simp)
      (fun m ih _ ↦ by rw [Fin.sum_univ_castSucc]; simp [ih (by omega)])
  rw [sum_congr rfl fun i _ ↦ ite_eq_left (hlt i), show (∑ i : Fin F.length,
      ((finrank K (F.step i.succ) : ℝ) - (finrank K (F.step i.castSucc) : ℝ))) =
      (finrank K (F.step ⟨F.length, Nat.lt_succ_self _⟩) : ℝ) from htel F.length le_rfl,
    show F.step ⟨F.length, Nat.lt_succ_self _⟩ = ⊤ from F.step_last, finrank_top] at hcor
  exact Submodule.finrank_eq_zero.mp (by exact_mod_cast (by rw [Nat.cast_zero]; linarith :
    (finrank K (hnCutoffSubspace deg t) : ℝ) = ((0 : ℕ) : ℝ)))
end AbstractHorizonSubspaces
section HermitianHorizons
variable {K V : Type*} [Field K] [NumberField K] [AddCommGroup V] [Module K V] [Module (𝓞 K) V]
  [IsScalarTower (𝓞 K) K V]
namespace HermitianLattice
/-- Unnormalized Harder–Narasimhan target slope horizon $\max(0, s - \widehat{\mu}_{\min})$. -/
@[expose] def slopeHorizon (E : HermitianLattice K V) (s : ℝ) : ℝ := max 0 (s - E.muMin)

/-- Defining equation of `HermitianLattice.slopeHorizon`. -/
theorem slopeHorizon_def (E : HermitianLattice K V) (s : ℝ) :
    E.slopeHorizon s = max 0 (s - E.muMin) := rfl

/-- Field-normalized target slope horizon $\max(0, s - \widehat{\mu}_{K,\min})$. -/
@[expose] def normSlopeHorizon (E : HermitianLattice K V) (s : ℝ) : ℝ := max 0 (s - E.normMuMin)

/-- Horizon-truncated Harder–Narasimhan slope subspace of `E` at offset `τ` below `s`. -/
@[expose] def hnHorizonSubspace (E : HermitianLattice K V) (s τ : ℝ) : Submodule K V :=
  let _ : Module.Finite K V := of_isFullLattice E.lattice; hnSlopeSubspace E.subspaceDegree s τ

/-- Harder–Narasimhan cutoff subspace of `E` at absolute threshold `t`. -/
@[expose] def hnThresholdSubspace (E : HermitianLattice K V) (t : ℝ) : Submodule K V :=
  let _ : Module.Finite K V := of_isFullLattice E.lattice; hnCutoffSubspace E.subspaceDegree t

/-- `E.slopeHorizon s` agrees with `canonicalSlopeHorizon E.subspaceDegree s`. -/
theorem slopeHorizon_eq_canonical (E : HermitianLattice K V) (s : ℝ) :
    let _ : Module.Finite K V := of_isFullLattice E.lattice
    E.slopeHorizon s = canonicalSlopeHorizon E.subspaceDegree s := by
  have _ : Module.Finite K V := of_isFullLattice E.lattice
  dsimp only; rw [slopeHorizon, canonicalSlopeHorizon, minimalArakelovSlope_subspaceDegree]

/-- Exact field-degree scaling between `slopeHorizon` and `normSlopeHorizon`. -/
theorem slopeHorizon_mul_finrank (E : HermitianLattice K V) (s : ℝ) :
    E.slopeHorizon ((finrank ℚ K : ℝ) * s) = (finrank ℚ K : ℝ) * E.normSlopeHorizon s := by
  have hd : 0 < (finrank ℚ K : ℝ) := Nat.cast_pos.mpr finrank_pos
  rw [slopeHorizon, normSlopeHorizon, mul_max_of_nonneg _ _ hd.le, mul_zero, mul_sub, normMuMin_def,
    one_div, ← mul_assoc, mul_inv_cancel₀ hd.ne', one_mul]

/-- Every slope-semistable Hermitian lattice satisfies `E.muMin = E.muHat`. -/
theorem muMin_eq_muHat_of_isSemistable (E : HermitianLattice K V) (hss : E.IsSemistable) :
    E.muMin = E.muHat := by
  have hrk : 0 < E.rank := (E.isSemistable_iff.mp hss).1
  rw [E.muMin_def hrk, show (⟨E.hnFiltration.length - 1, Nat.sub_lt (E.hnFiltration_length_pos hrk)
      zero_lt_one⟩ : Fin E.hnFiltration.length) = ⟨0, E.hnFiltration_length_pos hrk⟩ from
      Fin.ext (by simp [(E.isSemistable_iff_hnFiltration_length_eq_one hrk).mp hss]),
    ← E.muMax_eq_slope_zero hrk, (E.isSemistable_iff_muMax_eq_muHat hrk).mp hss]

/-- For a semistable lattice, `E.slopeHorizon s = max 0 (s - E.muHat)`. -/
theorem slopeHorizon_of_isSemistable (E : HermitianLattice K V) (hss : E.IsSemistable) (s : ℝ) :
    E.slopeHorizon s = max 0 (s - E.muHat) := by
  rw [slopeHorizon, E.muMin_eq_muHat_of_isSemistable hss]

/-- When `t ≤ E.muMin` (positive rank), `E.hnThresholdSubspace t = ⊤`. -/
theorem hnThresholdSubspace_eq_top_of_le_muMin (E : HermitianLattice K V) (hrk : 0 < E.rank)
    {t : ℝ} (ht : t ≤ E.muMin) : E.hnThresholdSubspace t = ⊤ := by
  have _ : Module.Finite K V := of_isFullLattice E.lattice
  refine hnCutoffSubspace_eq_top_of_forall_le_slope E.subspaceDegree fun i ↦ ht.trans ?_
  have haux : ∀ (F₁ F₂ : HarderNarasimhanFiltration E.subspaceDegree), F₁ = F₂ →
      ∀ (j : Fin F₁.length) (h2 : 0 < F₂.length), F₂.slope ⟨F₂.length - 1,
        Nat.sub_lt h2 zero_lt_one⟩ ≤ F₁.slope j := by
    rintro F₁ _ rfl j _; simp_rw [HarderNarasimhanFiltration.slope_def]
    exact F₁.strictAnti_slope.antitone (Nat.le_sub_one_of_lt j.isLt)
  rw [E.muMin_def hrk]
  exact haux _ E.hnFiltration (E.hnFiltration_unique _) i (E.hnFiltration_length_pos hrk)

/-- When `E.muMax < t` (positive rank), `E.hnThresholdSubspace t = ⊥`. -/
theorem hnThresholdSubspace_eq_bot_of_muMax_lt (E : HermitianLattice K V) (hrk : 0 < E.rank)
    {t : ℝ} (ht : E.muMax < t) : E.hnThresholdSubspace t = ⊥ :=
  have _ : Module.Finite K V := of_isFullLattice E.lattice
  hnCutoffSubspace_eq_bot_of_maximal_lt E.subspaceDegree (E.rank_def ▸ hrk) (by rwa [← muMax_def])

/-- Field-normalized cutoff: `E.normMuMax < t` implies `E.hnThresholdSubspace ([K:ℚ]*t) = ⊥`. -/
theorem hnThresholdSubspace_eq_bot_of_normMuMax_lt (E : HermitianLattice K V) (hrk : 0 < E.rank)
    {t : ℝ} (ht : E.normMuMax < t) : E.hnThresholdSubspace ((finrank ℚ K : ℝ) * t) = ⊥ := by
  have hd : 0 < (finrank ℚ K : ℝ) := Nat.cast_pos.mpr finrank_pos
  exact E.hnThresholdSubspace_eq_bot_of_muMax_lt hrk (by
    rw [normMuMax_def, one_div] at ht
    simpa [← mul_assoc, mul_inv_cancel₀ hd.ne'] using mul_lt_mul_of_pos_left ht hd)
end HermitianLattice
end HermitianHorizons
/-! ### Section 2: Gram-Matrix Whitening, Spectral Stability, and Quantitative Near-Orthogonality -/
section GramWhitening
variable {𝕜 : Type*} [RCLike 𝕜]
section SingleBlockWhitening
variable {E F G : Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 F] [NormedAddCommGroup G]
  [InnerProductSpace 𝕜 G] [FiniteDimensional 𝕜 G]
/-- Gram operator $G(T) = T^* T$ on a finite-dimensional inner product space. -/
@[expose] def gramOp (T : E →ₗ[𝕜] F) : E →ₗ[𝕜] E := T.adjoint ∘ₗ T

/-- Defining equation of `gramOp`. -/
theorem gramOp_def (T : E →ₗ[𝕜] F) : gramOp T = T.adjoint ∘ₗ T := rfl

/-- Spectral inverse square root $G(T)^{+/2}$ (exact $G(T)^{-1/2}$ when `T` is injective). -/
@[expose] def gramInvSqrt (T : E →ₗ[𝕜] F) : E →ₗ[𝕜] E := by
  classical
  let h := isSymmetric_adjoint_comp_self T; let b := h.eigenvectorBasis rfl
  exact ∑ k : Fin (finrank 𝕜 E), ((if 0 < h.eigenvalues rfl k then (sqrt (h.eigenvalues rfl k))⁻¹
    else 0 : ℝ) : 𝕜) • smulRight (innerSL 𝕜 (b k)).toLinearMap (b k)

/-- Gram-whitened linear map $\widetilde{T} = T \circ G(T)^{+/2}$. -/
@[expose] def whitenMap (T : E →ₗ[𝕜] F) : E →ₗ[𝕜] F := T ∘ₗ gramInvSqrt T

/-- Defining equation of `whitenMap`. -/
theorem whitenMap_def (T : E →ₗ[𝕜] F) : whitenMap T = T ∘ₗ gramInvSqrt T := rfl

/-- Symmetry of the Gram operator `gramOp T`. -/
theorem gramOp_isSymmetric (T : E →ₗ[𝕜] F) : (gramOp T).IsSymmetric :=
  isSymmetric_adjoint_comp_self T

private abbrev gBas (T : E →ₗ[𝕜] F) := (isSymmetric_adjoint_comp_self T).eigenvectorBasis rfl

private abbrev gEv (T : E →ₗ[𝕜] F) := (isSymmetric_adjoint_comp_self T).eigenvalues rfl

private lemma gramOp_ev_eq (T : E →ₗ[𝕜] F) (k : Fin (finrank 𝕜 E)) :
    gEv T k = ‖T (gBas T k)‖ ^ 2 := by
  have h1 : inner 𝕜 (gBas T k) ((T.adjoint ∘ₗ T) (gBas T k)) =
      inner 𝕜 (T (gBas T k)) (T (gBas T k)) := adjoint_inner_right T _ _
  rw [(isSymmetric_adjoint_comp_self T).apply_eigenvectorBasis rfl k, inner_smul_right,
    orthonormal_iff_ite.mp (gBas T).orthonormal k k, ite_eq_left rfl, mul_one] at h1
  replace h1 := congrArg RCLike.re h1; rwa [RCLike.ofReal_re, ← norm_sq_eq_re_inner (𝕜 := 𝕜)] at h1

private lemma gramInvSqrt_apply_ev (T : E →ₗ[𝕜] F) (j : Fin (finrank 𝕜 E)) :
    gramInvSqrt T (gBas T j) =
      ((if 0 < gEv T j then (sqrt (gEv T j))⁻¹ else 0 : ℝ) : 𝕜) • gBas T j := by
  classical
  change (∑ k, ((if 0 < gEv T k then (sqrt (gEv T k))⁻¹ else 0 : ℝ) : 𝕜) •
    smulRight (innerSL 𝕜 (gBas T k)).toLinearMap (gBas T k)) (gBas T j) = _
  rw [LinearMap.sum_apply, sum_eq_single j (fun k _ h ↦ by
    simp [orthonormal_iff_ite.mp (gBas T).orthonormal k j, h]) fun h ↦ absurd (mem_univ j) h]; simp

/-- Symmetry of `gramInvSqrt T`. -/
theorem gramInvSqrt_isSymmetric (T : E →ₗ[𝕜] F) : (gramInvSqrt T).IsSymmetric := by
  classical
  intro x y; conv_lhs => rw [← (gBas T).sum_repr' x, ← (gBas T).sum_repr' y]
  conv_rhs => rw [← (gBas T).sum_repr' x, ← (gBas T).sum_repr' y]
  simp only [map_sum, map_smul, gramInvSqrt_apply_ev, sum_inner, inner_sum, inner_smul_left,
    inner_smul_right, RCLike.conj_ofReal, Finset.mul_sum]
  exact sum_congr rfl fun j _ ↦ sum_congr rfl fun k _ ↦ by
    rw [orthonormal_iff_ite.mp (gBas T).orthonormal k j]; split_ifs <;> simp_all [mul_comm]

/-- Self-adjointness of `gramInvSqrt T`. -/
theorem gramInvSqrt_adjoint (T : E →ₗ[𝕜] F) : (gramInvSqrt T).adjoint = gramInvSqrt T :=
  LinearMap.ext fun y ↦ ext_inner_left 𝕜 fun x ↦ (adjoint_inner_right ..).trans
    (gramInvSqrt_isSymmetric T x y)

private lemma inner_whitenMap_ev (T : E →ₗ[𝕜] F) (j k : Fin (finrank 𝕜 E)) :
    inner 𝕜 (whitenMap T (gBas T j)) (whitenMap T (gBas T k)) =
      if j = k then (if 0 < gEv T k then (1 : 𝕜) else 0) else 0 := by
  classical
  have hig : inner 𝕜 (T (gBas T j)) (T (gBas T k)) = if j = k then (gEv T k : 𝕜) else 0 := by
    rw [← adjoint_inner_right T (gBas T j) (T (gBas T k))]
    change inner 𝕜 (gBas T j) ((T.adjoint ∘ₗ T) (gBas T k)) = _
    rw [(isSymmetric_adjoint_comp_self T).apply_eigenvectorBasis rfl k, inner_smul_right,
      orthonormal_iff_ite.mp (gBas T).orthonormal j k]; split_ifs <;> simp
  simp only [whitenMap, LinearMap.comp_apply, gramInvSqrt_apply_ev, map_smul, inner_smul_left,
    inner_smul_right, RCLike.conj_ofReal]; change _ * (_ * inner 𝕜 (T _) (T _)) = _; rw [hig]
  by_cases hjk : j = k
  · subst hjk; by_cases hp : 0 < gEv T j
    · simp only [ite_true, hp, ← mul_assoc, ← RCLike.ofReal_mul, ← mul_inv, mul_self_sqrt hp.le,
        inv_mul_cancel₀ hp.ne', RCLike.ofReal_one]
    · simp [hp]
  · simp [hjk]

private lemma inner_whitenMap_eq_sum (T : E →ₗ[𝕜] F) (x y : E) :
    inner 𝕜 (whitenMap T x) (whitenMap T y) = ∑ k : Fin (finrank 𝕜 E),
      (if 0 < gEv T k then (1 : 𝕜) else 0) * inner 𝕜 x (gBas T k) * inner 𝕜 (gBas T k) y := by
  classical
  conv_lhs => rw [← (gBas T).sum_repr' x, ← (gBas T).sum_repr' y]
  simp only [map_sum, map_smul, sum_inner, inner_sum, inner_smul_left, inner_smul_right]
  refine sum_congr rfl fun j _ ↦ ?_; simp_rw [inner_whitenMap_ev]
  rw [sum_eq_single j (fun k _ hkj ↦ by simp [hkj]) fun h ↦ absurd (mem_univ j) h, ite_eq_left rfl,
    inner_conj_symm]; ring

/-- Every Gram-whitened map `whitenMap T` is a contraction (`opNorm ≤ 1`). -/
theorem norm_whitenMap_le (T : E →ₗ[𝕜] F) (x : E) : ‖whitenMap T x‖ ≤ ‖x‖ := by
  classical
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_eq_re_inner (𝕜 := 𝕜),
    inner_whitenMap_eq_sum, map_sum, ← (gBas T).sum_sq_norm_inner_right x]
  refine sum_le_sum fun k _ ↦ ?_
  rw [mul_assoc, show inner 𝕜 x (gBas T k) * inner 𝕜 (gBas T k) x =
      ((‖inner 𝕜 (gBas T k) x‖ ^ 2 : ℝ) : 𝕜) by
    rw [← inner_conj_symm x (gBas T k), mul_comm, RCLike.mul_conj, ← RCLike.ofReal_pow]]
  by_cases hpos : 0 < gEv T k <;> simp [hpos]

/-- When `T` is injective, `whitenMap T` is an exact linear isometry preserving inner products. -/
theorem inner_whitenMap_eq_of_injective (T : E →ₗ[𝕜] F) (hinj : Function.Injective T) (x y : E) :
    inner 𝕜 (whitenMap T x) (whitenMap T y) = inner 𝕜 x y := by
  classical
  have hpos : ∀ k, 0 < gEv T k := fun k ↦ by
    rw [gramOp_ev_eq]; refine sq_pos_of_pos (norm_pos_iff.mpr fun h0 ↦ ?_)
    have h1 := (gBas T).orthonormal.1 k; rw [hinj (h0.trans (map_zero T).symm), norm_zero] at h1
    norm_num at h1
  rw [inner_whitenMap_eq_sum]
  exact (sum_congr rfl fun k _ ↦ by rw [ite_eq_left (hpos k), one_mul]).trans
    ((gBas T).sum_inner_mul_inner x y)

/-- When `T` is injective, `gramOp (whitenMap T) = LinearMap.id`. -/
theorem gramOp_whitenMap_of_injective (T : E →ₗ[𝕜] F) (hinj : Function.Injective T) :
    gramOp (whitenMap T) = LinearMap.id := LinearMap.ext fun y ↦ ext_inner_left 𝕜 fun x ↦ by
  rw [gramOp, LinearMap.comp_apply, adjoint_inner_right, id_apply,
    inner_whitenMap_eq_of_injective T hinj]

/-- Gram whitening preserves the range of `T` unconditionally. -/
theorem range_whitenMap (T : E →ₗ[𝕜] F) : LinearMap.range (whitenMap T) = LinearMap.range T := by
  classical
  refine le_antisymm (by rintro _ ⟨x, rfl⟩; exact ⟨gramInvSqrt T x, rfl⟩) fun _ ⟨x, hx⟩ ↦ ?_
  rw [← hx, ← (gBas T).sum_repr' x, map_sum]; refine Submodule.sum_mem _ fun k _ ↦ ?_
  rw [map_smul]; refine Submodule.smul_mem _ _ ?_; by_cases hpos : 0 < gEv T k
  · refine ⟨((sqrt (gEv T k) : ℝ) : 𝕜) • gBas T k, ?_⟩
    rw [whitenMap, LinearMap.comp_apply, map_smul, gramInvSqrt_apply_ev, ite_eq_left hpos,
      smul_smul, ← RCLike.ofReal_mul, mul_inv_cancel₀ (sqrt_pos.mpr hpos).ne', RCLike.ofReal_one,
      one_smul]
  · rw [show T (gBas T k) = 0 from norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm
      (by rw [← gramOp_ev_eq]; exact not_lt.mp hpos) (sq_nonneg _)))]; exact Submodule.zero_mem _

omit [FiniteDimensional 𝕜 G] in
/-- Left composition with any linear map `P` preserves range under Gram whitening. -/
theorem range_comp_whitenMap (P : F →ₗ[𝕜] G) (T : E →ₗ[𝕜] F) :
    LinearMap.range (P ∘ₗ whitenMap T) = LinearMap.range (P ∘ₗ T) := by
  rw [range_comp, range_comp, range_whitenMap]

private lemma card_nonpos_gram_ev (T : E →ₗ[𝕜] F) :
    (univ.filter fun k : Fin (finrank 𝕜 E) ↦ ¬ 0 < gEv T k).card = finrank 𝕜 (ker T) := by
  classical
  have hker : ker T = Submodule.span 𝕜
      (Set.range fun k : {k : Fin (finrank 𝕜 E) // ¬ 0 < gEv T k} ↦ gBas T k.1) := by
    refine le_antisymm (fun x hx ↦ ?_) (Submodule.span_le.mpr fun _ ⟨⟨k, hk⟩, h⟩ ↦ h ▸
      norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm (by rw [← gramOp_ev_eq]; exact not_lt.mp hk)
        (sq_nonneg _))))
    rw [mem_ker] at hx; rw [← (gBas T).sum_repr' x]; refine Submodule.sum_mem _ fun k _ ↦ ?_
    by_cases hpos : 0 < gEv T k
    · have h1 : inner 𝕜 (gBas T k) ((T.adjoint ∘ₗ T) x) = 0 := by simp [hx]
      rw [← (isSymmetric_adjoint_comp_self T) (gBas T k) x, (isSymmetric_adjoint_comp_self T)
        |>.apply_eigenvectorBasis rfl k, inner_smul_left, RCLike.conj_ofReal] at h1
      rw [(mul_eq_zero.mp h1).resolve_left (RCLike.ofReal_ne_zero.mpr hpos.ne'), zero_smul]
      exact Submodule.zero_mem _
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨k, hpos⟩, rfl⟩)
  rw [hker, ← Fintype.card_subtype]
  exact (finrank_span_eq_card
    ((gBas T).toBasis.linearIndependent.comp Subtype.val Subtype.val_injective)).symm

/-- Exact Hilbert–Schmidt norm squared of `whitenMap T`: equals `finrank 𝕜 (range T)`. -/
theorem hsNormSq_whitenMap (T : E →ₗ[𝕜] F) :
    hsNormSq (whitenMap T) = (finrank 𝕜 (LinearMap.range T) : ℝ) := by
  classical
  have hR : (finrank 𝕜 (LinearMap.range T) : ℝ) + (finrank 𝕜 (ker T) : ℝ) = (finrank 𝕜 E : ℝ) := by
    exact_mod_cast finrank_range_add_finrank_ker T
  rw [hsNormSq_eq_sum_norm_sq (gBas T), show (finrank 𝕜 (LinearMap.range T) : ℝ) =
    (finrank 𝕜 E : ℝ) - (finrank 𝕜 (ker T) : ℝ) by linarith, ← card_nonpos_gram_ev T, card_filter,
    Nat.cast_sum, show (finrank 𝕜 E : ℝ) = ∑ _k : Fin (finrank 𝕜 E), (1 : ℝ) by simp,
    ← sum_sub_distrib]
  exact sum_congr rfl fun k _ ↦ by
    rw [norm_sq_eq_re_inner (𝕜 := 𝕜), inner_whitenMap_ev, ite_eq_left rfl]
    by_cases h : 0 < gEv T k <;> simp [h]

/-- Exact Hilbert–Schmidt diagonal Gram defect of `whitenMap T`: equals `finrank 𝕜 (ker T)`. -/
theorem hsNormSq_gramOp_whitenMap_sub_id (T : E →ₗ[𝕜] F) :
    hsNormSq (gramOp (whitenMap T) - LinearMap.id) = (finrank 𝕜 (LinearMap.ker T) : ℝ) := by
  classical
  have hact : ∀ k, gramOp (whitenMap T) (gBas T k) =
      (if 0 < gEv T k then (1 : 𝕜) else 0) • gBas T k := fun k ↦ ext_inner_left 𝕜 fun x ↦ by
    rw [gramOp, LinearMap.comp_apply, adjoint_inner_right, inner_whitenMap_eq_sum,
      sum_eq_single k (fun j _ hjk ↦ by rw [orthonormal_iff_ite.mp (gBas T).orthonormal j k,
        ite_eq_right hjk, mul_zero]) (fun h ↦ absurd (mem_univ k) h),
      orthonormal_iff_ite.mp (gBas T).orthonormal k k, ite_eq_left rfl, mul_one, inner_smul_right]
  rw [hsNormSq_eq_sum_norm_sq (gBas T), ← card_nonpos_gram_ev T, card_filter, Nat.cast_sum]
  refine sum_congr rfl fun k _ ↦ ?_; rw [LinearMap.sub_apply, id_apply, hact k]
  by_cases hpos : 0 < gEv T k <;> simp [hpos, (gBas T).orthonormal.1 k]

/-- **Horn–Johnson Operator–Hilbert–Schmidt Inequality**: `‖A x‖ ^ 2 ≤ hsNormSq A * ‖x‖ ^ 2`. -/
theorem norm_apply_sq_le_hsNormSq_mul (A : E →ₗ[𝕜] F) (x : E) :
    ‖A x‖ ^ 2 ≤ hsNormSq A * ‖x‖ ^ 2 := by
  classical
  let b := stdOrthonormalBasis 𝕜 E; rw [hsNormSq_eq_sum_norm_sq b, ← b.sum_sq_norm_inner_right x]
  have htri : ‖A x‖ ≤ ∑ k, ‖A (b k)‖ * ‖inner 𝕜 (b k) x‖ :=
    (by conv_lhs => rw [← b.sum_repr' x]; simp [map_sum, map_smul] :
      ‖A x‖ = ‖∑ k, inner 𝕜 (b k) x • A (b k)‖).le.trans ((norm_sum_le _ _).trans_eq
      (sum_congr rfl fun k _ ↦ by rw [norm_smul, mul_comm]))
  exact (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans
    (sum_mul_sq_le_sq_mul_sq univ (fun k ↦ ‖A (b k)‖) (fun k ↦ ‖inner 𝕜 (b k) x‖))

/-- **Left Operator-Norm Submultiplicativity of `hsNormSq`**. -/
theorem hsNormSq_comp_le_of_opNorm_left (A : E →ₗ[𝕜] F) (B : G →ₗ[𝕜] E) {C : ℝ}
    (hA : ∀ x, ‖A x‖ ≤ C * ‖x‖) : hsNormSq (A ∘ₗ B) ≤ C ^ 2 * hsNormSq B := by
  classical
  let b := stdOrthonormalBasis 𝕜 G
  rw [hsNormSq_eq_sum_norm_sq b, hsNormSq_eq_sum_norm_sq b, mul_sum]
  exact sum_le_sum fun k _ ↦ by
    rw [LinearMap.comp_apply, ← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (hA _) 2

/-- **Right Operator-Norm Submultiplicativity of `hsNormSq`**. -/
theorem hsNormSq_comp_le_of_opNorm_right (A : E →ₗ[𝕜] F) (B : G →ₗ[𝕜] E) {C : ℝ} (hC : 0 ≤ C)
    (hB : ∀ x, ‖B x‖ ≤ C * ‖x‖) : hsNormSq (A ∘ₗ B) ≤ C ^ 2 * hsNormSq A := by
  rw [← hsNormSq_adjoint, adjoint_comp, ← hsNormSq_adjoint A]
  refine hsNormSq_comp_le_of_opNorm_left B.adjoint A.adjoint fun y ↦ ?_
  rcases (norm_nonneg (B.adjoint y)).eq_or_lt with h0 | hpos
  · rw [← h0]; exact mul_nonneg hC (norm_nonneg y)
  · have hsq : ‖B.adjoint y‖ ^ 2 ≤ C * ‖y‖ * ‖B.adjoint y‖ := by
      rw [norm_sq_eq_re_inner (𝕜 := 𝕜), adjoint_inner_left]
      exact (((RCLike.re_le_norm _).trans (norm_inner_le_norm _ _)).trans
        (mul_le_mul_of_nonneg_left (hB _) (norm_nonneg y))).trans_eq (by ring)
    nlinarith

/-- **Spectral Stability of `gramInvSqrt`**: coercivity `c > 0` bounds `‖gramInvSqrt T x‖`. -/
theorem norm_gramInvSqrt_le_of_lower_bound (T : E →ₗ[𝕜] F) {c : ℝ} (hc : 0 < c)
    (hlow : ∀ x, c * ‖x‖ ^ 2 ≤ ‖T x‖ ^ 2) (x : E) : ‖gramInvSqrt T x‖ ≤ (sqrt c)⁻¹ * ‖x‖ := by
  classical
  have hμ : ∀ k, c ≤ gEv T k := fun k ↦ by
    rw [gramOp_ev_eq]; simpa [(gBas T).orthonormal.1 k] using hlow (gBas T k)
  rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg (inv_nonneg.mpr (sqrt_nonneg c)) (norm_nonneg x)),
    mul_pow, inv_pow, sq_sqrt hc.le, ← (gBas T).sum_sq_norm_inner_right (gramInvSqrt T x),
    ← (gBas T).sum_sq_norm_inner_right x, mul_sum]
  refine sum_le_sum fun k _ ↦ ?_
  rw [← (gramInvSqrt_isSymmetric T) (gBas T k) x, gramInvSqrt_apply_ev,
    ite_eq_left (hc.trans_le (hμ k)), inner_smul_left, RCLike.conj_ofReal, norm_mul,
    RCLike.norm_ofReal, abs_of_nonneg (inv_nonneg.mpr (sqrt_nonneg _)), mul_pow, inv_pow,
    sq_sqrt (hc.le.trans (hμ k))]
  exact mul_le_mul_of_nonneg_right (inv_anti₀ hc (hμ k)) (sq_nonneg _)

omit [FiniteDimensional 𝕜 E] [FiniteDimensional 𝕜 F] in
/-- A positive Gram lower bound `c * ‖x‖ ^ 2 ≤ ‖T x‖ ^ 2` ($c > 0$) implies `T` is injective. -/
theorem injective_of_gram_lower_bound (T : E →ₗ[𝕜] F) {c : ℝ} (hc : 0 < c)
    (hlow : ∀ x, c * ‖x‖ ^ 2 ≤ ‖T x‖ ^ 2) : Function.Injective T :=
  (injective_iff_map_eq_zero T).mpr fun x hx ↦ by
    have h1 := hlow x; rw [hx, norm_zero, zero_pow two_ne_zero] at h1
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm (by nlinarith) (sq_nonneg _)))

/-- **Gershgorin / Hilbert–Schmidt Lower Spectral Bound**: `(1 - r) * ‖x‖ ^ 2 ≤ ‖T x‖ ^ 2`. -/
theorem gram_lower_bound_of_hsNormSq_le (T : E →ₗ[𝕜] F) {r : ℝ} (hr0 : 0 ≤ r)
    (hhs : hsNormSq (gramOp T - LinearMap.id) ≤ r ^ 2) (x : E) : (1 - r) * ‖x‖ ^ 2 ≤ ‖T x‖ ^ 2 := by
  let D : E →ₗ[𝕜] E := LinearMap.id - gramOp T
  have hdiff : ‖x‖ ^ 2 - ‖T x‖ ^ 2 = RCLike.re (inner 𝕜 x (D x)) := by
    rw [show D x = x - gramOp T x from rfl, inner_sub_right, map_sub, norm_sq_eq_re_inner (𝕜 := 𝕜),
      norm_sq_eq_re_inner (𝕜 := 𝕜), gramOp, LinearMap.comp_apply, adjoint_inner_right]
  have hAx : ‖D x‖ ≤ r * ‖x‖ := by
    rw [show ‖D x‖ = ‖(gramOp T - LinearMap.id : E →ₗ[𝕜] E) x‖ by
        rw [← norm_neg]; congr 1; simp [D],
      ← sq_le_sq₀ (norm_nonneg _) (mul_nonneg hr0 (norm_nonneg x)), mul_pow]
    exact (norm_apply_sq_le_hsNormSq_mul _ x).trans (mul_le_mul_of_nonneg_right hhs (sq_nonneg _))
  linarith [hdiff, (((RCLike.re_le_norm _).trans (norm_inner_le_norm _ _)).trans
    ((mul_le_mul_of_nonneg_left hAx (norm_nonneg x)).trans_eq (by ring)) :
      RCLike.re (inner 𝕜 x (D x)) ≤ r * ‖x‖ ^ 2)]

private lemma norm_ofReal_smul_sub_sq {A : Type*} [NormedAddCommGroup A] [InnerProductSpace 𝕜 A]
    (a : ℝ) (v : A) : ‖(a : 𝕜) • v - v‖ ^ 2 = (a - 1) ^ 2 * ‖v‖ ^ 2 := by
  rw [show (a : 𝕜) • v - v = ((a - 1 : ℝ) : 𝕜) • v by
    rw [RCLike.ofReal_sub, RCLike.ofReal_one, sub_smul, one_smul], norm_smul, RCLike.norm_ofReal,
    mul_pow, sq_abs]

/-- **Quantitative Whitening Perturbation Bound** (Horn–Johnson): `‖T̃ - T‖_HS² ≤ ‖T*T - I‖_HS²`. -/
theorem hsNormSq_whitenMap_sub_le (T : E →ₗ[𝕜] F) :
    hsNormSq (whitenMap T - T) ≤ hsNormSq (gramOp T - LinearMap.id) := by
  classical
  rw [hsNormSq_eq_sum_norm_sq (gBas T), hsNormSq_eq_sum_norm_sq (gBas T)]
  refine sum_le_sum fun k _ ↦ ?_; set μ := gEv T k
  rw [show ‖(gramOp T - LinearMap.id : E →ₗ[𝕜] E) (gBas T k)‖ ^ 2 = (μ - 1) ^ 2 by
      change ‖(T.adjoint ∘ₗ T) (gBas T k) - gBas T k‖ ^ 2 = _
      rw [(isSymmetric_adjoint_comp_self T).apply_eigenvectorBasis rfl k, norm_ofReal_smul_sub_sq,
        (gBas T).orthonormal.1 k, one_pow, mul_one],
    LinearMap.sub_apply, whitenMap, LinearMap.comp_apply, gramInvSqrt_apply_ev]
  by_cases hpos : 0 < μ
  · rw [ite_eq_left hpos, map_smul, norm_ofReal_smul_sub_sq, ← gramOp_ev_eq]
    change ((sqrt μ)⁻¹ - 1) ^ 2 * μ ≤ (μ - 1) ^ 2
    rw [show ((sqrt μ)⁻¹ - 1) ^ 2 * μ = (1 - sqrt μ) ^ 2 by
        have hsq := sq_sqrt hpos.le; field_simp [(sqrt_pos.mpr hpos).ne']; nlinarith [hsq],
      show μ - 1 = (sqrt μ - 1) * (sqrt μ + 1) by nlinarith [sq_sqrt hpos.le], mul_pow]
    nlinarith [mul_le_mul_of_nonneg_left (show 1 ≤ (sqrt μ + 1) ^ 2 by nlinarith [sqrt_nonneg μ])
      (sq_nonneg (sqrt μ - 1))]
  · have hμ0 : μ = 0 := le_antisymm (not_lt.mp hpos)
      (by rw [show μ = ‖T (gBas T k)‖ ^ 2 from gramOp_ev_eq T k]; exact sq_nonneg _)
    rw [ite_eq_right hpos, RCLike.ofReal_zero, zero_smul, map_zero, zero_sub, norm_neg,
      ← gramOp_ev_eq]; change μ ≤ (μ - 1) ^ 2; rw [hμ0]; norm_num

/-- For a scalar-Gram map `⟪T x, T y⟫ = a ⟪x, y⟫` ($a > 0$), `gramInvSqrt T = a⁻¹/² • id`. -/
theorem gramInvSqrt_of_gramOp_eq_smul (T : E →ₗ[𝕜] F) {a : ℝ} (ha : 0 < a)
    (h : ∀ x y, inner 𝕜 (T x) (T y) = (a : 𝕜) * inner 𝕜 x y) :
    gramInvSqrt T = (((sqrt a)⁻¹ : ℝ) : 𝕜) • LinearMap.id := by
  classical
  let eb := gBas T
  have hμ : ∀ k, gEv T k = a := fun k ↦ by
    rw [gramOp_ev_eq, norm_sq_eq_re_inner (𝕜 := 𝕜), h, RCLike.mul_re, RCLike.ofReal_re,
      RCLike.ofReal_im, ← norm_sq_eq_re_inner (𝕜 := 𝕜), eb.orthonormal.1 k]; simp
  refine LinearMap.ext fun x ↦ ?_; conv_lhs => rw [← eb.sum_repr' x]
  conv_rhs => rw [← eb.sum_repr' x]
  simp only [map_sum, map_smul]; exact sum_congr rfl fun k _ ↦ by
    rw [gramInvSqrt_apply_ev, hμ k, ite_eq_left ha, LinearMap.smul_apply, id_apply, smul_comm]
end SingleBlockWhitening
section ProjBasics
variable {A : Type*} [NormedAddCommGroup A] [InnerProductSpace 𝕜 A]
private abbrev sProj (S : Submodule 𝕜 A) [CompleteSpace S] : A →ₗ[𝕜] A :=
  S.starProjection.toLinearMap

private lemma starProj_comp_self (S : Submodule 𝕜 A) [CompleteSpace S] :
    sProj S ∘ₗ sProj S = sProj S :=
  LinearMap.ext fun x ↦ S.starProjection_eq_self_iff.mpr (S.starProjection_apply_mem x)

private lemma starProj_congr {S₁ S₂ : Submodule 𝕜 A} [CompleteSpace S₁] [CompleteSpace S₂]
    (h : S₁ = S₂) : sProj S₁ = sProj S₂ := by subst h; congr
end ProjBasics
section MultiBlockWhitening
variable {ι F : Type*} [Fintype ι] [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]
  [FiniteDimensional 𝕜 F] {H : ι → Type*} [∀ i, NormedAddCommGroup (H i)]
  [∀ i, InnerProductSpace 𝕜 (H i)] [∀ i, FiniteDimensional 𝕜 (H i)]
/-- Blockwise Gram-whitened frame $\widetilde{T}_i = T_i \circ G(T_i)^{+/2}$. -/
@[expose] def whitenFrame (T : ∀ i, H i →ₗ[𝕜] F) (i : ι) : H i →ₗ[𝕜] F := whitenMap (T i)

omit [Fintype ι] in
/-- Defining equation of `whitenFrame`. -/
theorem whitenFrame_def (T : ∀ i, H i →ₗ[𝕜] F) (i : ι) : whitenFrame T i = whitenMap (T i) := rfl

/-- Exposed frame operator $S_T = \sum_i T_i T_i^*$. -/
@[expose] def gramFrameOp (T : ∀ i, H i →ₗ[𝕜] F) : F →ₗ[𝕜] F := ∑ i : ι, T i ∘ₗ (T i).adjoint

/-- Normalized diagonal Gram defect of a multi-block frame. -/
@[expose] def gramDiagDefect (T : ∀ i, H i →ₗ[𝕜] F) : ℝ :=
  (∑ i : ι, hsNormSq (gramOp (T i) - LinearMap.id)) / (finrank 𝕜 F : ℝ)

/-- Defining equation of `gramDiagDefect`. -/
theorem gramDiagDefect_def (T : ∀ i, H i →ₗ[𝕜] F) :
    gramDiagDefect T = (∑ i : ι, hsNormSq (gramOp (T i) - LinearMap.id)) / (finrank 𝕜 F : ℝ) := rfl

/-- Normalized squared off-diagonal Gram defect of a multi-block frame. -/
@[expose] def gramOffDiagDefectSq (T : ∀ i, H i →ₗ[𝕜] F) : ℝ := by
  classical
  exact (∑ i : ι, ∑ j ∈ univ.erase i, hsNormSq ((T i).adjoint ∘ₗ T j)) / (finrank 𝕜 F : ℝ)

/-- Explicit double-sum formula for `gramOffDiagDefectSq`. -/
theorem gramOffDiagDefectSq_eq_sum [DecidableEq ι] (T : ∀ i, H i →ₗ[𝕜] F) :
    gramOffDiagDefectSq T =
      (∑ i : ι, ∑ j ∈ univ.erase i, hsNormSq ((T i).adjoint ∘ₗ T j)) / (finrank 𝕜 F : ℝ) := by
  unfold gramOffDiagDefectSq; congr 1
  exact sum_congr rfl fun i _ ↦ sum_congr (by ext j; simp) fun _ _ ↦ rfl

/-- Exposed orthogonal-complement energy share `hsNormSq (P_{Mᗮ} ∘ P_{Uᗮ}) / finrank 𝕜 Mᗮ`. -/
@[expose] def spanOrthComplShare (T : ∀ i, H i →ₗ[𝕜] F) (M : Submodule 𝕜 F) : ℝ :=
  have _ := completeSpace 𝕜 Mᗮ; have _ := completeSpace 𝕜 (⨆ i : ι, LinearMap.range (T i))ᗮ
  hsNormSq (Mᗮ.starProjection.toLinearMap ∘ₗ
    (⨆ i : ι, LinearMap.range (T i))ᗮ.starProjection.toLinearMap) / (finrank 𝕜 Mᗮ : ℝ)

/-- Exact kernel formula for `gramDiagDefect (whitenFrame T)`. -/
theorem gramDiagDefect_whitenFrame_eq_ker (T : ∀ i, H i →ₗ[𝕜] F) :
    gramDiagDefect (whitenFrame T) =
      (∑ i : ι, (finrank 𝕜 (LinearMap.ker (T i)) : ℝ)) / (finrank 𝕜 F : ℝ) :=
  congrArg (· / _) (sum_congr rfl fun i _ ↦ hsNormSq_gramOp_whitenMap_sub_id (T i))

/-- Exact zero diagonal Gram defect for injective blocks after whitening. -/
theorem gramDiagDefect_whitenFrame_of_injective (T : ∀ i, H i →ₗ[𝕜] F)
    (hinj : ∀ i, Function.Injective (T i)) : gramDiagDefect (whitenFrame T) = 0 := by
  rw [gramDiagDefect_whitenFrame_eq_ker,
    sum_eq_zero fun i _ ↦ by simp [ker_eq_bot.mpr (hinj i)], zero_div]

/-- Orthogonal-complement energy share is invariant under Gram whitening. -/
theorem spanOrthComplShare_whitenFrame (T : ∀ i, H i →ₗ[𝕜] F) (M : Submodule 𝕜 F) :
    spanOrthComplShare (whitenFrame T) M = spanOrthComplShare T M := by
  simp only [spanOrthComplShare, show (⨆ i : ι, LinearMap.range (whitenFrame T i)) =
    ⨆ i : ι, LinearMap.range (T i) from iSup_congr fun i ↦ range_whitenMap (T i)]

/-- **Quantitative Off-Diagonal Defect Stability under Whitening**: `η²(T̃) ≤ c⁻² η²(T)`. -/
theorem gramOffDiagDefectSq_whitenFrame_le (T : ∀ i, H i →ₗ[𝕜] F) {c : ℝ} (hc : 0 < c)
    (hlow : ∀ i (x : H i), c * ‖x‖ ^ 2 ≤ ‖T i x‖ ^ 2) :
    gramOffDiagDefectSq (whitenFrame T) ≤ c⁻¹ ^ 2 * gramOffDiagDefectSq T := by
  classical
  rw [gramOffDiagDefectSq, gramOffDiagDefectSq, mul_div_assoc', mul_sum]
  refine div_le_div_of_nonneg_right (sum_le_sum fun i _ ↦ ?_) (Nat.cast_nonneg _)
  rw [mul_sum]; refine sum_le_sum fun j _ ↦ ?_
  rw [show (whitenFrame T i).adjoint ∘ₗ whitenFrame T j =
      gramInvSqrt (T i) ∘ₗ ((T i).adjoint ∘ₗ T j) ∘ₗ gramInvSqrt (T j) by
        simp [whitenFrame, whitenMap, adjoint_comp, gramInvSqrt_adjoint, comp_assoc]]
  refine ((hsNormSq_comp_le_of_opNorm_left _ _ (norm_gramInvSqrt_le_of_lower_bound (T i) hc
    (hlow i))).trans (mul_le_mul_of_nonneg_left (hsNormSq_comp_le_of_opNorm_right _ _
      (inv_nonneg.mpr (sqrt_nonneg c)) (norm_gramInvSqrt_le_of_lower_bound (T j) hc (hlow j)))
      (sq_nonneg _))).trans_eq (by rw [← mul_assoc, inv_pow, sq_sqrt hc.le, sq])
section TraceHelpers
variable {A B : Type*} [NormedAddCommGroup A] [InnerProductSpace 𝕜 A] [FiniteDimensional 𝕜 A]
  [NormedAddCommGroup B] [InnerProductSpace 𝕜 B] [FiniteDimensional 𝕜 B]
private lemma adjoint_starProj (S : Submodule 𝕜 A) [CompleteSpace S] :
    (sProj S).adjoint = sProj S := LinearMap.ext fun y ↦ ext_inner_left 𝕜 fun x ↦ by
  rw [adjoint_inner_right]; exact S.inner_starProjection_left_eq_right x y

private lemma re_trace_starProj (S : Submodule 𝕜 A) [CompleteSpace S] :
    RCLike.re (trace 𝕜 A (sProj S)) = (finrank 𝕜 S : ℝ) := by
  rw [show sProj S = S.subtype.comp S.orthogonalProjectionOnto.toLinearMap from rfl,
    trace_comp_comm', show S.orthogonalProjectionOnto.toLinearMap.comp S.subtype = LinearMap.id
      from LinearMap.ext fun u ↦ Subtype.ext (S.starProjection_eq_self_iff.mpr u.2),
    trace_id, RCLike.natCast_re]

private lemma re_trace_adj_comp_sum (L₁ L₂ : A →ₗ[𝕜] B) :
    RCLike.re (trace 𝕜 A (L₁.adjoint ∘ₗ L₂)) = ∑ k, RCLike.re (inner 𝕜
      (L₁ (stdOrthonormalBasis 𝕜 A k)) (L₂ (stdOrthonormalBasis 𝕜 A k))) := by
  classical
  let b := stdOrthonormalBasis 𝕜 A; rw [trace_eq_matrix_trace 𝕜 b.toBasis, Matrix.trace, map_sum]
  exact sum_congr rfl fun k _ ↦ by rw [Matrix.diag_apply, toMatrix_apply, b.coe_toBasis,
    b.coe_toBasis_repr_apply, b.repr_apply_apply, LinearMap.comp_apply, adjoint_inner_right]

private lemma re_trace_adj_comp_eq (L : A →ₗ[𝕜] B) :
    RCLike.re (trace 𝕜 A (L.adjoint ∘ₗ L)) = hsNormSq L := by
  classical
  rw [re_trace_adj_comp_sum, hsNormSq_eq_sum_norm_sq (stdOrthonormalBasis 𝕜 A)]
  exact sum_congr rfl fun k _ ↦ (norm_sq_eq_re_inner (𝕜 := 𝕜) _).symm

private lemma re_trace_adj_comp_le (L₁ L₂ : A →ₗ[𝕜] B) :
    RCLike.re (trace 𝕜 A (L₁.adjoint ∘ₗ L₂)) ≤ sqrt (hsNormSq L₁) * sqrt (hsNormSq L₂) := by
  classical
  let b := stdOrthonormalBasis 𝕜 A
  rw [re_trace_adj_comp_sum, hsNormSq_eq_sum_norm_sq b L₁, hsNormSq_eq_sum_norm_sq b L₂]
  exact (sum_le_sum fun k _ ↦ (RCLike.re_le_norm _).trans (norm_inner_le_norm _ _)).trans
    ((le_sqrt_of_sq_le (sum_mul_sq_le_sq_mul_sq univ (fun k ↦ ‖L₁ (b k)‖)
      (fun k ↦ ‖L₂ (b k)‖))).trans_eq (sqrt_mul (sum_nonneg fun _ _ ↦ sq_nonneg _) _))

private lemma hsNormSq_starProj (S : Submodule 𝕜 A) [CompleteSpace S] :
    hsNormSq (sProj S) = (finrank 𝕜 S : ℝ) := by
  rw [← re_trace_adj_comp_eq, adjoint_starProj, starProj_comp_self, re_trace_starProj]

private lemma hsNormSq_selfAdj_sub (X Y : A →ₗ[𝕜] A) (hX : X.adjoint = X) (hY : Y.adjoint = Y) :
    hsNormSq (X - Y) = hsNormSq X - 2 * RCLike.re (trace 𝕜 A (X ∘ₗ Y)) + hsNormSq Y := by
  rw [← re_trace_adj_comp_eq, map_sub, hX, hY, sub_comp, comp_sub, comp_sub, map_sub, map_sub,
    map_sub, map_sub, map_sub, map_sub, trace_comp_comm' Y X,
    show RCLike.re (trace 𝕜 A (X ∘ₗ X)) = hsNormSq X by rw [← re_trace_adj_comp_eq, hX],
    show RCLike.re (trace 𝕜 A (Y ∘ₗ Y)) = hsNormSq Y by rw [← re_trace_adj_comp_eq, hY]]; ring

private lemma proj_ker_energy_le (M : Submodule 𝕜 B) [CompleteSpace Mᗮ] (L : A →ₗ[𝕜] B) :
    let K := ker (sProj Mᗮ ∘ₗ L); have _ := completeSpace 𝕜 Kᗮ
    (finrank 𝕜 Kᗮ : ℝ) = (finrank 𝕜 (LinearMap.range (sProj Mᗮ ∘ₗ L)) : ℝ) ∧
      hsNormSq (sProj Mᗮ ∘ₗ L) ≤ hsNormSq (L ∘ₗ sProj Kᗮ) := by
  classical
  intro K; have _ := completeSpace 𝕜 K; have _ := completeSpace 𝕜 Kᗮ
  refine ⟨by have h1 := finrank_add_finrank_orthogonal K
             have h2 : finrank 𝕜 (sProj Mᗮ ∘ₗ L).range + finrank 𝕜 K = finrank 𝕜 A :=
               finrank_range_add_finrank_ker (sProj Mᗮ ∘ₗ L)
             exact_mod_cast (by omega : finrank 𝕜 Kᗮ = _), ?_⟩
  rw [show sProj Mᗮ ∘ₗ L = (sProj Mᗮ ∘ₗ L) ∘ₗ sProj Kᗮ from LinearMap.ext fun x ↦ sub_eq_zero.mp (by
      change (sProj Mᗮ ∘ₗ L) x - (sProj Mᗮ ∘ₗ L) (Kᗮ.starProjection x) = 0; rw [← map_sub]
      change x - Kᗮ.starProjection x ∈ K; rw [K.starProjection_orthogonal_val, sub_sub_cancel]
      exact K.starProjection_apply_mem x),
    hsNormSq_eq_sum_norm_sq (stdOrthonormalBasis 𝕜 A),
    hsNormSq_eq_sum_norm_sq (stdOrthonormalBasis 𝕜 A)]
  exact sum_le_sum fun k _ ↦ pow_le_pow_left₀ (norm_nonneg _) (Mᗮ.norm_starProjection_apply_le _) 2
end TraceHelpers
private lemma re_trace_proj_gramFrameOp_eq (T : ∀ i, H i →ₗ[𝕜] F) (M : Submodule 𝕜 F)
    [CompleteSpace Mᗮ] : RCLike.re (trace 𝕜 F (sProj Mᗮ ∘ₗ gramFrameOp T)) =
      ∑ i : ι, hsNormSq (sProj Mᗮ ∘ₗ T i) := by
  rw [show sProj Mᗮ ∘ₗ gramFrameOp T = ∑ i, sProj Mᗮ ∘ₗ (T i ∘ₗ (T i).adjoint) by
    ext; simp [gramFrameOp], map_sum, map_sum]
  exact sum_congr rfl fun i _ ↦ by
    rw [← comp_assoc, trace_comp_comm',
      show (T i).adjoint ∘ₗ sProj Mᗮ ∘ₗ T i = (sProj Mᗮ ∘ₗ T i).adjoint ∘ₗ (sProj Mᗮ ∘ₗ T i) by
        rw [adjoint_comp, adjoint_starProj, comp_assoc, show sProj Mᗮ ∘ₗ sProj Mᗮ ∘ₗ T i =
          (sProj Mᗮ ∘ₗ sProj Mᗮ) ∘ₗ T i from (comp_assoc ..).symm, starProj_comp_self],
      re_trace_adj_comp_eq]

/-- **Whitened Frame Energy Concentration on Orthogonal Complements**. -/
theorem whitened_frame_energy_concentration_le (T : ∀ i, H i →ₗ[𝕜] F) (M : Submodule 𝕜 F) :
    have _ : CompleteSpace Mᗮ := completeSpace 𝕜 _
    RCLike.re (trace 𝕜 F (Mᗮ.starProjection.toLinearMap ∘ₗ gramFrameOp (whitenFrame T))) ≤
      ∑ i : ι, (finrank 𝕜 (LinearMap.range (Mᗮ.starProjection.toLinearMap ∘ₗ T i)) : ℝ) := by
  have _ := completeSpace 𝕜 Mᗮ; rw [re_trace_proj_gramFrameOp_eq]
  refine sum_le_sum fun i _ ↦ ?_; obtain ⟨hrk, hle⟩ := proj_ker_energy_le M (whitenFrame T i)
  have _ := completeSpace 𝕜 (ker (sProj Mᗮ ∘ₗ whitenFrame T i))ᗮ
  have h2 := hsNormSq_comp_le_of_opNorm_left (whitenFrame T i)
    (sProj (ker (sProj Mᗮ ∘ₗ whitenFrame T i))ᗮ) (C := 1)
    fun x ↦ (norm_whitenMap_le (T i) x).trans_eq (one_mul _).symm
  rw [show (sProj Mᗮ ∘ₗ whitenFrame T i).range = (sProj Mᗮ ∘ₗ T i).range from
    range_comp_whitenMap _ (T i)] at hrk
  exact (hle.trans (by simpa only [one_pow, one_mul] using h2)).trans
    (le_of_eq ((hsNormSq_starProj _).trans hrk))

private lemma hsNormSq_proj_sub_gramFrameOp_bounds (T : ∀ i, H i →ₗ[𝕜] F) (hN : 0 < finrank 𝕜 F)
    {e η : ℝ} (he : gramDiagDefect T ≤ e) (hη : gramOffDiagDefectSq T ≤ η ^ 2) :
    let U := ⨆ i : ι, LinearMap.range (T i); have _ := completeSpace 𝕜 U
    hsNormSq (sProj U - gramFrameOp T) ≤ (finrank 𝕜 F : ℝ) * (e + η ^ 2) ∧
      (∑ i : ι, (finrank 𝕜 (H i) : ℝ)) ≤ (finrank 𝕜 F : ℝ) * (1 + e + η ^ 2) := by
  classical
  let U := ⨆ i : ι, LinearMap.range (T i); have _ := completeSpace 𝕜 U; let S₀ := gramFrameOp T
  have hPUS : sProj U ∘ₗ S₀ = S₀ := LinearMap.ext fun x ↦ by
    simp only [S₀, gramFrameOp, sProj, LinearMap.comp_apply, LinearMap.sum_apply, map_sum]
    exact sum_congr rfl fun i _ ↦ U.starProjection_eq_self_iff.mpr
      (le_iSup (fun j ↦ LinearMap.range (T j)) i ⟨(T i).adjoint x, rfl⟩)
  have hS_adj : S₀.adjoint = S₀ := by
    simp only [S₀, gramFrameOp, map_sum, adjoint_comp, adjoint_adjoint]
  have htr_S : RCLike.re (trace 𝕜 F S₀) = ∑ i : ι, hsNormSq (T i) := by
    simp only [S₀, gramFrameOp, map_sum]
    exact sum_congr rfl fun i _ ↦ by rw [trace_comp_comm', re_trace_adj_comp_eq]
  have htr_S2 : hsNormSq S₀ = (∑ i : ι, hsNormSq (gramOp (T i))) +
      ∑ i : ι, ∑ j ∈ univ.erase i, hsNormSq ((T i).adjoint ∘ₗ T j) := by
    have hcs : ∀ (f : F →ₗ[𝕜] F) (g : ι → F →ₗ[𝕜] F), f ∘ₗ ∑ j, g j = ∑ j, f ∘ₗ g j :=
      fun _ _ ↦ LinearMap.ext fun _ ↦ by simp
    have hsc : ∀ (g : ι → F →ₗ[𝕜] F) (f : F →ₗ[𝕜] F), (∑ i, g i) ∘ₗ f = ∑ i, g i ∘ₗ f :=
      fun _ _ ↦ LinearMap.ext fun _ ↦ by simp
    rw [← re_trace_adj_comp_eq, hS_adj]; simp only [S₀, gramFrameOp, hsc, hcs, map_sum]
    rw [sum_congr rfl fun i _ ↦ (add_sum_erase _ _ (mem_univ i)).symm, sum_add_distrib]
    simp_rw [show ∀ i j, RCLike.re (trace 𝕜 F ((T i ∘ₗ (T i).adjoint) ∘ₗ (T j ∘ₗ (T j).adjoint))) =
      hsNormSq ((T i).adjoint ∘ₗ T j) from fun i j ↦ by
        rw [← re_trace_adj_comp_eq, adjoint_comp, adjoint_adjoint, ← comp_assoc,
          trace_comp_comm' (T j).adjoint]; simp only [comp_assoc]]; rfl
  have hdiag : ∀ i : ι, hsNormSq (gramOp (T i) - LinearMap.id) =
      hsNormSq (gramOp (T i)) - 2 * hsNormSq (T i) + (finrank 𝕜 (H i) : ℝ) := fun i ↦ by
    rw [hsNormSq_selfAdj_sub _ _ (by simp [gramOp, adjoint_comp]) adjoint_id, comp_id, gramOp,
      re_trace_adj_comp_eq (T i), ← re_trace_adj_comp_eq LinearMap.id, adjoint_id, id_comp,
      trace_id, RCLike.natCast_re]
  have hid : hsNormSq (sProj U - S₀) = ((finrank 𝕜 U : ℝ) - ∑ i : ι, (finrank 𝕜 (H i) : ℝ)) +
      (∑ i : ι, hsNormSq (gramOp (T i) - LinearMap.id)) +
      ∑ i : ι, ∑ j ∈ univ.erase i, hsNormSq ((T i).adjoint ∘ₗ T j) := by
    rw [hsNormSq_selfAdj_sub _ _ (adjoint_starProj U) hS_adj, hsNormSq_starProj U, hPUS, htr_S,
      htr_S2]; simp_rw [hdiag, sum_add_distrib, sum_sub_distrib, ← mul_sum]; ring
  have hU_le_R : (finrank 𝕜 U : ℝ) ≤ ∑ i : ι, (finrank 𝕜 (H i) : ℝ) := by
    have h1 : ∀ s : Finset ι, finrank 𝕜 ↥(⨆ i ∈ s, LinearMap.range (T i)) ≤
        ∑ i ∈ s, finrank 𝕜 (LinearMap.range (T i)) := fun s ↦ by
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [sum_insert ha, show (⨆ i ∈ insert a s, LinearMap.range (T i)) =
          LinearMap.range (T a) ⊔ ⨆ i ∈ s, LinearMap.range (T i) by
            simp [mem_insert, iSup_or, iSup_sup_eq]]
        have := finrank_sup_add_finrank_inf_eq (LinearMap.range (T a))
          (⨆ i ∈ s, LinearMap.range (T i)); omega
    exact_mod_cast ((show (⨆ i ∈ (univ : Finset ι), LinearMap.range (T i)) = U by simp [U]) ▸
      h1 univ).trans (sum_le_sum fun i _ ↦ by have := finrank_range_add_finrank_ker (T i); omega)
  have hUN : (finrank 𝕜 U : ℝ) ≤ (finrank 𝕜 F : ℝ) := by exact_mod_cast finrank_le U
  rw [gramDiagDefect, div_le_iff₀ (Nat.cast_pos.mpr hN)] at he
  rw [gramOffDiagDefectSq, div_le_iff₀ (Nat.cast_pos.mpr hN)] at hη
  exact ⟨by linarith [hsNormSq_nonneg (sProj U - S₀)], by linarith [hsNormSq_nonneg (sProj U - S₀)]⟩

private lemma re_trace_proj_gramFrameOp_le (T : ∀ i, H i →ₗ[𝕜] F) (M : Submodule 𝕜 F)
    [CompleteSpace Mᗮ] {e : ℝ} (hN : 0 < finrank 𝕜 F) (he : gramDiagDefect T ≤ e) :
    RCLike.re (trace 𝕜 F (sProj Mᗮ ∘ₗ gramFrameOp T)) ≤
      (∑ i : ι, (finrank 𝕜 (LinearMap.range (sProj Mᗮ ∘ₗ T i)) : ℝ)) +
        sqrt (∑ i : ι, (finrank 𝕜 (LinearMap.range (sProj Mᗮ ∘ₗ T i)) : ℝ)) *
          sqrt ((finrank 𝕜 F : ℝ) * e) := by
  classical
  rw [re_trace_proj_gramFrameOp_eq]
  have hpt : ∀ i : ι, hsNormSq (sProj Mᗮ ∘ₗ T i) ≤ (finrank 𝕜 (LinearMap.range (sProj Mᗮ ∘ₗ T i)) :
      ℝ) + sqrt (finrank 𝕜 (LinearMap.range (sProj Mᗮ ∘ₗ T i)) : ℝ) *
        sqrt (hsNormSq (gramOp (T i) - LinearMap.id)) := fun i ↦ by
    obtain ⟨hQi_rk, hle1⟩ := proj_ker_energy_le M (T i)
    let Ki := ker (sProj Mᗮ ∘ₗ T i); have _ := completeSpace 𝕜 Kiᗮ
    have hTQ : hsNormSq (T i ∘ₗ sProj Kiᗮ) = (finrank 𝕜 Kiᗮ : ℝ) +
        RCLike.re (trace 𝕜 (H i) (sProj Kiᗮ ∘ₗ (gramOp (T i) - LinearMap.id))) := by
      rw [← re_trace_adj_comp_eq, adjoint_comp, adjoint_starProj, trace_comp_comm', comp_assoc,
        show sProj Kiᗮ ∘ₗ sProj Kiᗮ ∘ₗ (T i).adjoint = sProj Kiᗮ ∘ₗ (T i).adjoint by
          rw [← comp_assoc, starProj_comp_self], trace_comp_comm', comp_assoc, comp_sub, comp_id,
        map_sub, map_sub, re_trace_starProj, gramOp]; ring
    have hcs := re_trace_adj_comp_le (sProj Kiᗮ) (gramOp (T i) - LinearMap.id)
    rw [adjoint_starProj, hsNormSq_starProj Kiᗮ, hQi_rk] at hcs; rw [hQi_rk] at hTQ; linarith
  refine (sum_le_sum fun i _ ↦ hpt i).trans ?_; rw [sum_add_distrib]
  have hcs := sum_mul_sq_le_sq_mul_sq univ (fun i : ι ↦
    sqrt (finrank 𝕜 (LinearMap.range (sProj Mᗮ ∘ₗ T i)) : ℝ))
    (fun i : ι ↦ sqrt (hsNormSq (gramOp (T i) - LinearMap.id)))
  simp_rw [sq_sqrt (Nat.cast_nonneg _), sq_sqrt (hsNormSq_nonneg _)] at hcs
  rw [gramDiagDefect, div_le_iff₀ (Nat.cast_pos.mpr hN)] at he
  linarith [(le_sqrt_of_sq_le (hcs.trans (mul_le_mul_of_nonneg_left (he.trans_eq (mul_comm _ _))
    (sum_nonneg fun _ _ ↦ Nat.cast_nonneg _)))).trans_eq
    (sqrt_mul (sum_nonneg fun _ _ ↦ Nat.cast_nonneg _) _)]

/-- **Exposed Hilbert–Schmidt Near-Parseval Frame Corank Bound** on exposed defects. -/
theorem gram_frame_corank_le (T : ∀ i, H i →ₗ[𝕜] F) (M : Submodule 𝕜 F) {δ η e α : ℝ}
    (hN : 0 < finrank 𝕜 F) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (hη0 : 0 ≤ η) (he0 : 0 ≤ e)
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hδ : spanOrthComplShare T M ≤ δ)
    (hη : gramOffDiagDefectSq T ≤ η ^ 2) (he : gramDiagDefect T ≤ e)
    (hQ : have _ : CompleteSpace Mᗮ := completeSpace 𝕜 _
      (∑ i : ι, (finrank 𝕜 (LinearMap.range (Mᗮ.starProjection.toLinearMap ∘ₗ T i)) : ℝ)) ≤
        α * ∑ i : ι, (finrank 𝕜 (H i) : ℝ)) :
    (finrank 𝕜 F : ℝ) - (finrank 𝕜 M : ℝ) ≤
      (1 - δ)⁻¹ * (η + 4 * α + 4 * sqrt e) * (finrank 𝕜 F : ℝ) := by
  classical
  have _ := completeSpace 𝕜 M; have _ := completeSpace 𝕜 Mᗮ; let U := ⨆ i : ι, LinearMap.range (T i)
  have _ := completeSpace 𝕜 U; have _ := completeSpace 𝕜 Uᗮ; let S₀ := gramFrameOp T
  let N : ℝ := finrank 𝕜 F; let k : ℝ := finrank 𝕜 Mᗮ
  have hk_add : (finrank 𝕜 M : ℝ) + k = N := by
    dsimp only [k, N]; exact_mod_cast finrank_add_finrank_orthogonal M
  rw [show (finrank 𝕜 F : ℝ) - (finrank 𝕜 M : ℝ) = k by linarith, mul_assoc, mul_comm (1 - δ)⁻¹,
    ← div_eq_mul_inv, le_div_iff₀ (by linarith)]
  by_cases hbig : 1 ≤ η ∨ (1 / 4 : ℝ) ≤ sqrt e
  · have : 1 ≤ η + 4 * α + 4 * sqrt e := by rcases hbig with h | h <;> linarith [sqrt_nonneg e]
    nlinarith [Nat.cast_nonneg (α := ℝ) (finrank 𝕜 Mᗮ)]
  · push Not at hbig; obtain ⟨hη1, he1⟩ := hbig
    have hlow : (1 - δ) * k ≤ RCLike.re (trace 𝕜 F (sProj Mᗮ ∘ₗ sProj U)) := by
      have htrP : k = RCLike.re (trace 𝕜 F (sProj Mᗮ ∘ₗ sProj U)) +
          hsNormSq (sProj Mᗮ ∘ₗ sProj Uᗮ) := by
        dsimp only [k]
        conv_lhs => rw [← re_trace_starProj Mᗮ, show sProj Mᗮ = sProj Mᗮ ∘ₗ sProj U +
            sProj Mᗮ ∘ₗ sProj Uᗮ from LinearMap.ext fun x ↦ by
              simp only [LinearMap.add_apply, LinearMap.comp_apply, sProj,
                ContinuousLinearMap.coe_coe, U.starProjection_orthogonal_val, map_sub,
                add_sub_cancel], map_add, map_add]
        rw [show hsNormSq (sProj Mᗮ ∘ₗ sProj Uᗮ) = RCLike.re (trace 𝕜 F (sProj Mᗮ ∘ₗ sProj Uᗮ)) by
          rw [← re_trace_adj_comp_eq, adjoint_comp, adjoint_starProj, adjoint_starProj, comp_assoc,
            show sProj Mᗮ ∘ₗ sProj Mᗮ ∘ₗ sProj Uᗮ = sProj Mᗮ ∘ₗ sProj Uᗮ by
              rw [← comp_assoc, starProj_comp_self], trace_comp_comm' (sProj Mᗮ ∘ₗ sProj Uᗮ),
            comp_assoc, starProj_comp_self]]
      rcases Nat.eq_zero_or_pos (finrank 𝕜 Mᗮ) with hk0 | hk_pos
      · have _ : Subsingleton Mᗮ := finrank_zero_iff.mp hk0
        have hP0 : sProj Mᗮ = 0 := LinearMap.ext fun x ↦
          congrArg Subtype.val (Subsingleton.elim (Mᗮ.orthogonalProjectionOnto x) 0)
        simp [k, hk0, hP0]
      · rw [spanOrthComplShare, div_le_iff₀ (Nat.cast_pos.mpr hk_pos)] at hδ; linarith
    have hsplit : RCLike.re (trace 𝕜 F (sProj Mᗮ ∘ₗ sProj U)) =
        RCLike.re (trace 𝕜 F (sProj Mᗮ ∘ₗ S₀)) + RCLike.re (trace 𝕜 F (sProj Mᗮ ∘ₗ (sProj U - S₀)))
      := by rw [comp_sub, map_sub, map_sub]; ring
    obtain ⟨hHS, hR⟩ := hsNormSq_proj_sub_gramFrameOp_bounds T hN he hη
    have hN_nn : 0 ≤ N := Nat.cast_nonneg _
    have hterm2 : RCLike.re (trace 𝕜 F (sProj Mᗮ ∘ₗ (sProj U - S₀))) ≤ (η + sqrt e) * N := by
      have h1 := re_trace_adj_comp_le (sProj Mᗮ) (sProj U - S₀)
      rw [adjoint_starProj, hsNormSq_starProj Mᗮ] at h1
      have hsq : sqrt (e + η ^ 2) ≤ η + sqrt e := sqrt_le_iff.mpr ⟨by linarith [sqrt_nonneg e],
        by nlinarith [sq_sqrt he0, sqrt_nonneg e]⟩
      have hkN : k ≤ N := by linarith [Nat.cast_nonneg (α := ℝ) (finrank 𝕜 M)]
      refine (h1.trans (mul_le_mul (sqrt_le_sqrt hkN) (((sqrt_le_sqrt hHS).trans_eq
        (sqrt_mul hN_nn _)).trans (mul_le_mul_of_nonneg_left hsq (sqrt_nonneg _)))
        (sqrt_nonneg _) (sqrt_nonneg _))).trans_eq
        (by rw [← mul_assoc, mul_self_sqrt hN_nn, mul_comm])
    have ht1 := re_trace_proj_gramFrameOp_le T M hN he
    have he_lt : e < (1 / 16 : ℝ) := by nlinarith [sq_sqrt he0, sqrt_nonneg e]
    let Q := ∑ i : ι, (finrank 𝕜 (LinearMap.range (sProj Mᗮ ∘ₗ T i)) : ℝ)
    have hQ_le : Q ≤ (9 / 4 : ℝ) * α * N := (hQ.trans (mul_le_mul_of_nonneg_left (hR.trans
      ((mul_le_mul_of_nonneg_left (show 1 + e + η ^ 2 ≤ 9 / 4 by nlinarith) hN_nn).trans_eq
        (mul_comm _ _))) hα0)).trans_eq (by ring)
    have hsqrt_Q : sqrt Q * sqrt (N * e) ≤ (3 / 2 : ℝ) * sqrt e * N := by
      rw [sqrt_mul hN_nn]
      refine (mul_le_mul_of_nonneg_right ((sqrt_le_sqrt (show Q ≤ (9 / 4 : ℝ) * N by
        nlinarith)).trans_eq (by rw [sqrt_mul (by norm_num),
          show (9 / 4 : ℝ) = (3 / 2 : ℝ) ^ 2 by norm_num, sqrt_sq (by norm_num)]))
        (mul_nonneg (sqrt_nonneg N) (sqrt_nonneg e))).trans_eq (by
          rw [show (3 / 2 : ℝ) * sqrt N * (sqrt N * sqrt e) =
            (3 / 2 : ℝ) * sqrt e * (sqrt N * sqrt N) by ring, mul_self_sqrt hN_nn])
    nlinarith [sqrt_nonneg e]

/-- **Whitened Hilbert–Schmidt Frame Corank Bound** eliminating diagonal defect ($e = 0$). -/
theorem whitened_frame_corank_le (T : ∀ i, H i →ₗ[𝕜] F) (M : Submodule 𝕜 F) {δ η α : ℝ}
    (hN : 0 < finrank 𝕜 F) (hinj : ∀ i, Function.Injective (T i)) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (hη0 : 0 ≤ η) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hδ : spanOrthComplShare T M ≤ δ)
    (hη : gramOffDiagDefectSq (whitenFrame T) ≤ η ^ 2)
    (hQ : have _ : CompleteSpace Mᗮ := completeSpace 𝕜 _
      (∑ i : ι, (finrank 𝕜 (LinearMap.range (Mᗮ.starProjection.toLinearMap ∘ₗ T i)) : ℝ)) ≤
        α * ∑ i : ι, (finrank 𝕜 (H i) : ℝ)) :
    (finrank 𝕜 F : ℝ) - (finrank 𝕜 M : ℝ) ≤ (1 - δ)⁻¹ * (η + 4 * α) * (finrank 𝕜 F : ℝ) := by
  simpa only [sqrt_zero, mul_zero, add_zero] using gram_frame_corank_le (whitenFrame T) M hN hδ0 hδ1
    hη0 le_rfl hα0 hα1 (by rwa [spanOrthComplShare_whitenFrame]) hη
    (gramDiagDefect_whitenFrame_of_injective T hinj).le
    (by have _ := completeSpace 𝕜 Mᗮ
        refine (le_of_eq (sum_congr rfl fun i _ ↦ congrArg (fun S : Submodule 𝕜 F ↦
          (finrank 𝕜 S : ℝ)) (range_comp_whitenMap _ (T i)))).trans hQ)

/-- When the frame spans `F`, `spanOrthComplShare T M = 0` for every subspace `M`. -/
theorem spanOrthComplShare_eq_zero_of_span_eq_top (T : ∀ i, H i →ₗ[𝕜] F)
    (hspan : (⨆ i : ι, LinearMap.range (T i)) = ⊤) (M : Submodule 𝕜 F) :
    spanOrthComplShare T M = 0 := by
  have _ := completeSpace 𝕜 (⨆ i : ι, LinearMap.range (T i))ᗮ
  have hb : (⨆ i : ι, LinearMap.range (T i))ᗮ = ⊥ := by rw [hspan, top_orthogonal_eq_bot]
  rw [spanOrthComplShare, show (⨆ i : ι, LinearMap.range (T i))ᗮ.starProjection.toLinearMap = 0 by
    ext x; exact (mem_bot 𝕜).mp (hb ▸ (⨆ i, LinearMap.range (T i))ᗮ.starProjection_apply_mem x),
    comp_zero, hsNormSq_zero, zero_div]

/-- When the frame span equals `M` and `0 < finrank 𝕜 Mᗮ`, `spanOrthComplShare T M = 1`. -/
theorem spanOrthComplShare_eq_one_of_span_eq (T : ∀ i, H i →ₗ[𝕜] F) (M : Submodule 𝕜 F)
    (hU : (⨆ i : ι, LinearMap.range (T i)) = M) (hM : 0 < finrank 𝕜 Mᗮ) :
    spanOrthComplShare T M = 1 := by
  have _ := completeSpace 𝕜 Mᗮ; have _ := completeSpace 𝕜 (⨆ i : ι, LinearMap.range (T i))ᗮ
  rw [spanOrthComplShare]; change hsNormSq (sProj Mᗮ ∘ₗ sProj _) / (finrank 𝕜 Mᗮ : ℝ) = 1
  rw [starProj_congr (congrArg (fun S : Submodule 𝕜 F ↦ Sᗮ) hU), starProj_comp_self,
    hsNormSq_starProj, div_self (Nat.cast_ne_zero.mpr hM.ne')]
end MultiBlockWhitening
end GramWhitening
end PaperLib.AlgebraicGeometry.Hermitian

