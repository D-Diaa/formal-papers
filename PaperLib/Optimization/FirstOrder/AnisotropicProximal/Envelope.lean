/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.FirstOrder.AnisotropicProximal.PowerNorm

import PaperLib.Optimization.FirstOrder.ConvexGradient
import Mathlib.Analysis.Calculus.ContDiff.Basic
import TauCeti.Analysis.Convex.Differentiability
import TauCeti.Analysis.Convex.Extrema
import TauCeti.Analysis.Convex.FenchelMoreau

/-!
# Left Anisotropic Moreau Envelope, Proximal Operator, and Anisotropic Descent

This module develops the left anisotropic Moreau envelope `PaperLib.Optimization.anisotropicEnv`,
the anisotropic proximal point operator `PaperLib.Optimization.anisotropicProx`, and the anisotropic
descent property `PaperLib.Optimization.HasAnisotropicDescent` on `EuclideanSpace ℝ (Fin m)` for
proper, lower semicontinuous, convex potentials `ψ : EuclideanSpace ℝ (Fin m) → EReal`
(`InGamma0 ψ`), relative to `PaperLib.Optimization.powerKernel kind p` (`0 < p`, `0 < lam`)
across both `.euclidean` ($\ell^2$) and `.lp` ($\ell^{p+1}$) geometries.

## Main declarations

- `PaperLib.Optimization.anisotropicProxObj`, `PaperLib.Optimization.anisotropicEnv`,
  `PaperLib.Optimization.anisotropicProx`, `PaperLib.Optimization.HasAnisotropicDescent`,
  `PaperLib.Optimization.hasAnisotropicDescent_iff_real`.
- `PaperLib.Optimization.anisotropicEnv_ne_bot`, `PaperLib.Optimization.anisotropicEnv_ne_top`,
  `PaperLib.Optimization.anisotropicProxObj_coercive`,
  `PaperLib.Optimization.existsUnique_isMinOn_anisotropicProxObj`,
  `PaperLib.Optimization.isMinOn_anisotropicProxObj`,
  `PaperLib.Optimization.anisotropicProx_eq_iff`,
  `PaperLib.Optimization.anisotropicEnv_eq_anisotropicProxObj`,
  `PaperLib.Optimization.mem_subdifferential_anisotropicProx_iff`,
  `PaperLib.Optimization.anisotropicProx_eq_sub_iff_mem_subdifferential`,
  `PaperLib.Optimization.convex_epigraph_anisotropicEnv`,
  `PaperLib.Optimization.convexOn_toReal_anisotropicEnv`,
  `PaperLib.Optimization.inGamma0_anisotropicEnv`.
- `PaperLib.Optimization.hasGradientAt_toReal_anisotropicEnv`,
  `PaperLib.Optimization.gradient_toReal_anisotropicEnv`,
  `PaperLib.Optimization.anisotropicProx_eq_sub_smul_powerConjKernelGrad`,
  `PaperLib.Optimization.continuous_gradient_toReal_anisotropicEnv`,
  `PaperLib.Optimization.contDiff_toReal_anisotropicEnv`,
  `PaperLib.Optimization.continuous_anisotropicProx`,
  `PaperLib.Optimization.hasAnisotropicDescent_toReal_anisotropicEnv`,
  `PaperLib.Optimization.iInf_anisotropicEnv`,
  `PaperLib.Optimization.isMinOn_anisotropicEnv_iff`,
  `PaperLib.Optimization.anisotropicProx_eq_self_iff_isMinOn`.
- `PaperLib.Optimization.isCompact_sublevel_of_isBounded_argmin`,
  `PaperLib.Optimization.isBounded_sublevel_of_isBounded_argmin`,
  `PaperLib.Optimization.isBounded_sublevel_anisotropicEnv_of_isBounded_argmin`.
- `PaperLib.Optimization.not_hasAnisotropicDescent_of_lt_inv`.

## References

- R. T. Rockafellar and R. J.-B. Wets, *Variational Analysis*, Springer, 1998,
  doi:10.1007/978-3-642-02431-3.
- H. H. Bauschke and P. L. Combettes, *Convex Analysis and Monotone Operator Theory in Hilbert
  Spaces*, Springer, 2017, doi:10.1007/978-3-319-48311-5.
- H. H. Bauschke, J. Bolte, and M. Teboulle, *A Descent Lemma Beyond Lipschitz Gradient
  Continuity: First-Order Methods Revisited and Applications*, Math. Oper. Res. (2017),
  doi:10.1287/moor.2016.0817.
- R. T. Rockafellar, *Monotone Operators and the Proximal Point Algorithm*, SIAM J. Control Optim.
  14 (1976), 877–898, doi:10.1137/0314056.
-/

public section

open Bornology Filter Set Topology
open VariationalAnalysis (InGamma0)
open PaperLib.Optimization.FirstOrder
open scoped InnerProductSpace

namespace PaperLib.Optimization

/-! ### Left anisotropic Moreau envelope, proximal operator, and anisotropic descent -/

section EnvelopeDefs

variable {m : ℕ}

/-- The anisotropic proximal subproblem objective
`η ↦ ψ η + epiScale (fun z ↦ (powerKernel kind p z : EReal)) lam (y - η)`. -/
noncomputable def anisotropicProxObj (ψ : EuclideanSpace ℝ (Fin m) → EReal)
    (kind : PowerNormKind) (p lam : ℝ) (y η : EuclideanSpace ℝ (Fin m)) : EReal :=
  ψ η + epiScale (fun z ↦ (powerKernel kind p z : EReal)) lam (y - η)

/-- Definitional unfolding of `PaperLib.Optimization.anisotropicProxObj`. -/
theorem anisotropicProxObj_def (ψ : EuclideanSpace ℝ (Fin m) → EReal) (kind : PowerNormKind)
    (p lam : ℝ) (y : EuclideanSpace ℝ (Fin m)) :
    anisotropicProxObj ψ kind p lam y =
      fun η ↦ ψ η + epiScale (fun z ↦ (powerKernel kind p z : EReal)) lam (y - η) := by rfl

@[simp, grind =]
theorem anisotropicProxObj_apply (ψ : EuclideanSpace ℝ (Fin m) → EReal) (kind : PowerNormKind)
    (p lam : ℝ) (y η : EuclideanSpace ℝ (Fin m)) :
    anisotropicProxObj ψ kind p lam y η =
      ψ η + epiScale (fun z ↦ (powerKernel kind p z : EReal)) lam (y - η) := by rfl

/-- When `ψ` never takes `⊥`, `anisotropicProxObj ψ kind p lam y η` never takes `⊥`. -/
theorem anisotropicProxObj_ne_bot {ψ : EuclideanSpace ℝ (Fin m) → EReal} (hψ : ∀ z, ψ z ≠ ⊥)
    (kind : PowerNormKind) (p lam : ℝ) (y η : EuclideanSpace ℝ (Fin m)) :
    anisotropicProxObj ψ kind p lam y η ≠ ⊥ :=
  EReal.add_ne_bot_iff.2 ⟨hψ η, epiScale_ne_bot (fun _ ↦ EReal.coe_ne_bot _) lam (y - η)⟩

/-- The left anisotropic Moreau envelope of `ψ` with step parameter `lam` relative to
`powerKernel kind p`. -/
noncomputable def anisotropicEnv (ψ : EuclideanSpace ℝ (Fin m) → EReal) (kind : PowerNormKind)
    (p lam : ℝ) (y : EuclideanSpace ℝ (Fin m)) : EReal :=
  TauCeti.infimalConv ψ (epiScale (fun z ↦ (powerKernel kind p z : EReal)) lam) y

/-- Definitional unfolding of `PaperLib.Optimization.anisotropicEnv`. -/
theorem anisotropicEnv_def (ψ : EuclideanSpace ℝ (Fin m) → EReal) (kind : PowerNormKind)
    (p lam : ℝ) :
    anisotropicEnv ψ kind p lam =
      TauCeti.infimalConv ψ (epiScale (fun z ↦ (powerKernel kind p z : EReal)) lam) := by rfl

/-- Pointwise evaluation formula for `PaperLib.Optimization.anisotropicEnv`. -/
theorem anisotropicEnv_apply (ψ : EuclideanSpace ℝ (Fin m) → EReal) (kind : PowerNormKind)
    (p lam : ℝ) (y : EuclideanSpace ℝ (Fin m)) :
    anisotropicEnv ψ kind p lam y =
      TauCeti.infimalConv ψ (epiScale (fun z ↦ (powerKernel kind p z : EReal)) lam) y := by rfl

/-- Variational infimum formula for `PaperLib.Optimization.anisotropicEnv`. -/
theorem anisotropicEnv_eq_iInf (ψ : EuclideanSpace ℝ (Fin m) → EReal) (kind : PowerNormKind)
    (p lam : ℝ) (y : EuclideanSpace ℝ (Fin m)) :
    anisotropicEnv ψ kind p lam y = ⨅ η, anisotropicProxObj ψ kind p lam y η :=
  TauCeti.infimalConv_apply ψ (epiScale (fun z ↦ (powerKernel kind p z : EReal)) lam) y

/-- Upper bound on `anisotropicEnv` from any point `η`. -/
theorem anisotropicEnv_le (ψ : EuclideanSpace ℝ (Fin m) → EReal) (kind : PowerNormKind)
    (p lam : ℝ) (y η : EuclideanSpace ℝ (Fin m)) :
    anisotropicEnv ψ kind p lam y ≤ anisotropicProxObj ψ kind p lam y η :=
  TauCeti.infimalConv_le ψ (epiScale (fun z ↦ (powerKernel kind p z : EReal)) lam) y η

/-- Lower-bound characterization for `anisotropicEnv`. -/
theorem le_anisotropicEnv_iff {ψ : EuclideanSpace ℝ (Fin m) → EReal} {kind : PowerNormKind}
    {p lam : ℝ} {y : EuclideanSpace ℝ (Fin m)} {c : EReal} :
    c ≤ anisotropicEnv ψ kind p lam y ↔ ∀ η, c ≤ anisotropicProxObj ψ kind p lam y η :=
  TauCeti.le_infimalConv_iff

private lemma epiScale_powerKernel_zero (kind : PowerNormKind) {p : ℝ} (hp : 0 < p + 1)
    (lam : ℝ) :
    epiScale (fun z : EuclideanSpace ℝ (Fin m) ↦ (powerKernel kind p z : EReal)) lam 0 = 0 := by
  by_cases hlam : 0 < lam
  · rw [epiScale_of_pos _ hlam, smul_zero, powerKernel_zero kind hp, EReal.coe_zero, mul_zero]
  · rw [epiScale_of_nonpos _ (not_lt.1 hlam), TauCeti.erealIndicator_of_mem (mem_singleton 0)]

/-- For `0 < p + 1`, the anisotropic Moreau envelope satisfies
`anisotropicEnv ψ kind p lam y ≤ ψ y`. -/
theorem anisotropicEnv_le_self (ψ : EuclideanSpace ℝ (Fin m) → EReal) (kind : PowerNormKind)
    {p : ℝ} (hp : 0 < p + 1) (lam : ℝ) (y : EuclideanSpace ℝ (Fin m)) :
    anisotropicEnv ψ kind p lam y ≤ ψ y := by
  have hle := anisotropicEnv_le ψ kind p lam y y
  rwa [anisotropicProxObj_apply, sub_self, epiScale_powerKernel_zero kind hp lam, add_zero] at hle

/-- If `yStar` globally minimizes `ψ` and `0 < p + 1`, then
`ψ yStar ≤ anisotropicEnv ψ kind p lam y` for all `y`. -/
theorem anisotropicEnv_ge_of_isMinOn {ψ : EuclideanSpace ℝ (Fin m) → EReal} {kind : PowerNormKind}
    {p : ℝ} (hp : 0 < p + 1) {lam : ℝ} {yStar : EuclideanSpace ℝ (Fin m)}
    (hmin : IsMinOn ψ univ yStar) (y : EuclideanSpace ℝ (Fin m)) :
    ψ yStar ≤ anisotropicEnv ψ kind p lam y := by
  refine le_anisotropicEnv_iff.2 fun η ↦ ?_
  have hψ : ψ yStar ≤ ψ η := hmin (mem_univ η)
  have hker : (0 : EReal) ≤
      epiScale (fun z ↦ (powerKernel kind p z : EReal)) lam (y - η) :=
    epiScale_nonneg (fun z ↦ EReal.coe_nonneg.2 (powerKernel_nonneg kind hp z)) lam (y - η)
  simpa only [anisotropicProxObj_apply, add_zero] using add_le_add hψ hker

/-- If `yStar` globally minimizes `ψ` and `0 < p + 1`, then
`anisotropicEnv ψ kind p lam yStar = ψ yStar`. -/
theorem anisotropicEnv_eq_self_of_isMinOn {ψ : EuclideanSpace ℝ (Fin m) → EReal}
    {kind : PowerNormKind} {p : ℝ} (hp : 0 < p + 1) {lam : ℝ}
    {yStar : EuclideanSpace ℝ (Fin m)} (hmin : IsMinOn ψ univ yStar) :
    anisotropicEnv ψ kind p lam yStar = ψ yStar :=
  le_antisymm (anisotropicEnv_le_self ψ kind hp lam yStar)
    (anisotropicEnv_ge_of_isMinOn hp hmin yStar)

/-- The anisotropic proximal point operator, selecting a global minimizer of
`anisotropicProxObj ψ kind p lam y` when one exists and returning `y` otherwise. -/
noncomputable def anisotropicProx (ψ : EuclideanSpace ℝ (Fin m) → EReal) (kind : PowerNormKind)
    (p lam : ℝ) (y : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin m) := by
  classical exact
    if h : ∃ η, IsMinOn (anisotropicProxObj ψ kind p lam y) univ η then h.choose else y

/-- Definitional unfolding of `PaperLib.Optimization.anisotropicProx`. -/
theorem anisotropicProx_def (ψ : EuclideanSpace ℝ (Fin m) → EReal) (kind : PowerNormKind)
    (p lam : ℝ) (y : EuclideanSpace ℝ (Fin m)) :
    anisotropicProx ψ kind p lam y =
      (by classical exact
        if h : ∃ η, IsMinOn (anisotropicProxObj ψ kind p lam y) univ η then h.choose else y) := by
  rfl

/-- Whenever a minimizer of `anisotropicProxObj ψ kind p lam y` exists,
`anisotropicProx ψ kind p lam y` is a minimizer. -/
theorem isMinOn_anisotropicProxObj_of_exists {ψ : EuclideanSpace ℝ (Fin m) → EReal}
    {kind : PowerNormKind} {p lam : ℝ} {y : EuclideanSpace ℝ (Fin m)}
    (h : ∃ η, IsMinOn (anisotropicProxObj ψ kind p lam y) univ η) :
    IsMinOn (anisotropicProxObj ψ kind p lam y) univ (anisotropicProx ψ kind p lam y) := by
  classical
  simp only [anisotropicProx_def, h, ↓reduceDIte]
  exact h.choose_spec

/-- The anisotropic descent property of Laude and Patrinos for `h : EuclideanSpace ℝ (Fin m) → ℝ`
relative to `powerKernel kind p` with constant `L > 0`. -/
def HasAnisotropicDescent (h : EuclideanSpace ℝ (Fin m) → ℝ) (kind : PowerNormKind)
    (p L : ℝ) : Prop :=
  ContDiff ℝ 1 h ∧ 0 < L ∧
    ∀ y η, (h y : EReal) ≤
      (h η : EReal) +
        epiScale (fun z ↦ (powerKernel kind p z : EReal)) L⁻¹
          (y - η + L⁻¹ • powerConjKernelGrad kind p (gradient h η)) -
        epiScale (fun z ↦ (powerKernel kind p z : EReal)) L⁻¹
          (L⁻¹ • powerConjKernelGrad kind p (gradient h η))

/-- Definitional unfolding of `PaperLib.Optimization.HasAnisotropicDescent`. -/
theorem hasAnisotropicDescent_def (h : EuclideanSpace ℝ (Fin m) → ℝ) (kind : PowerNormKind)
    (p L : ℝ) :
    HasAnisotropicDescent h kind p L =
      (ContDiff ℝ 1 h ∧ 0 < L ∧
        ∀ y η, (h y : EReal) ≤
          (h η : EReal) +
            epiScale (fun z ↦ (powerKernel kind p z : EReal)) L⁻¹
              (y - η + L⁻¹ • powerConjKernelGrad kind p (gradient h η)) -
            epiScale (fun z ↦ (powerKernel kind p z : EReal)) L⁻¹
              (L⁻¹ • powerConjKernelGrad kind p (gradient h η))) := by rfl

/-- Equivalence characterization of `PaperLib.Optimization.HasAnisotropicDescent`. -/
@[grind =]
theorem hasAnisotropicDescent_iff {h : EuclideanSpace ℝ (Fin m) → ℝ} {kind : PowerNormKind}
    {p L : ℝ} :
    HasAnisotropicDescent h kind p L ↔
      ContDiff ℝ 1 h ∧ 0 < L ∧
        ∀ y η, (h y : EReal) ≤
          (h η : EReal) +
            epiScale (fun z ↦ (powerKernel kind p z : EReal)) L⁻¹
              (y - η + L⁻¹ • powerConjKernelGrad kind p (gradient h η)) -
            epiScale (fun z ↦ (powerKernel kind p z : EReal)) L⁻¹
              (L⁻¹ • powerConjKernelGrad kind p (gradient h η)) := by exact Iff.rfl

private lemma inv_rpow_neg_eq_rpow {L p : ℝ} (hL : 0 < L) : (L⁻¹) ^ (-p) = L ^ p := by
  rw [Real.inv_rpow hL.le, Real.rpow_neg hL.le, inv_inv]

/-- Real-valued characterization of `HasAnisotropicDescent` for `0 < p + 1`, using
`(L⁻¹) ^ (-p) = L ^ p`. -/
theorem hasAnisotropicDescent_iff_real {h : EuclideanSpace ℝ (Fin m) → ℝ} {kind : PowerNormKind}
    {p L : ℝ} (hp : 0 < p + 1) :
    HasAnisotropicDescent h kind p L ↔
      ContDiff ℝ 1 h ∧ 0 < L ∧
        ∀ y η, h y ≤ h η +
          L ^ p * powerKernel kind p (y - η + L⁻¹ • powerConjKernelGrad kind p (gradient h η)) -
          L ^ p * powerKernel kind p (L⁻¹ • powerConjKernelGrad kind p (gradient h η)) := by
  rw [hasAnisotropicDescent_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun hL ↦ forall₂_congr fun y η ↦ ?_
  have hL_inv : 0 < L⁻¹ := inv_pos.2 hL
  rw [epiScale_powerKernel kind hp hL_inv, epiScale_powerKernel kind hp hL_inv,
    inv_rpow_neg_eq_rpow hL, ← EReal.coe_add, ← EReal.coe_sub, EReal.coe_le_coe_iff]

end EnvelopeDefs

/-! ### Existence, uniqueness, Fermat inclusion, and envelope convexity -/

section ProxExistenceAndConvexity

variable {m : ℕ}

private lemma exists_affine_minorant {ψ : EuclideanSpace ℝ (Fin m) → EReal} (hψ : InGamma0 ψ) :
    ∃ (a : EuclideanSpace ℝ (Fin m)) (c : ℝ),
      ∀ η, ((⟪a, η⟫_ℝ + c : ℝ) : EReal) ≤ ψ η := by
  obtain ⟨x₀, hx₀⟩ := hψ.exists_ne_top
  have ht : (((ψ x₀).toReal - 1 : ℝ) : EReal) < ψ x₀ :=
    (EReal.coe_lt_coe_iff.2 (sub_one_lt _)).trans_eq (EReal.coe_toReal hx₀ (hψ.ne_bot x₀))
  obtain ⟨ℓ, c, hle, -⟩ :=
    TauCeti.exists_affine_le_of_lt hψ.convex_epigraph hψ.lowerSemicontinuous hψ.ne_bot ht
  refine ⟨(InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m))).symm ℓ, c, fun η ↦ ?_⟩
  simpa only [InnerProductSpace.toDual_symm_apply] using hle η

private lemma exists_norm_le_powerNorm (kind : PowerNormKind) {p : ℝ} (hp : 0 < p) :
    ∃ c₁ > (0 : ℝ), ∀ x : EuclideanSpace ℝ (Fin m), c₁ * ‖x‖ ≤ powerNorm kind p x := by
  rcases le_or_gt 1 p with hp1 | hp_lt
  · obtain ⟨c₁, hc₁, _, _, hbd⟩ := exists_equiv_norm_powerNorm (m := m) kind hp1
    exact ⟨c₁, hc₁, fun x ↦ (hbd x).1⟩
  · refine ⟨1, zero_lt_one, fun x ↦ ?_⟩
    rw [one_mul]
    cases kind
    · rw [powerNorm_euclidean]
    · set N : ℝ := powerNorm .lp p x
      have hN_nn : 0 ≤ N := powerNorm_nonneg .lp p x
      have hp1 : 0 < p + 1 := by linarith
      rcases eq_or_lt_of_le hN_nn with hN0 | hN_pos
      · have hx0 : x = 0 := (powerNorm_eq_zero_iff .lp hp1).1 hN0.symm
        simp [hx0, ← hN0]
      · have hsum_N : ∑ i : Fin m, |x i| ^ (p + 1) = N ^ (p + 1) := by
          rw [← Real.rpow_inv_rpow
            (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (abs_nonneg (x i)) _) hp1.ne',
            ← powerNorm_lp]
        have hcoord : ∀ i : Fin m, |x i| / N ≤ 1 := fun i ↦ by
          refine (div_le_one hN_pos).2 ?_
          have hle : |x i| ^ (p + 1) ≤ N ^ (p + 1) := by
            rw [← hsum_N]
            exact Finset.single_le_sum (fun j _ ↦ Real.rpow_nonneg (abs_nonneg (x j)) _)
              (Finset.mem_univ i)
          exact (Real.rpow_le_rpow_iff (abs_nonneg _) hN_nn hp1).1 hle
        have hdiv : ‖x‖ ^ 2 / N ^ 2 ≤ 1 := by
          have hnorm2 : ‖x‖ ^ 2 = ∑ i : Fin m, |x i| ^ (2 : ℝ) := by
            rw [EuclideanSpace.norm_sq_eq]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Real.norm_eq_abs, Real.rpow_two]
          rw [hnorm2, Finset.sum_div]
          calc ∑ i : Fin m, |x i| ^ (2 : ℝ) / N ^ 2
              = ∑ i : Fin m, (|x i| / N) ^ (2 : ℝ) := Finset.sum_congr rfl fun i _ ↦ by
                  rw [← Real.rpow_two N, Real.div_rpow (abs_nonneg (x i)) hN_pos.le (2 : ℝ)]
            _ ≤ ∑ i : Fin m, (|x i| / N) ^ (p + 1) := Finset.sum_le_sum fun i _ ↦
                  Real.rpow_le_rpow_of_exponent_ge' (div_nonneg (abs_nonneg _) hN_pos.le)
                    (hcoord i) hp1.le (by linarith)
            _ = (∑ i : Fin m, |x i| ^ (p + 1)) / N ^ (p + 1) := by
                  rw [Finset.sum_div]
                  exact Finset.sum_congr rfl fun i _ ↦
                    Real.div_rpow (abs_nonneg (x i)) hN_pos.le (p + 1)
            _ = 1 := by rw [hsum_N, div_self (Real.rpow_pos_of_pos hN_pos (p + 1)).ne']
        have hsq_le : ‖x‖ ^ 2 ≤ N ^ 2 := (div_le_one (sq_pos_of_pos hN_pos)).1 hdiv
        nlinarith [norm_nonneg x]

/-- For `ψ ∈ Γ₀`, `0 < p`, and `0 < lam`, `anisotropicEnv ψ kind p lam y` is never `⊥`. -/
theorem anisotropicEnv_ne_bot {ψ : EuclideanSpace ℝ (Fin m) → EReal} (hψ : InGamma0 ψ)
    (kind : PowerNormKind) {p lam : ℝ} (hp : 0 < p) (hlam : 0 < lam)
    (y : EuclideanSpace ℝ (Fin m)) :
    anisotropicEnv ψ kind p lam y ≠ ⊥ := by
  obtain ⟨a, c, hminor⟩ := exists_affine_minorant hψ
  set K : ℝ := ⟪a, y⟫_ℝ + c - lam * powerConjKernel kind p a
  have hK : (K : EReal) ≤ anisotropicEnv ψ kind p lam y := by
    refine le_anisotropicEnv_iff.2 fun η ↦ ?_
    have hconj := TauCeti.sub_le_fenchelConjugate
      (innerₗ (EuclideanSpace ℝ (Fin m)))
      (fun z ↦ epiScale (fun w ↦ (powerKernel kind p w : EReal)) lam z) (y - η) a
    rw [fenchelConjugate_epiScale _ hlam a, fenchelConjugate_powerKernel kind hp a,
      ← EReal.coe_mul, epiScale_powerKernel kind (by linarith) hlam (y - η),
      innerₗ_apply_apply, ← EReal.coe_sub, EReal.coe_le_coe_iff] at hconj
    have h1 : (K : EReal) ≤ ((⟪a, η⟫_ℝ + c : ℝ) : EReal) +
        epiScale (fun z ↦ (powerKernel kind p z : EReal)) lam (y - η) := by
      rw [epiScale_powerKernel kind (by linarith) hlam (y - η), ← EReal.coe_add,
        EReal.coe_le_coe_iff]
      have hid : ⟪a, y⟫_ℝ - ⟪a, η⟫_ℝ = ⟪y - η, a⟫_ℝ := by
        rw [← inner_sub_right, real_inner_comm]
      dsimp only [K]
      linarith
    exact h1.trans (add_le_add (hminor η) le_rfl)
  exact ne_bot_of_le_ne_bot (EReal.coe_ne_bot K) hK

/-- For `ψ ∈ Γ₀` and `0 < lam`, `anisotropicEnv ψ kind p lam y` is never `⊤`. -/
theorem anisotropicEnv_ne_top {ψ : EuclideanSpace ℝ (Fin m) → EReal} (hψ : InGamma0 ψ)
    (kind : PowerNormKind) (p : ℝ) {lam : ℝ} (hlam : 0 < lam) (y : EuclideanSpace ℝ (Fin m)) :
    anisotropicEnv ψ kind p lam y ≠ ⊤ := by
  obtain ⟨x₀, hx₀⟩ := hψ.exists_ne_top
  refine ne_top_of_le_ne_top ?_ (anisotropicEnv_le ψ kind p lam y x₀)
  rw [anisotropicProxObj_apply, epiScale_of_pos _ hlam]
  exact EReal.add_ne_top hx₀ (EReal.coe_ne_top _)

private lemma exists_gt_anisotropicProxObj_of_norm_gt {ψ : EuclideanSpace ℝ (Fin m) → EReal}
    (hψ : InGamma0 ψ) (kind : PowerNormKind) {p lam : ℝ} (hp : 0 < p) (hlam : 0 < lam)
    (y : EuclideanSpace ℝ (Fin m)) (M : ℝ) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ η : EuclideanSpace ℝ (Fin m), R < ‖η‖ →
      (M : EReal) < anisotropicProxObj ψ kind p lam y η := by
  obtain ⟨a, c, hminor⟩ := exists_affine_minorant hψ
  obtain ⟨c₁, hc₁, hc₁_le⟩ := exists_norm_le_powerNorm (m := m) kind hp
  have hp1 : 0 < p + 1 := by linarith
  set α : ℝ := lam ^ (-p) * (p + 1)⁻¹ * (c₁ / 2) ^ (p + 1)
  have hα : 0 < α :=
    mul_pos (mul_pos (Real.rpow_pos_of_pos hlam _) (inv_pos.2 hp1))
      (Real.rpow_pos_of_pos (half_pos hc₁) _)
  set B : ℝ := max 1 ((‖a‖ + 1) / α)
  have hB : 1 ≤ B := le_max_left _ _
  set R : ℝ := max (2 * ‖y‖) (max (B ^ p⁻¹) (|M - c| + 1))
  have hR_nn : 0 ≤ R := le_trans (mul_nonneg zero_le_two (norm_nonneg y)) (le_max_left _ _)
  refine ⟨R, hR_nn, fun η hη ↦ ?_⟩
  have hη_pos : 0 < ‖η‖ := lt_of_le_of_lt hR_nn hη
  have h2y : 2 * ‖y‖ < ‖η‖ := lt_of_le_of_lt (le_max_left _ _) hη
  have hBp : B ^ p⁻¹ < ‖η‖ := lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) hη
  have hMc : |M - c| + 1 < ‖η‖ :=
    lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right _ _)) hη
  have hhalf_le : ‖η‖ / 2 ≤ ‖y - η‖ := by
    have htri := norm_sub_le (y - η) y
    rw [show y - η - y = -η by abel, norm_neg] at htri
    linarith
  have hker_lb : α * ‖η‖ ^ (p + 1) ≤ lam ^ (-p) * powerKernel kind p (y - η) := by
    have hn_le : (c₁ / 2) * ‖η‖ ≤ powerNorm kind p (y - η) := by
      have h1 := hc₁_le (y - η)
      have h2 : (c₁ / 2) * ‖η‖ ≤ c₁ * ‖y - η‖ := by nlinarith
      exact h2.trans h1
    have hpow := Real.rpow_le_rpow (mul_nonneg (half_pos hc₁).le (norm_nonneg η)) hn_le hp1.le
    rw [Real.mul_rpow (half_pos hc₁).le (norm_nonneg η)] at hpow
    rw [powerKernel_def]
    have hmul := mul_le_mul_of_nonneg_left hpow
      (mul_pos (Real.rpow_pos_of_pos hlam (-p)) (inv_pos.2 hp1)).le
    linarith [show α * ‖η‖ ^ (p + 1) =
      lam ^ (-p) * (p + 1)⁻¹ * ((c₁ / 2) ^ (p + 1) * ‖η‖ ^ (p + 1)) by dsimp only [α]; ring]
  have hηp : B ≤ ‖η‖ ^ p := by
    have hp_le := Real.rpow_le_rpow (Real.rpow_nonneg (by positivity) _) hBp.le hp.le
    rwa [Real.rpow_inv_rpow (by linarith) hp.ne'] at hp_le
  have hα_mul : ‖a‖ + 1 ≤ α * ‖η‖ ^ p := by
    have hba : (‖a‖ + 1) / α ≤ B := le_max_right _ _
    exact (div_le_iff₀' hα).1 (hba.trans hηp)
  have hpow_split : ‖η‖ ^ (p + 1) = ‖η‖ ^ p * ‖η‖ := by
    rw [Real.rpow_add hη_pos, Real.rpow_one]
  have hreal_gt : M < ⟪a, η⟫_ℝ + c + lam ^ (-p) * powerKernel kind p (y - η) := by
    have hcs : -(‖a‖ * ‖η‖) ≤ ⟪a, η⟫_ℝ := by
      have habs := abs_real_inner_le_norm a η
      linarith [(abs_le.1 habs).1]
    have hpow_gt : (‖a‖ + 1) * ‖η‖ ≤ α * ‖η‖ ^ (p + 1) := by
      rw [hpow_split, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right hα_mul hη_pos.le
    linarith [le_abs_self (M - c)]
  have hlt_ereal : (M : EReal) < ((⟪a, η⟫_ℝ + c : ℝ) : EReal) +
      epiScale (fun z ↦ (powerKernel kind p z : EReal)) lam (y - η) := by
    rw [epiScale_powerKernel kind hp1 hlam (y - η), ← EReal.coe_add, EReal.coe_lt_coe_iff]
    exact hreal_gt
  exact hlt_ereal.trans_le (by rw [anisotropicProxObj_apply]; exact add_le_add (hminor η) le_rfl)

/-- Coercivity of the anisotropic proximal subproblem objective `anisotropicProxObj ψ kind p lam y`
for `ψ ∈ Γ₀`, `0 < p`, and `0 < lam`. -/
theorem anisotropicProxObj_coercive {ψ : EuclideanSpace ℝ (Fin m) → EReal} (hψ : InGamma0 ψ)
    (kind : PowerNormKind) {p lam : ℝ} (hp : 0 < p) (hlam : 0 < lam)
    (y : EuclideanSpace ℝ (Fin m)) :
    Tendsto (anisotropicProxObj ψ kind p lam y)
      (cobounded (EuclideanSpace ℝ (Fin m))) (𝓝 ⊤) := by
  rw [tendsto_order]
  refine ⟨fun a ha ↦ ?_, fun a ha ↦ (not_lt_of_ge le_top ha).elim⟩
  have hbound : ∃ M : ℝ, a ≤ (M : EReal) := by
    cases a with
    | bot => exact ⟨0, bot_le⟩
    | coe r => exact ⟨r, le_rfl⟩
    | top => exact (lt_irrefl (⊤ : EReal) ha).elim
  obtain ⟨M, hM⟩ := hbound
  obtain ⟨R, _, hR⟩ := exists_gt_anisotropicProxObj_of_norm_gt hψ kind hp hlam y M
  exact (eventually_cobounded_le_norm (R + 1)).mono fun η hη ↦ hM.trans_lt (hR η (by linarith))

private lemma lowerSemicontinuous_anisotropicProxObj {ψ : EuclideanSpace ℝ (Fin m) → EReal}
    (hψ : InGamma0 ψ) (kind : PowerNormKind) {p lam : ℝ} (hp : 0 < p) (hlam : 0 < lam)
    (y : EuclideanSpace ℝ (Fin m)) :
    LowerSemicontinuous (anisotropicProxObj ψ kind p lam y) := by
  have heq : anisotropicProxObj ψ kind p lam y =
      fun η ↦ ψ η + ((lam ^ (-p) * powerKernel kind p (y - η) : ℝ) : EReal) := by
    ext η
    rw [anisotropicProxObj_apply, epiScale_powerKernel kind (by linarith) hlam (y - η)]
  rw [heq]
  have hcont_ker : Continuous (fun η : EuclideanSpace ℝ (Fin m) ↦
      ((lam ^ (-p) * powerKernel kind p (y - η) : ℝ) : EReal)) := by
    refine continuous_coe_real_ereal.comp (continuous_const.mul ?_)
    exact ((contDiff_powerKernel kind hp).continuous.comp (continuous_const.sub continuous_id))
  exact hψ.lowerSemicontinuous.add' hcont_ker.lowerSemicontinuous
    fun η ↦ EReal.continuousAt_add (.inr (EReal.coe_ne_bot _)) (.inl (hψ.ne_bot η))

/-- Existence and uniqueness of the global minimizer of `anisotropicProxObj ψ kind p lam y` for
`ψ ∈ Γ₀`, `0 < p`, and `0 < lam`. -/
theorem existsUnique_isMinOn_anisotropicProxObj {ψ : EuclideanSpace ℝ (Fin m) → EReal}
    (hψ : InGamma0 ψ) (kind : PowerNormKind) {p lam : ℝ} (hp : 0 < p) (hlam : 0 < lam)
    (y : EuclideanSpace ℝ (Fin m)) :
    ∃! η : EuclideanSpace ℝ (Fin m), IsMinOn (anisotropicProxObj ψ kind p lam y) univ η := by
  obtain ⟨x₀, hx₀⟩ := hψ.exists_ne_top
  have hp1 : 0 < p + 1 := by linarith
  have hobj₀_top : anisotropicProxObj ψ kind p lam y x₀ ≠ ⊤ := by
    rw [anisotropicProxObj_apply, epiScale_powerKernel kind hp1 hlam (y - x₀)]
    exact EReal.add_ne_top hx₀ (EReal.coe_ne_top _)
  set M : ℝ := (anisotropicProxObj ψ kind p lam y x₀).toReal
  have hM : anisotropicProxObj ψ kind p lam y x₀ = (M : EReal) :=
    (EReal.coe_toReal hobj₀_top (anisotropicProxObj_ne_bot hψ.ne_bot kind p lam y x₀)).symm
  obtain ⟨R₀, _hR₀, hgt⟩ := exists_gt_anisotropicProxObj_of_norm_gt hψ kind hp hlam y M
  set R : ℝ := max R₀ ‖x₀‖
  have hx₀_ball : x₀ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin m)) R := by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact le_max_right _ _
  obtain ⟨ηStar, _, hηStar_ball⟩ := LowerSemicontinuousOn.exists_isMinOn
    ⟨x₀, hx₀_ball⟩ (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin m)) R)
    ((lowerSemicontinuous_anisotropicProxObj hψ kind hp hlam y).lowerSemicontinuousOn _)
  have hηStar : IsMinOn (anisotropicProxObj ψ kind p lam y) univ ηStar := fun η _ ↦ by
    by_cases hη : η ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin m)) R
    · exact hηStar_ball hη
    · rw [Metric.mem_closedBall, dist_zero_right, not_le] at hη
      have h1 : anisotropicProxObj ψ kind p lam y ηStar ≤ (M : EReal) :=
        hM ▸ hηStar_ball hx₀_ball
      have h2 : (M : EReal) < anisotropicProxObj ψ kind p lam y η :=
        hgt η (lt_of_le_of_lt (le_max_left _ _) hη)
      exact h1.trans h2.le
  refine ⟨ηStar, hηStar, fun η' hη' ↦ ?_⟩
  by_contra hne
  have heq_val : anisotropicProxObj ψ kind p lam y η' = anisotropicProxObj ψ kind p lam y ηStar :=
    le_antisymm (hη' (mem_univ ηStar)) (hηStar (mem_univ η'))
  have htop_star : anisotropicProxObj ψ kind p lam y ηStar ≠ ⊤ :=
    ne_top_of_le_ne_top hobj₀_top (hηStar (mem_univ x₀))
  have htop_η' : anisotropicProxObj ψ kind p lam y η' ≠ ⊤ := heq_val ▸ htop_star
  have hψ_star_top : ψ ηStar ≠ ⊤ := fun htop ↦ by
    apply htop_star
    rw [anisotropicProxObj_apply, htop, epiScale_powerKernel kind hp1 hlam,
      EReal.top_add_coe]
  have hψ_η'_top : ψ η' ≠ ⊤ := fun htop ↦ by
    apply htop_η'
    rw [anisotropicProxObj_apply, htop, epiScale_powerKernel kind hp1 hlam,
      EReal.top_add_coe]
  set η_mid : EuclideanSpace ℝ (Fin m) := (2⁻¹ : ℝ) • η' + (2⁻¹ : ℝ) • ηStar
  have hψ_mid := TauCeti.le_coe_of_convex_epigraph hψ.convex_epigraph hψ_η'_top hψ_star_top
    (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num)
  have hψ_mid_top : ψ η_mid ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top _) hψ_mid
  have hψ_mid_real : (ψ η_mid).toReal ≤ 2⁻¹ * (ψ η').toReal + 2⁻¹ * (ψ ηStar).toReal := by
    have h := hψ_mid
    rw [← EReal.coe_toReal hψ_mid_top (hψ.ne_bot η_mid), EReal.coe_le_coe_iff] at h
    exact h
  have hdiff_ne : lam⁻¹ • (y - η') ≠ lam⁻¹ • (y - ηStar) := by
    intro h
    apply hne
    have hsub : y - η' = y - ηStar := smul_right_injective _ (inv_ne_zero hlam.ne') h
    exact sub_right_inj.1 hsub
  have hker_strict := (strictConvexOn_powerKernel (m := m) kind hp).2
    (mem_univ (lam⁻¹ • (y - η'))) (mem_univ (lam⁻¹ • (y - ηStar))) hdiff_ne
    (by norm_num : (0 : ℝ) < 2⁻¹) (by norm_num : (0 : ℝ) < 2⁻¹) (by norm_num)
  have hcomb_diff : (2⁻¹ : ℝ) • (lam⁻¹ • (y - η')) + (2⁻¹ : ℝ) • (lam⁻¹ • (y - ηStar)) =
      lam⁻¹ • (y - η_mid) := by
    dsimp only [η_mid]
    rw [smul_sub, smul_sub, smul_sub]
    module
  rw [hcomb_diff] at hker_strict
  have hmid_lt :
      anisotropicProxObj ψ kind p lam y η_mid < anisotropicProxObj ψ kind p lam y ηStar := by
    have hval_star : (anisotropicProxObj ψ kind p lam y ηStar).toReal =
        (ψ ηStar).toReal + lam * powerKernel kind p (lam⁻¹ • (y - ηStar)) := by
      rw [anisotropicProxObj_apply, epiScale_of_pos _ hlam]
      set sStar : ℝ := (ψ ηStar).toReal
      have hs : ψ ηStar = (sStar : EReal) := (EReal.coe_toReal hψ_star_top (hψ.ne_bot ηStar)).symm
      rw [hs, ← EReal.coe_mul, ← EReal.coe_add, EReal.toReal_coe]
    have hval_η' : (anisotropicProxObj ψ kind p lam y η').toReal =
        (ψ η').toReal + lam * powerKernel kind p (lam⁻¹ • (y - η')) := by
      rw [anisotropicProxObj_apply, epiScale_of_pos _ hlam]
      set s' : ℝ := (ψ η').toReal
      have hs : ψ η' = (s' : EReal) := (EReal.coe_toReal hψ_η'_top (hψ.ne_bot η')).symm
      rw [hs, ← EReal.coe_mul, ← EReal.coe_add, EReal.toReal_coe]
    have hval_mid : (anisotropicProxObj ψ kind p lam y η_mid).toReal =
        (ψ η_mid).toReal + lam * powerKernel kind p (lam⁻¹ • (y - η_mid)) := by
      rw [anisotropicProxObj_apply, epiScale_of_pos _ hlam]
      set sMid : ℝ := (ψ η_mid).toReal
      have hs : ψ η_mid = (sMid : EReal) := (EReal.coe_toReal hψ_mid_top (hψ.ne_bot η_mid)).symm
      rw [hs, ← EReal.coe_mul, ← EReal.coe_add, EReal.toReal_coe]
    have hval_eq : (anisotropicProxObj ψ kind p lam y η').toReal =
        (anisotropicProxObj ψ kind p lam y ηStar).toReal := congrArg EReal.toReal heq_val
    have hker_lam : lam * powerKernel kind p (lam⁻¹ • (y - η_mid)) <
        (2⁻¹ : ℝ) * (lam * powerKernel kind p (lam⁻¹ • (y - η'))) +
        (2⁻¹ : ℝ) * (lam * powerKernel kind p (lam⁻¹ • (y - ηStar))) := by
      simp only [smul_eq_mul] at hker_strict
      nlinarith
    have hreal_lt : (anisotropicProxObj ψ kind p lam y η_mid).toReal <
        (anisotropicProxObj ψ kind p lam y ηStar).toReal := by
      linarith
    have htop_mid : anisotropicProxObj ψ kind p lam y η_mid ≠ ⊤ := by
      rw [anisotropicProxObj_apply, epiScale_of_pos _ hlam]
      exact EReal.add_ne_top hψ_mid_top (EReal.coe_ne_top _)
    rw [← EReal.coe_toReal htop_mid (anisotropicProxObj_ne_bot hψ.ne_bot kind p lam y η_mid),
      ← EReal.coe_toReal htop_star (anisotropicProxObj_ne_bot hψ.ne_bot kind p lam y ηStar),
      EReal.coe_lt_coe_iff]
    exact hreal_lt
  exact (not_lt_of_ge (hηStar (mem_univ η_mid))) hmid_lt

/-- `anisotropicProx ψ kind p lam y` globally minimizes `anisotropicProxObj ψ kind p lam y`. -/
theorem isMinOn_anisotropicProxObj {ψ : EuclideanSpace ℝ (Fin m) → EReal} (hψ : InGamma0 ψ)
    (kind : PowerNormKind) {p lam : ℝ} (hp : 0 < p) (hlam : 0 < lam)
    (y : EuclideanSpace ℝ (Fin m)) :
    IsMinOn (anisotropicProxObj ψ kind p lam y) univ (anisotropicProx ψ kind p lam y) :=
  isMinOn_anisotropicProxObj_of_exists
    (existsUnique_isMinOn_anisotropicProxObj hψ kind hp hlam y).exists

/-- Characterization of `η = anisotropicProx ψ kind p lam y` by minimality of
`anisotropicProxObj ψ kind p lam y`. -/
theorem anisotropicProx_eq_iff {ψ : EuclideanSpace ℝ (Fin m) → EReal} (hψ : InGamma0 ψ)
    (kind : PowerNormKind) {p lam : ℝ} (hp : 0 < p) (hlam : 0 < lam)
    {y η : EuclideanSpace ℝ (Fin m)} :
    η = anisotropicProx ψ kind p lam y ↔ IsMinOn (anisotropicProxObj ψ kind p lam y) univ η := by
  constructor
  · rintro rfl
    exact isMinOn_anisotropicProxObj hψ kind hp hlam y
  · intro hmin
    exact (existsUnique_isMinOn_anisotropicProxObj hψ kind hp hlam y).unique
      hmin (isMinOn_anisotropicProxObj hψ kind hp hlam y)

/-- Attainment of the left anisotropic Moreau envelope at `anisotropicProx ψ kind p lam y`. -/
theorem anisotropicEnv_eq_anisotropicProxObj {ψ : EuclideanSpace ℝ (Fin m) → EReal}
    (hψ : InGamma0 ψ) (kind : PowerNormKind) {p lam : ℝ} (hp : 0 < p) (hlam : 0 < lam)
    (y : EuclideanSpace ℝ (Fin m)) :
    anisotropicEnv ψ kind p lam y =
      anisotropicProxObj ψ kind p lam y (anisotropicProx ψ kind p lam y) := by
  refine le_antisymm (anisotropicEnv_le ψ kind p lam y _) ?_
  exact le_anisotropicEnv_iff.2 fun η ↦ isMinOn_anisotropicProxObj hψ kind hp hlam y (mem_univ η)

/-- `ψ (anisotropicProx ψ kind p lam y)` is finite (`≠ ⊤`). -/
theorem apply_anisotropicProx_ne_top {ψ : EuclideanSpace ℝ (Fin m) → EReal} (hψ : InGamma0 ψ)
    (kind : PowerNormKind) {p lam : ℝ} (hp : 0 < p) (hlam : 0 < lam)
    (y : EuclideanSpace ℝ (Fin m)) :
    ψ (anisotropicProx ψ kind p lam y) ≠ ⊤ := by
  intro htop
  have heq := anisotropicEnv_eq_anisotropicProxObj hψ kind hp hlam y
  rw [anisotropicProxObj_apply, htop, epiScale_powerKernel kind (by linarith) hlam,
    EReal.top_add_coe] at heq
  exact anisotropicEnv_ne_top hψ kind p hlam y heq

/-- `ψ (anisotropicProx ψ kind p lam y)` never takes `⊥`. -/
theorem apply_anisotropicProx_ne_bot {ψ : EuclideanSpace ℝ (Fin m) → EReal} (hψ : InGamma0 ψ)
    (kind : PowerNormKind) (p lam : ℝ) (y : EuclideanSpace ℝ (Fin m)) :
    ψ (anisotropicProx ψ kind p lam y) ≠ ⊥ :=
  hψ.ne_bot _

/-- Real-valued attainment formula for `(anisotropicEnv ψ kind p lam y).toReal`. -/
theorem toReal_anisotropicEnv_eq {ψ : EuclideanSpace ℝ (Fin m) → EReal} (hψ : InGamma0 ψ)
    (kind : PowerNormKind) {p lam : ℝ} (hp : 0 < p) (hlam : 0 < lam)
    (y : EuclideanSpace ℝ (Fin m)) :
    (anisotropicEnv ψ kind p lam y).toReal =
      (ψ (anisotropicProx ψ kind p lam y)).toReal +
        lam ^ (-p) * powerKernel kind p (y - anisotropicProx ψ kind p lam y) := by
  have heq := anisotropicEnv_eq_anisotropicProxObj hψ kind hp hlam y
  have htop := apply_anisotropicProx_ne_top hψ kind hp hlam y
  have hbot := apply_anisotropicProx_ne_bot hψ kind p lam y
  rw [anisotropicProxObj_apply, epiScale_powerKernel kind (by linarith) hlam,
    ← EReal.coe_toReal htop hbot, ← EReal.coe_add] at heq
  rw [heq, EReal.toReal_coe]

private lemma hasGradientAt_epiScale_powerKernel (kind : PowerNormKind) {p lam : ℝ} (hp : 0 < p)
    (hlam : 0 < lam) (z : EuclideanSpace ℝ (Fin m)) :
    HasGradientAt (fun w : EuclideanSpace ℝ (Fin m) ↦ lam * powerKernel kind p (lam⁻¹ • w))
      (powerKernelGrad kind p (lam⁻¹ • z)) z := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hlin : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin m) ↦ lam⁻¹ • w)
      (lam⁻¹ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin m))) z :=
    ((hasFDerivAt_id z).const_smul lam⁻¹)
  have hker := (hasGradientAt_powerKernel (m := m) kind hp (lam⁻¹ • z)).hasFDerivAt
  have hcomp := (hker.comp z hlin).const_mul lam
  refine hcomp.congr_fderiv ?_
  ext v
  simp only [smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply, smul_eq_mul, InnerProductSpace.toDual_apply_apply,
    real_inner_smul_right]
  field_simp [hlam.ne']

private lemma convexOn_epiScale_powerKernel (kind : PowerNormKind) {p lam : ℝ} (hp : 0 ≤ p)
    (hlam : 0 < lam) :
    ConvexOn ℝ Set.univ
      (fun w : EuclideanSpace ℝ (Fin m) ↦ lam * powerKernel kind p (lam⁻¹ • w)) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  have hconv := (convexOn_powerKernel (m := m) kind hp).2 (mem_univ (lam⁻¹ • x))
    (mem_univ (lam⁻¹ • y)) ha hb hab
  simp only [smul_eq_mul] at hconv
  have hl : lam⁻¹ • (a • x + b • y) = a • (lam⁻¹ • x) + b • (lam⁻¹ • y) := by
    rw [smul_add, smul_comm lam⁻¹ a, smul_comm lam⁻¹ b]
  rw [hl]
  nlinarith [mul_le_mul_of_nonneg_left hconv hlam.le]

/-- **Fermat optimality characterization of `anisotropicProx`**:
`η = anisotropicProx ψ kind p lam y` iff
`powerKernelGrad kind p (lam⁻¹ • (y - η)) ∈ TauCeti.subdifferential (innerₗ _) ψ η`. -/
theorem mem_subdifferential_anisotropicProx_iff {ψ : EuclideanSpace ℝ (Fin m) → EReal}
    (hψ : InGamma0 ψ) (kind : PowerNormKind) {p lam : ℝ} (hp : 0 < p) (hlam : 0 < lam)
    {y η : EuclideanSpace ℝ (Fin m)} :
    η = anisotropicProx ψ kind p lam y ↔
      powerKernelGrad kind p (lam⁻¹ • (y - η)) ∈
        TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin m))) ψ η := by
  let g : EuclideanSpace ℝ (Fin m) → ℝ :=
    fun z ↦ lam * powerKernel kind p (lam⁻¹ • (y - z))
  have hg_grad (z : EuclideanSpace ℝ (Fin m)) :
      HasGradientAt g (-powerKernelGrad kind p (lam⁻¹ • (y - z))) z := by
    rw [hasGradientAt_iff_hasFDerivAt]
    have hsub : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin m) ↦ y - w)
        (-ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin m))) z :=
      ((hasFDerivAt_const y z).sub (hasFDerivAt_id z)).congr_fderiv (by ext w; simp)
    have hker := (hasGradientAt_epiScale_powerKernel kind hp hlam (y - z)).hasFDerivAt
    refine (hker.comp z hsub).congr_fderiv ?_
    ext w
    simp [InnerProductSpace.toDual_apply_apply]
  constructor
  · intro hη
    have hmin : IsMinOn (anisotropicProxObj ψ kind p lam y) univ η :=
      (anisotropicProx_eq_iff hψ kind hp hlam).1 hη
    have hη_top : ψ η ≠ ⊤ := hη ▸ apply_anisotropicProx_ne_top hψ kind hp hlam y
    set s : Set (EuclideanSpace ℝ (Fin m)) := {z | ψ z ≠ ⊤}
    have hu_conv : ConvexOn ℝ s (fun z ↦ (ψ z).toReal) :=
      TauCeti.convexOn_toReal hψ.convex_epigraph hψ.ne_bot
    have hneg_g : HasFDerivWithinAt (fun z ↦ -g z)
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m))
          (powerKernelGrad kind p (lam⁻¹ • (y - η)))) s η := by
      have hfd := ((hg_grad η).hasFDerivAt).neg
      rw [← map_neg, neg_neg] at hfd
      exact hfd.hasFDerivWithinAt
    have hloc : IsLocalMinOn (fun z ↦ (ψ z).toReal - (-g z)) s η := by
      refine eventually_nhdsWithin_of_forall fun z hz ↦ ?_
      have hle := hmin (mem_univ z)
      change anisotropicProxObj ψ kind p lam y η ≤ anisotropicProxObj ψ kind p lam y z at hle
      set sη : ℝ := (ψ η).toReal
      set sz : ℝ := (ψ z).toReal
      have hsη : ψ η = (sη : EReal) := (EReal.coe_toReal hη_top (hψ.ne_bot η)).symm
      have hsz : ψ z = (sz : EReal) := (EReal.coe_toReal hz (hψ.ne_bot z)).symm
      rw [anisotropicProxObj_apply, anisotropicProxObj_apply, epiScale_of_pos _ hlam,
        epiScale_of_pos _ hlam, hsη, hsz, ← EReal.coe_mul, ← EReal.coe_mul,
        ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff] at hle
      change sη - (-g η) ≤ sz - (-g z)
      simpa only [sub_neg_eq_add] using hle
    have hsup := hu_conv.add_le_of_isLocalMinOn_sub hη_top hneg_g hloc
    refine (TauCeti.mem_subdifferential_iff_forall_toReal_add_le
      (innerₗ (EuclideanSpace ℝ (Fin m))) hψ.ne_bot hη_top).2 fun z hz ↦ ?_
    simpa only [innerₗ_apply_apply, InnerProductSpace.toDual_apply_apply, real_inner_comm] using
      hsup z hz
  · intro hsub
    refine (anisotropicProx_eq_iff hψ kind hp hlam).2 (isMinOn_univ_iff.2 fun η' ↦ ?_)
    rcases eq_or_ne (ψ η') ⊤ with htop | htop
    · rw [anisotropicProxObj_apply, anisotropicProxObj_apply, htop,
        epiScale_powerKernel kind (by linarith) hlam (y - η'), EReal.top_add_coe]
      exact le_top
    have hη_top := TauCeti.ne_top_of_mem_subdifferential _ hsub
    have hψ_le := TauCeti.toReal_add_le_toReal_of_mem_subdifferential _ hsub htop
    rw [innerₗ_apply_apply, real_inner_comm] at hψ_le
    have hg_conv : ConvexOn ℝ Set.univ g := by
      refine ⟨convex_univ, fun x _ y' _ a b ha hb hab ↦ ?_⟩
      simp only [smul_eq_mul]
      have hcomb : y - (a • x + b • y') = a • (y - x) + b • (y - y') := by
        rw [smul_sub, smul_sub]
        conv_lhs => rw [← one_smul ℝ y, ← hab, add_smul]
        abel
      have hc := (convexOn_epiScale_powerKernel kind hp.le hlam).2
        (mem_univ (y - x)) (mem_univ (y - y')) ha hb hab
      simp only [smul_eq_mul] at hc
      change lam * powerKernel kind p (lam⁻¹ • (y - (a • x + b • y'))) ≤ _
      rw [hcomb]
      exact hc
    have hg_le := hg_conv.inner_gradient_sub_le (hg_grad η).differentiableAt η'
    rw [(hg_grad η).gradient, inner_neg_left] at hg_le
    set sη : ℝ := (ψ η).toReal
    set sη' : ℝ := (ψ η').toReal
    have hsη : ψ η = (sη : EReal) := (EReal.coe_toReal hη_top (hψ.ne_bot η)).symm
    have hsη' : ψ η' = (sη' : EReal) := (EReal.coe_toReal htop (hψ.ne_bot η')).symm
    rw [anisotropicProxObj_apply, anisotropicProxObj_apply, epiScale_of_pos _ hlam,
      epiScale_of_pos _ hlam, hsη, hsη', ← EReal.coe_mul, ← EReal.coe_mul,
      ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff]
    change sη + g η ≤ sη' + g η'
    linarith

/-- Euler–Lagrange subdifferential inclusion at `anisotropicProx ψ kind p lam y`. -/
theorem powerKernelGrad_anisotropicProx_mem_subdifferential
    {ψ : EuclideanSpace ℝ (Fin m) → EReal} (hψ : InGamma0 ψ) (kind : PowerNormKind)
    {p lam : ℝ} (hp : 0 < p) (hlam : 0 < lam) (y : EuclideanSpace ℝ (Fin m)) :
    powerKernelGrad kind p (lam⁻¹ • (y - anisotropicProx ψ kind p lam y)) ∈
      TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin m))) ψ
        (anisotropicProx ψ kind p lam y) :=
  (mem_subdifferential_anisotropicProx_iff hψ kind hp hlam).1 rfl

/-- Equivalent subgradient equation for `anisotropicProx`:
`η = anisotropicProx ψ kind p lam y ↔ ∃ v ∈ ∂ψ(η), η = y - lam • powerConjKernelGrad kind p v`. -/
theorem anisotropicProx_eq_sub_iff_mem_subdifferential {ψ : EuclideanSpace ℝ (Fin m) → EReal}
    (hψ : InGamma0 ψ) (kind : PowerNormKind) {p lam : ℝ} (hp : 0 < p) (hlam : 0 < lam)
    {y η : EuclideanSpace ℝ (Fin m)} :
    η = anisotropicProx ψ kind p lam y ↔
      ∃ v ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin m))) ψ η,
        η = y - lam • powerConjKernelGrad kind p v := by
  rw [mem_subdifferential_anisotropicProx_iff hψ kind hp hlam]
  constructor
  · intro hv
    refine ⟨powerKernelGrad kind p (lam⁻¹ • (y - η)), hv, ?_⟩
    rw [powerConjKernelGrad_comp_powerKernelGrad kind hp, smul_inv_smul₀ hlam.ne']
    abel
  · rintro ⟨v, hv, rfl⟩
    have hdiff : lam⁻¹ • (y - (y - lam • powerConjKernelGrad kind p v)) =
        powerConjKernelGrad kind p v := by
      rw [sub_sub_cancel, inv_smul_smul₀ hlam.ne']
    rwa [hdiff, powerKernelGrad_comp_powerConjKernelGrad kind hp]

/-- Epigraphical convexity of the left anisotropic Moreau envelope `anisotropicEnv`. -/
theorem convex_epigraph_anisotropicEnv {ψ : EuclideanSpace ℝ (Fin m) → EReal} (hψ : InGamma0 ψ)
    (kind : PowerNormKind) {p lam : ℝ} (hp : 0 ≤ p) (hlam : 0 < lam) :
    Convex ℝ {q : EuclideanSpace ℝ (Fin m) × ℝ | anisotropicEnv ψ kind p lam q.1 ≤ q.2} := by
  refine TauCeti.convex_epigraph_infimalConv hψ.ne_bot
    (epiScale_ne_bot (fun _ ↦ EReal.coe_ne_bot _) lam) hψ.convex_epigraph ?_
  exact (inGamma0_epiScale (inGamma0_powerKernel kind hp) hlam).convex_epigraph

/-- Real-valued global convexity of `y ↦ (anisotropicEnv ψ kind p lam y).toReal`. -/
theorem convexOn_toReal_anisotropicEnv {ψ : EuclideanSpace ℝ (Fin m) → EReal} (hψ : InGamma0 ψ)
    (kind : PowerNormKind) {p lam : ℝ} (hp : 0 < p) (hlam : 0 < lam) :
    ConvexOn ℝ Set.univ (fun y ↦ (anisotropicEnv ψ kind p lam y).toReal) := by
  have hdom : {y : EuclideanSpace ℝ (Fin m) | anisotropicEnv ψ kind p lam y ≠ ⊤} = Set.univ :=
    Set.eq_univ_of_forall (anisotropicEnv_ne_top hψ kind p hlam)
  exact hdom ▸ TauCeti.convexOn_toReal (convex_epigraph_anisotropicEnv hψ kind hp.le hlam)
    (anisotropicEnv_ne_bot hψ kind hp hlam)

/-- The left anisotropic Moreau envelope `anisotropicEnv ψ kind p lam` belongs to `Γ₀`. -/
theorem inGamma0_anisotropicEnv {ψ : EuclideanSpace ℝ (Fin m) → EReal} (hψ : InGamma0 ψ)
    (kind : PowerNormKind) {p lam : ℝ} (hp : 0 < p) (hlam : 0 < lam) :
    InGamma0 (anisotropicEnv ψ kind p lam) := by
  have hcont_real : Continuous (fun y ↦ (anisotropicEnv ψ kind p lam y).toReal) :=
    continuousOn_univ.1 ((convexOn_toReal_anisotropicEnv hψ kind hp hlam).continuousOn isOpen_univ)
  have heq : anisotropicEnv ψ kind p lam =
      fun y ↦ ((anisotropicEnv ψ kind p lam y).toReal : EReal) :=
    funext fun y ↦ (EReal.coe_toReal (anisotropicEnv_ne_top hψ kind p hlam y)
      (anisotropicEnv_ne_bot hψ kind hp hlam y)).symm
  refine ⟨⟨anisotropicEnv_ne_bot hψ kind hp hlam, 0, anisotropicEnv_ne_top hψ kind p hlam 0⟩,
    ?_, convex_epigraph_anisotropicEnv hψ kind hp.le hlam⟩
  rw [heq]
  exact (continuous_coe_real_ereal.comp hcont_real).lowerSemicontinuous

end ProxExistenceAndConvexity

/-! ### Envelope differentiability, continuity, anisotropic descent, and minimizers -/

section EnvelopeGradAndDescent

variable {m : ℕ}

/-- **Exact Fréchet gradient of `anisotropicEnv`**: for `ψ ∈ Γ₀`, `0 < p`, and `0 < lam`,
`y ↦ (anisotropicEnv ψ kind p lam y).toReal` has gradient
`powerKernelGrad kind p (lam⁻¹ • (y - anisotropicProx ψ kind p lam y))` at every `y`. -/
theorem hasGradientAt_toReal_anisotropicEnv {ψ : EuclideanSpace ℝ (Fin m) → EReal}
    (hψ : InGamma0 ψ) (kind : PowerNormKind) {p lam : ℝ} (hp : 0 < p) (hlam : 0 < lam)
    (y : EuclideanSpace ℝ (Fin m)) :
    HasGradientAt (fun z ↦ (anisotropicEnv ψ kind p lam z).toReal)
      (powerKernelGrad kind p (lam⁻¹ • (y - anisotropicProx ψ kind p lam y))) y := by
  set η := anisotropicProx ψ kind p lam y
  set v := powerKernelGrad kind p (lam⁻¹ • (y - η))
  have hv_sub : v ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin m))) ψ η :=
    powerKernelGrad_anisotropicProx_mem_subdifferential hψ kind hp hlam y
  let φ_lam : EuclideanSpace ℝ (Fin m) → ℝ :=
    fun w ↦ lam * powerKernel kind p (lam⁻¹ • w)
  have hφ_grad : HasGradientAt (fun z ↦ φ_lam (z - η)) v y := by
    rw [hasGradientAt_iff_hasFDerivAt]
    have hshift : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin m) ↦ z - η)
        (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin m))) y :=
      (hasFDerivAt_id y).sub_const η
    have hbase := (hasGradientAt_epiScale_powerKernel (m := m) kind hp hlam (y - η)).hasFDerivAt
    simpa only [φ_lam, Function.comp_def, ContinuousLinearMap.comp_id] using hbase.comp y hshift
  have hlo (y' : EuclideanSpace ℝ (Fin m)) :
      (anisotropicEnv ψ kind p lam y).toReal + ⟪v, y' - y⟫_ℝ ≤
        (anisotropicEnv ψ kind p lam y').toReal := by
    have hle_all : ∀ η' : EuclideanSpace ℝ (Fin m),
        (((anisotropicEnv ψ kind p lam y).toReal + ⟪v, y' - y⟫_ℝ : ℝ) : EReal) ≤
          anisotropicProxObj ψ kind p lam y' η' := fun η' ↦ by
      rcases eq_or_ne (ψ η') ⊤ with htop | htop
      · rw [anisotropicProxObj_apply, htop, epiScale_powerKernel kind (by linarith) hlam,
          EReal.top_add_coe]
        exact le_top
      have hψ_sub := TauCeti.toReal_add_le_toReal_of_mem_subdifferential _ hv_sub htop
      rw [innerₗ_apply_apply, real_inner_comm] at hψ_sub
      have hφ_sub := (convexOn_epiScale_powerKernel (m := m) kind hp.le hlam).inner_gradient_sub_le
        (hasGradientAt_epiScale_powerKernel kind hp hlam (y - η)).differentiableAt (y' - η')
      rw [(hasGradientAt_epiScale_powerKernel kind hp hlam (y - η)).gradient] at hφ_sub
      have he_y : (anisotropicEnv ψ kind p lam y).toReal = (ψ η).toReal + φ_lam (y - η) := by
        set sη : ℝ := (ψ η).toReal
        have hsη : ψ η = (sη : EReal) :=
          (EReal.coe_toReal (apply_anisotropicProx_ne_top hψ kind hp hlam y)
            (apply_anisotropicProx_ne_bot hψ kind p lam y)).symm
        rw [anisotropicEnv_eq_anisotropicProxObj hψ kind hp hlam y, anisotropicProxObj_apply,
          epiScale_of_pos _ hlam, hsη, ← EReal.coe_mul, ← EReal.coe_add, EReal.toReal_coe]
      have hlin : ⟪v, η' - η⟫_ℝ + ⟪v, (y' - η') - (y - η)⟫_ℝ = ⟪v, y' - y⟫_ℝ := by
        rw [← inner_add_right, show (η' - η) + ((y' - η') - (y - η)) = y' - y by abel]
      set sη' : ℝ := (ψ η').toReal
      have hsη' : ψ η' = (sη' : EReal) := (EReal.coe_toReal htop (hψ.ne_bot η')).symm
      rw [anisotropicProxObj_apply, epiScale_of_pos _ hlam, hsη', ← EReal.coe_mul, ← EReal.coe_add,
        EReal.coe_le_coe_iff]
      change _ ≤ sη' + φ_lam (y' - η')
      linarith
    have he_le := le_anisotropicEnv_iff.2 hle_all
    rwa [← EReal.coe_toReal (anisotropicEnv_ne_top hψ kind p hlam y')
      (anisotropicEnv_ne_bot hψ kind hp hlam y'), EReal.coe_le_coe_iff] at he_le
  have hhi (y' : EuclideanSpace ℝ (Fin m)) :
      (anisotropicEnv ψ kind p lam y').toReal ≤
        (anisotropicEnv ψ kind p lam y).toReal + φ_lam (y' - η) - φ_lam (y - η) := by
    have h1 := anisotropicEnv_le ψ kind p lam y' η
    have hη_top := apply_anisotropicProx_ne_top hψ kind hp hlam y
    have hη_bot := apply_anisotropicProx_ne_bot hψ kind p lam y
    set sη : ℝ := (ψ η).toReal
    have hsη : ψ η = (sη : EReal) := (EReal.coe_toReal hη_top hη_bot).symm
    set ey' : ℝ := (anisotropicEnv ψ kind p lam y').toReal
    have hey' : anisotropicEnv ψ kind p lam y' = (ey' : EReal) :=
      (EReal.coe_toReal (anisotropicEnv_ne_top hψ kind p hlam y')
        (anisotropicEnv_ne_bot hψ kind hp hlam y')).symm
    rw [anisotropicProxObj_apply, epiScale_of_pos _ hlam, hsη, hey', ← EReal.coe_mul,
      ← EReal.coe_add, EReal.coe_le_coe_iff] at h1
    have he_y : (anisotropicEnv ψ kind p lam y).toReal = (ψ η).toReal + φ_lam (y - η) := by
      rw [anisotropicEnv_eq_anisotropicProxObj hψ kind hp hlam y, anisotropicProxObj_apply,
        epiScale_of_pos _ hlam, hsη, ← EReal.coe_mul, ← EReal.coe_add, EReal.toReal_coe]
      rfl
    change ey' ≤ sη + φ_lam (y' - η) at h1
    linarith
  rw [hasGradientAt_iff_hasFDerivAt]
  refine HasFDerivAt.of_isLittleO (Asymptotics.IsLittleO.of_bound fun ε hε ↦ ?_)
  filter_upwards [(hasGradientAt_iff_isLittleO.1 hφ_grad).bound hε] with y' hy'
  simp only [Real.norm_eq_abs, InnerProductSpace.toDual_apply_apply] at hy' ⊢
  have h0 : 0 ≤ (anisotropicEnv ψ kind p lam y').toReal - (anisotropicEnv ψ kind p lam y).toReal -
      ⟪v, y' - y⟫_ℝ := by linarith [hlo y']
  have h1 : (anisotropicEnv ψ kind p lam y').toReal - (anisotropicEnv ψ kind p lam y).toReal -
      ⟪v, y' - y⟫_ℝ ≤ φ_lam (y' - η) - φ_lam (y - η) - ⟪v, y' - y⟫_ℝ := by linarith [hhi y']
  rw [abs_of_nonneg h0]
  exact h1.trans (le_trans (le_abs_self _) hy')

/-- Exact `gradient` formula for `(anisotropicEnv ψ kind p lam ·).toReal`. -/
theorem gradient_toReal_anisotropicEnv {ψ : EuclideanSpace ℝ (Fin m) → EReal} (hψ : InGamma0 ψ)
    (kind : PowerNormKind) {p lam : ℝ} (hp : 0 < p) (hlam : 0 < lam)
    (y : EuclideanSpace ℝ (Fin m)) :
    gradient (fun z ↦ (anisotropicEnv ψ kind p lam z).toReal) y =
      powerKernelGrad kind p (lam⁻¹ • (y - anisotropicProx ψ kind p lam y)) :=
  (hasGradientAt_toReal_anisotropicEnv hψ kind hp hlam y).gradient

/-- Inversion identity expressing `anisotropicProx` in terms of the envelope gradient:
`anisotropicProx ψ kind p lam y = y - lam • powerConjKernelGrad kind p (gradient ... y)`. -/
theorem anisotropicProx_eq_sub_smul_powerConjKernelGrad {ψ : EuclideanSpace ℝ (Fin m) → EReal}
    (hψ : InGamma0 ψ) (kind : PowerNormKind) {p lam : ℝ} (hp : 0 < p) (hlam : 0 < lam)
    (y : EuclideanSpace ℝ (Fin m)) :
    anisotropicProx ψ kind p lam y =
      y - lam • powerConjKernelGrad kind p
        (gradient (fun z ↦ (anisotropicEnv ψ kind p lam z).toReal) y) := by
  rw [gradient_toReal_anisotropicEnv hψ kind hp hlam y,
    powerConjKernelGrad_comp_powerKernelGrad kind hp, smul_inv_smul₀ hlam.ne']
  abel

/-- Continuity of the envelope gradient
`gradient (fun z ↦ (anisotropicEnv ψ kind p lam z).toReal)`. -/
theorem continuous_gradient_toReal_anisotropicEnv {ψ : EuclideanSpace ℝ (Fin m) → EReal}
    (hψ : InGamma0 ψ) (kind : PowerNormKind) {p lam : ℝ} (hp : 0 < p) (hlam : 0 < lam) :
    Continuous (gradient (fun z ↦ (anisotropicEnv ψ kind p lam z).toReal)) :=
  continuous_of_convexOn_of_hasGradientAt (convexOn_toReal_anisotropicEnv hψ kind hp hlam)
    fun x ↦ by
      rw [gradient_toReal_anisotropicEnv hψ kind hp hlam x]
      exact hasGradientAt_toReal_anisotropicEnv hψ kind hp hlam x

/-- `C¹` smoothness of `z ↦ (anisotropicEnv ψ kind p lam z).toReal`. -/
theorem contDiff_toReal_anisotropicEnv {ψ : EuclideanSpace ℝ (Fin m) → EReal} (hψ : InGamma0 ψ)
    (kind : PowerNormKind) {p lam : ℝ} (hp : 0 < p) (hlam : 0 < lam) :
    ContDiff ℝ 1 (fun z ↦ (anisotropicEnv ψ kind p lam z).toReal) := by
  rw [contDiff_one_iff_fderiv]
  refine ⟨fun z ↦ (hasGradientAt_toReal_anisotropicEnv hψ kind hp hlam z).differentiableAt, ?_⟩
  have heq : fderiv ℝ (fun z ↦ (anisotropicEnv ψ kind p lam z).toReal) =
      fun z ↦ InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m))
        (gradient (fun w ↦ (anisotropicEnv ψ kind p lam w).toReal) z) := by
    ext z v
    rw [(hasGradientAt_toReal_anisotropicEnv hψ kind hp hlam z).hasFDerivAt.fderiv,
      gradient_toReal_anisotropicEnv hψ kind hp hlam z]
  rw [heq]
  exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m))).continuous.comp
    (continuous_gradient_toReal_anisotropicEnv hψ kind hp hlam)

/-- Continuity of the anisotropic proximal operator `anisotropicProx ψ kind p lam`. -/
theorem continuous_anisotropicProx {ψ : EuclideanSpace ℝ (Fin m) → EReal} (hψ : InGamma0 ψ)
    (kind : PowerNormKind) {p lam : ℝ} (hp : 0 < p) (hlam : 0 < lam) :
    Continuous (anisotropicProx ψ kind p lam) := by
  have heq : anisotropicProx ψ kind p lam =
      fun y ↦ y - lam • powerConjKernelGrad kind p
        (gradient (fun z ↦ (anisotropicEnv ψ kind p lam z).toReal) y) :=
    funext (anisotropicProx_eq_sub_smul_powerConjKernelGrad hψ kind hp hlam)
  rw [heq]
  exact continuous_id.sub
    (((continuous_powerConjKernelGrad kind hp).comp
      (continuous_gradient_toReal_anisotropicEnv hψ kind hp hlam)).const_smul lam)

/-- **Anisotropic descent property of the envelope**: for `ψ ∈ Γ₀`, `0 < p`, and `0 < lam`,
`y ↦ (anisotropicEnv ψ kind p lam y).toReal` satisfies `HasAnisotropicDescent` with `L = lam⁻¹`. -/
theorem hasAnisotropicDescent_toReal_anisotropicEnv {ψ : EuclideanSpace ℝ (Fin m) → EReal}
    (hψ : InGamma0 ψ) (kind : PowerNormKind) {p lam : ℝ} (hp : 0 < p) (hlam : 0 < lam) :
    HasAnisotropicDescent (fun y ↦ (anisotropicEnv ψ kind p lam y).toReal) kind p lam⁻¹ := by
  refine ⟨contDiff_toReal_anisotropicEnv hψ kind hp hlam, inv_pos.2 hlam, fun y η ↦ ?_⟩
  set zStar := anisotropicProx ψ kind p lam η
  have hz : (lam⁻¹)⁻¹ • powerConjKernelGrad kind p
      (gradient (fun z ↦ (anisotropicEnv ψ kind p lam z).toReal) η) = η - zStar := by
    have hp_eq : zStar = η - lam • powerConjKernelGrad kind p
        (gradient (fun z ↦ (anisotropicEnv ψ kind p lam z).toReal) η) :=
      anisotropicProx_eq_sub_smul_powerConjKernelGrad hψ kind hp hlam η
    rw [inv_inv, hp_eq, sub_sub_cancel]
  rw [hz, inv_inv, show y - η + (η - zStar) = y - zStar by abel,
    EReal.coe_toReal (anisotropicEnv_ne_top hψ kind p hlam η)
      (anisotropicEnv_ne_bot hψ kind hp hlam η),
    anisotropicEnv_eq_anisotropicProxObj hψ kind hp hlam η, anisotropicProxObj_apply,
    epiScale_of_pos _ hlam, add_right_comm, ← EReal.coe_mul, EReal.add_sub_cancel_right]
  refine le_trans ?_ (anisotropicEnv_le ψ kind p lam y zStar)
  rw [EReal.coe_toReal (anisotropicEnv_ne_top hψ kind p hlam y)
    (anisotropicEnv_ne_bot hψ kind hp hlam y)]

/-- Global infimum preservation: `⨅ y, anisotropicEnv ψ kind p lam y = ⨅ y, ψ y`. -/
theorem iInf_anisotropicEnv (ψ : EuclideanSpace ℝ (Fin m) → EReal) (kind : PowerNormKind)
    {p : ℝ} (hp : 0 < p + 1) (lam : ℝ) :
    (⨅ y, anisotropicEnv ψ kind p lam y) = ⨅ y, ψ y := by
  refine le_antisymm (iInf_mono fun y ↦ anisotropicEnv_le_self ψ kind hp lam y) ?_
  refine le_iInf fun y ↦ le_anisotropicEnv_iff.2 fun η ↦ ?_
  exact (iInf_le ψ η).trans (le_add_of_nonneg_right
    (epiScale_nonneg (fun z ↦ EReal.coe_nonneg.2 (powerKernel_nonneg kind hp z)) lam (y - η)))

/-- Global minimizer preservation for the extended-real anisotropic Moreau envelope. -/
theorem isMinOn_anisotropicEnv_iff {ψ : EuclideanSpace ℝ (Fin m) → EReal} (hψ : InGamma0 ψ)
    (kind : PowerNormKind) {p lam : ℝ} (hp : 0 < p) (hlam : 0 < lam)
    {yStar : EuclideanSpace ℝ (Fin m)} :
    IsMinOn (anisotropicEnv ψ kind p lam) univ yStar ↔ IsMinOn ψ univ yStar := by
  have hp1 : 0 < p + 1 := by linarith
  have hreal_iff : IsMinOn (anisotropicEnv ψ kind p lam) univ yStar ↔
      IsMinOn (fun z ↦ (anisotropicEnv ψ kind p lam z).toReal) univ yStar := by
    simp only [isMinOn_univ_iff]
    refine forall_congr' fun z ↦ ?_
    set a : ℝ := (anisotropicEnv ψ kind p lam yStar).toReal
    set b : ℝ := (anisotropicEnv ψ kind p lam z).toReal
    have ha : anisotropicEnv ψ kind p lam yStar = (a : EReal) :=
      (EReal.coe_toReal (anisotropicEnv_ne_top hψ kind p hlam yStar)
        (anisotropicEnv_ne_bot hψ kind hp hlam yStar)).symm
    have hb : anisotropicEnv ψ kind p lam z = (b : EReal) :=
      (EReal.coe_toReal (anisotropicEnv_ne_top hψ kind p hlam z)
        (anisotropicEnv_ne_bot hψ kind hp hlam z)).symm
    rw [ha, hb, EReal.coe_le_coe_iff]
  constructor
  · intro hmin
    have hgrad_raw := (isMinOn_iff_gradient_eq_zero_of_convexOn
      (convexOn_toReal_anisotropicEnv hψ kind hp hlam)
      (hasGradientAt_toReal_anisotropicEnv hψ kind hp hlam) yStar).1 (hreal_iff.1 hmin)
    have hgrad0 : gradient (fun z ↦ (anisotropicEnv ψ kind p lam z).toReal) yStar = 0 := by
      rwa [gradient_toReal_anisotropicEnv hψ kind hp hlam yStar]
    have hprox_self : anisotropicProx ψ kind p lam yStar = yStar := by
      rw [anisotropicProx_eq_sub_smul_powerConjKernelGrad hψ kind hp hlam yStar, hgrad0,
        powerConjKernelGrad_zero, smul_zero, sub_zero]
    have h0sub : (0 : EuclideanSpace ℝ (Fin m)) ∈
        TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin m))) ψ yStar := by
      have hmem := powerKernelGrad_anisotropicProx_mem_subdifferential hψ kind hp hlam yStar
      rwa [hprox_self, sub_self, smul_zero, powerKernelGrad_zero] at hmem
    exact (VariationalAnalysis.zero_mem_subdifferential_iff_isMinOn
      (innerₗ (EuclideanSpace ℝ (Fin m))) hψ.isProperPotential).1 h0sub
  · intro hmin
    rw [isMinOn_univ_iff]
    intro z
    rw [anisotropicEnv_eq_self_of_isMinOn hp1 hmin]
    exact anisotropicEnv_ge_of_isMinOn hp1 hmin z

/-- Global minimizer preservation for the real-valued anisotropic Moreau envelope. -/
theorem isMinOn_toReal_anisotropicEnv_iff {ψ : EuclideanSpace ℝ (Fin m) → EReal} (hψ : InGamma0 ψ)
    (kind : PowerNormKind) {p lam : ℝ} (hp : 0 < p) (hlam : 0 < lam)
    {yStar : EuclideanSpace ℝ (Fin m)} :
    IsMinOn (fun z ↦ (anisotropicEnv ψ kind p lam z).toReal) univ yStar ↔ IsMinOn ψ univ yStar := by
  rw [← isMinOn_anisotropicEnv_iff hψ kind hp hlam]
  simp only [isMinOn_univ_iff]
  refine forall_congr' fun z ↦ ?_
  set a : ℝ := (anisotropicEnv ψ kind p lam yStar).toReal
  set b : ℝ := (anisotropicEnv ψ kind p lam z).toReal
  have ha : anisotropicEnv ψ kind p lam yStar = (a : EReal) :=
    (EReal.coe_toReal (anisotropicEnv_ne_top hψ kind p hlam yStar)
      (anisotropicEnv_ne_bot hψ kind hp hlam yStar)).symm
  have hb : anisotropicEnv ψ kind p lam z = (b : EReal) :=
    (EReal.coe_toReal (anisotropicEnv_ne_top hψ kind p hlam z)
      (anisotropicEnv_ne_bot hψ kind hp hlam z)).symm
  conv_rhs => rw [ha, hb, EReal.coe_le_coe_iff]

/-- Fixed-point characterization of global minimizers via `anisotropicProx`:
`anisotropicProx ψ kind p lam yStar = yStar ↔ IsMinOn ψ univ yStar`. -/
theorem anisotropicProx_eq_self_iff_isMinOn {ψ : EuclideanSpace ℝ (Fin m) → EReal}
    (hψ : InGamma0 ψ) (kind : PowerNormKind) {p lam : ℝ} (hp : 0 < p) (hlam : 0 < lam)
    {yStar : EuclideanSpace ℝ (Fin m)} :
    anisotropicProx ψ kind p lam yStar = yStar ↔ IsMinOn ψ univ yStar := by
  rw [← isMinOn_toReal_anisotropicEnv_iff hψ kind hp hlam,
    isMinOn_iff_gradient_eq_zero_of_convexOn (convexOn_toReal_anisotropicEnv hψ kind hp hlam)
      (hasGradientAt_toReal_anisotropicEnv hψ kind hp hlam) yStar]
  constructor
  · intro hprox
    rw [hprox, sub_self, smul_zero, powerKernelGrad_zero]
  · intro hgrad
    have hgrad0 : gradient (fun z ↦ (anisotropicEnv ψ kind p lam z).toReal) yStar = 0 := by
      rwa [gradient_toReal_anisotropicEnv hψ kind hp hlam yStar]
    rw [anisotropicProx_eq_sub_smul_powerConjKernelGrad hψ kind hp hlam yStar, hgrad0,
      powerConjKernelGrad_zero, smul_zero, sub_zero]

/-- Gradient-zero characterization of global minimizers of `ψ`. -/
theorem gradient_toReal_anisotropicEnv_eq_zero_iff_isMinOn
    {ψ : EuclideanSpace ℝ (Fin m) → EReal} (hψ : InGamma0 ψ) (kind : PowerNormKind)
    {p lam : ℝ} (hp : 0 < p) (hlam : 0 < lam) {yStar : EuclideanSpace ℝ (Fin m)} :
    gradient (fun z ↦ (anisotropicEnv ψ kind p lam z).toReal) yStar = 0 ↔ IsMinOn ψ univ yStar := by
  rw [← isMinOn_toReal_anisotropicEnv_iff hψ kind hp hlam,
    isMinOn_iff_gradient_eq_zero_of_convexOn (convexOn_toReal_anisotropicEnv hψ kind hp hlam)
      (hasGradientAt_toReal_anisotropicEnv hψ kind hp hlam) yStar,
    gradient_toReal_anisotropicEnv hψ kind hp hlam yStar]

end EnvelopeGradAndDescent

/-! ### Sublevel compactness from bounded minimizer set -/

section SublevelCompactness

variable {m : ℕ}

/-- **Sublevel compactness from bounded minimizer set**: if `h ∈ Γ₀(EuclideanSpace ℝ (Fin m))`
has a nonempty bounded minimizer set `{y | IsMinOn h univ y}`, then every real sublevel set
`{y | h y ≤ (γ : EReal)}` is compact. -/
theorem isCompact_sublevel_of_isBounded_argmin {h : EuclideanSpace ℝ (Fin m) → EReal}
    (hh : InGamma0 h) (hne : {y | IsMinOn h univ y}.Nonempty)
    (hbdd : IsBounded {y | IsMinOn h univ y}) (γ : ℝ) :
    IsCompact {y | h y ≤ (γ : EReal)} := by
  set S : Set (EuclideanSpace ℝ (Fin m)) := {y | h y ≤ (γ : EReal)}
  have hS_closed : IsClosed S := hh.lowerSemicontinuous.isClosed_preimage (γ : EReal)
  refine Metric.isCompact_iff_isClosed_bounded.2 ⟨hS_closed, ?_⟩
  by_contra hS_unbdd
  obtain ⟨yStar, hyStar⟩ := hne
  obtain ⟨R₀, hR₀⟩ := hbdd.subset_ball yStar
  set R : ℝ := max R₀ 0 + 1
  have hR_pos : 0 < R := by positivity
  have hyStar_top : h yStar ≠ ⊤ := by
    obtain ⟨x₀, hx₀⟩ := hh.exists_ne_top
    exact ne_top_of_le_ne_top hx₀ (hyStar (mem_univ x₀))
  set hStar : ℝ := (h yStar).toReal
  have hhStar : h yStar = (hStar : EReal) := (EReal.coe_toReal hyStar_top (hh.ne_bot yStar)).symm
  have hex_seq : ∀ k : ℕ, ∃ z ∈ S, R + (k : ℝ) < ‖z - yStar‖ := fun k ↦ by
    by_contra hall
    push Not at hall
    apply hS_unbdd
    refine isBounded_iff_forall_norm_le.2 ⟨‖yStar‖ + (R + (k : ℝ)), fun z hz ↦ ?_⟩
    have hnorm := norm_le_norm_sub_add z yStar
    linarith [hall z hz]
  choose z hzS hz_norm using hex_seq
  let t : ℕ → ℝ := fun k ↦ R / ‖z k - yStar‖
  let w : ℕ → EuclideanSpace ℝ (Fin m) := fun k ↦ (1 - t k) • yStar + t k • z k
  have ht_pos (k : ℕ) : 0 < t k := div_pos hR_pos (lt_trans (by positivity) (hz_norm k))
  have ht_le_one (k : ℕ) : t k ≤ 1 :=
    (div_le_one (lt_trans (by positivity) (hz_norm k))).2 (by linarith [hz_norm k])
  have hw_sphere (k : ℕ) : w k ∈ Metric.sphere yStar R := by
    rw [Metric.mem_sphere, dist_eq_norm]
    have hdiff : w k - yStar = t k • (z k - yStar) := by
      dsimp only [w]
      module
    rw [hdiff, norm_smul, Real.norm_of_nonneg (ht_pos k).le]
    dsimp only [t]
    have hnz : ‖z k - yStar‖ ≠ 0 := (lt_trans (by positivity) (hz_norm k)).ne'
    field_simp [hnz]
  have ht_tendsto : Tendsto t atTop (𝓝 0) := by
    have hden : Tendsto (fun k : ℕ ↦ ‖z k - yStar‖) atTop atTop :=
      tendsto_atTop_mono (fun k ↦ (hz_norm k).le)
        (tendsto_atTop_add_const_left atTop R tendsto_natCast_atTop_atTop)
    exact tendsto_const_nhds.div_atTop hden
  obtain ⟨wBar, hwBar_sph, φ, hφ_mono, hw_lim⟩ :=
    (isCompact_sphere yStar R).tendsto_subseq hw_sphere
  have hwBar_le : ∀ ε : ℝ, 0 < ε → h wBar ≤ ((hStar + ε : ℝ) : EReal) := fun ε hε ↦ by
    have hconv_le (k : ℕ) : h (w k) ≤ (((1 - t k) * hStar + t k * γ : ℝ) : EReal) := by
      have hzk : h (z k) ≤ (γ : EReal) := hzS k
      have hzk_top : h (z k) ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top γ) hzk
      have hzk_real : (h (z k)).toReal ≤ γ := by
        rwa [← EReal.coe_toReal hzk_top (hh.ne_bot (z k)), EReal.coe_le_coe_iff] at hzk
      have hcomb := TauCeti.le_coe_of_convex_epigraph hh.convex_epigraph hyStar_top hzk_top
        (sub_nonneg.2 (ht_le_one k)) (ht_pos k).le (sub_add_cancel 1 (t k))
      refine hcomb.trans (EReal.coe_le_coe_iff.2 ?_)
      dsimp only [hStar]
      nlinarith [(ht_pos k).le]
    have hlim_comb : Tendsto (fun k ↦ (1 - t (φ k)) * hStar + t (φ k) * γ) atTop (𝓝 hStar) := by
      have hts := ht_tendsto.comp hφ_mono.tendsto_atTop
      simpa using (((tendsto_const_nhds (x := (1 : ℝ))).sub hts).mul_const hStar).add
        (hts.mul_const γ)
    have hev : ∀ᶠ k in atTop, w (φ k) ∈ {x | h x ≤ ((hStar + ε : ℝ) : EReal)} := by
      filter_upwards
        [hlim_comb.eventually (gt_mem_nhds (by linarith : hStar < hStar + ε))] with k hk
      exact (hconv_le (φ k)).trans (EReal.coe_le_coe_iff.2 hk.le)
    have hcl : IsClosed {x | h x ≤ ((hStar + ε : ℝ) : EReal)} :=
      hh.lowerSemicontinuous.isClosed_preimage ((hStar + ε : ℝ) : EReal)
    exact hcl.mem_of_tendsto hw_lim hev
  have hwBar_min : IsMinOn h univ wBar := by
    rw [isMinOn_univ_iff]
    intro x
    have hwBar_le_hStar : h wBar ≤ (hStar : EReal) := by
      refine EReal.le_of_forall_lt_iff_le.1 fun z hz ↦ ?_
      rw [EReal.coe_lt_coe_iff] at hz
      have hle : h wBar ≤ ((hStar + (z - hStar) / 2 : ℝ) : EReal) :=
        hwBar_le _ (half_pos (sub_pos.2 hz))
      exact hle.trans (EReal.coe_le_coe_iff.2 (by linarith))
    have hh_le : h wBar ≤ h yStar := hhStar ▸ hwBar_le_hStar
    exact hh_le.trans (hyStar (mem_univ x))
  have hwBar_ball := hR₀ hwBar_min
  rw [Metric.mem_ball] at hwBar_ball
  rw [Metric.mem_sphere] at hwBar_sph
  linarith [le_max_left R₀ 0]

/-- Sublevel boundedness from bounded minimizer set for `h ∈ Γ₀`. -/
theorem isBounded_sublevel_of_isBounded_argmin {h : EuclideanSpace ℝ (Fin m) → EReal}
    (hh : InGamma0 h) (hne : {y | IsMinOn h univ y}.Nonempty)
    (hbdd : IsBounded {y | IsMinOn h univ y}) (γ : ℝ) :
    IsBounded {y | h y ≤ (γ : EReal)} :=
  (isCompact_sublevel_of_isBounded_argmin hh hne hbdd γ).isBounded

/-- Sublevel compactness of `anisotropicEnv ψ kind p lam` when `ψ` has a nonempty bounded
minimizer set. -/
theorem isCompact_sublevel_anisotropicEnv_of_isBounded_argmin
    {ψ : EuclideanSpace ℝ (Fin m) → EReal} (hψ : InGamma0 ψ) (kind : PowerNormKind)
    {p lam : ℝ} (hp : 0 < p) (hlam : 0 < lam) (hne : {y | IsMinOn ψ univ y}.Nonempty)
    (hbdd : IsBounded {y | IsMinOn ψ univ y}) (γ : ℝ) :
    IsCompact {y | anisotropicEnv ψ kind p lam y ≤ (γ : EReal)} := by
  have heq : {y | IsMinOn (anisotropicEnv ψ kind p lam) univ y} = {y | IsMinOn ψ univ y} :=
    Set.ext fun _ ↦ isMinOn_anisotropicEnv_iff hψ kind hp hlam
  exact isCompact_sublevel_of_isBounded_argmin (inGamma0_anisotropicEnv hψ kind hp hlam)
    (heq ▸ hne) (heq ▸ hbdd) γ

/-- Sublevel boundedness of `anisotropicEnv ψ kind p lam` when `ψ` has a nonempty bounded
minimizer set. -/
theorem isBounded_sublevel_anisotropicEnv_of_isBounded_argmin
    {ψ : EuclideanSpace ℝ (Fin m) → EReal} (hψ : InGamma0 ψ) (kind : PowerNormKind)
    {p lam : ℝ} (hp : 0 < p) (hlam : 0 < lam) (hne : {y | IsMinOn ψ univ y}.Nonempty)
    (hbdd : IsBounded {y | IsMinOn ψ univ y}) (γ : ℝ) :
    IsBounded {y | anisotropicEnv ψ kind p lam y ≤ (γ : EReal)} :=
  (isCompact_sublevel_anisotropicEnv_of_isBounded_argmin hψ kind hp hlam hne hbdd γ).isBounded

end SublevelCompactness

/-! ### Non-vacuity and sharpness witnesses on `EuclideanSpace ℝ (Fin 2)` -/

section Witnesses

/-- Concrete witness on `EuclideanSpace ℝ (Fin 2)` using
`ψ = TauCeti.erealIndicator (closedBall 0 1)` in `.euclidean` geometry at `p = 2`, `lam = 1`,
verifying `InGamma0`, non-trivial proximal point `anisotropicProx ψ .euclidean 2 1 y = !₂[1, 0]`
(`≠ 0`, `≠ y`), exact gradient formula, and `HasAnisotropicDescent`. -/
private theorem anisotropicEnv_closedBall_witness :
    ∃ (ψ : EuclideanSpace ℝ (Fin 2) → EReal) (y : EuclideanSpace ℝ (Fin 2)),
      InGamma0 ψ ∧
      anisotropicProx ψ .euclidean 2 1 y = !₂[1, 0] ∧
      anisotropicProx ψ .euclidean 2 1 y ≠ 0 ∧
      anisotropicProx ψ .euclidean 2 1 y ≠ y ∧
      (anisotropicEnv ψ .euclidean 2 1 y).toReal = 8 / 3 ∧
      HasGradientAt (fun z ↦ (anisotropicEnv ψ .euclidean 2 1 z).toReal)
        (powerKernelGrad .euclidean 2 ((1 : ℝ)⁻¹ • (y - anisotropicProx ψ .euclidean 2 1 y)))
        y ∧
      HasAnisotropicDescent
        (fun z ↦ (anisotropicEnv ψ .euclidean 2 1 z).toReal) .euclidean 2 1 := by
  let S : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 1
  let ψ : EuclideanSpace ℝ (Fin 2) → EReal := TauCeti.erealIndicator S
  let y : EuclideanSpace ℝ (Fin 2) := !₂[3, 0]
  let η : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
  have hψ : InGamma0 ψ := by
    refine ⟨⟨TauCeti.erealIndicator_ne_bot S, 0, by simp [ψ, S]⟩,
      TauCeti.lowerSemicontinuous_erealIndicator_iff.2 Metric.isClosed_closedBall,
      TauCeti.convex_epigraph_erealIndicator_iff.2 (convex_closedBall 0 1)⟩
  have hη_mem : η ∈ S := by
    rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp [η]
  have hdiff : y - η = !₂[2, 0] := by
    ext i
    fin_cases i <;> simp only [PiLp.sub_apply, y, η] <;> norm_num
  have hnorm : ‖y - η‖ = 2 := by
    rw [hdiff, EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, abs_of_nonneg
      (by norm_num : (0 : ℝ) ≤ 2), abs_zero, zero_pow two_ne_zero, add_zero]
    norm_num [Real.sqrt_eq_iff_eq_sq]
  have hsub : powerKernelGrad .euclidean 2 ((1 : ℝ)⁻¹ • (y - η)) ∈
      TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 2))) ψ η := by
    rw [TauCeti.mem_subdifferential_iff]
    refine ⟨hψ.ne_bot η, by simp [ψ, hη_mem], fun x ↦ ?_⟩
    by_cases hx : x ∈ S
    · simp only [ψ, TauCeti.erealIndicator_of_mem hη_mem, TauCeti.erealIndicator_of_mem hx,
        zero_add, innerₗ_apply_apply]
      rw [← EReal.coe_zero, EReal.coe_le_coe_iff]
      rw [inv_one, one_smul, powerKernelGrad_euclidean, hnorm,
        show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one, real_inner_smul_right,
        hdiff, PiLp.inner_apply, Fin.sum_univ_two]
      have hx0 : x 0 ≤ 1 := by
        have h1 : |x 0| ≤ ‖x‖ := PiLp.norm_apply_le x 0
        have h2 : ‖x‖ ≤ 1 := by simpa [S, Metric.mem_closedBall, dist_zero_right] using hx
        exact (abs_le.1 (h1.trans h2)).2
      simp only [PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, RCLike.inner_apply,
        conj_trivial, η]
      linarith
    · rw [show ψ x = ⊤ from TauCeti.erealIndicator_of_notMem hx]
      exact le_top
  have hprox : anisotropicProx ψ .euclidean 2 1 y = η :=
    ((mem_subdifferential_anisotropicProx_iff hψ .euclidean two_pos one_pos).2 hsub).symm
  have hne0 : η ≠ 0 := by
    intro h
    have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) h
    simp [η] at h0
  have hney : η ≠ y := by
    intro h
    have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) h
    simp only [η, y, Matrix.cons_val_zero] at h0
    norm_num at h0
  have henv : (anisotropicEnv ψ .euclidean 2 1 y).toReal = 8 / 3 := by
    rw [toReal_anisotropicEnv_eq hψ .euclidean two_pos one_pos y, hprox]
    simp only [ψ, TauCeti.erealIndicator_of_mem hη_mem, EReal.toReal_zero, zero_add,
      Real.one_rpow, one_mul, powerKernel_euclidean, hnorm]
    norm_num
  have hdesc : HasAnisotropicDescent
      (fun z ↦ (anisotropicEnv ψ .euclidean 2 1 z).toReal) .euclidean 2 1 := by
    have hd := hasAnisotropicDescent_toReal_anisotropicEnv hψ .euclidean two_pos one_pos
    rwa [inv_one] at hd
  exact ⟨ψ, y, hψ, hprox, hprox ▸ hne0, hprox ▸ hney, henv,
    hasGradientAt_toReal_anisotropicEnv hψ .euclidean two_pos one_pos y, hdesc⟩

/-- Sharpness / negative witness for `hasAnisotropicDescent_toReal_anisotropicEnv`:
on `EuclideanSpace ℝ (Fin 2)`, for `ψ = TauCeti.erealIndicator {0}`, any `kind`, `0 < p`, and
`0 < lam`, `y ↦ (anisotropicEnv ψ kind p lam y).toReal` fails `HasAnisotropicDescent` for every
`L < lam⁻¹`. -/
theorem not_hasAnisotropicDescent_of_lt_inv (kind : PowerNormKind) {p lam L : ℝ} (hp : 0 < p)
    (hlam : 0 < lam) (hL : 0 < L) (hL_lt : L < lam⁻¹) :
    ¬ HasAnisotropicDescent
        (fun y : EuclideanSpace ℝ (Fin 2) ↦
          (anisotropicEnv (TauCeti.erealIndicator {0}) kind p lam y).toReal)
        kind p L := by
  let ψ : EuclideanSpace ℝ (Fin 2) → EReal := TauCeti.erealIndicator {0}
  have hψ : InGamma0 ψ :=
    ⟨⟨TauCeti.erealIndicator_ne_bot {0}, 0, by simp [ψ]⟩,
      TauCeti.lowerSemicontinuous_erealIndicator_iff.2 isClosed_singleton,
      TauCeti.convex_epigraph_erealIndicator_iff.2 (convex_singleton 0)⟩
  have hprox (z : EuclideanSpace ℝ (Fin 2)) : anisotropicProx ψ kind p lam z = 0 := by
    symm
    rw [anisotropicProx_eq_iff hψ kind hp hlam, isMinOn_univ_iff]
    intro η
    by_cases hη : η = 0
    · simp [hη]
    · have htop : ψ η = ⊤ := TauCeti.erealIndicator_of_notMem (by simpa using hη)
      simp only [anisotropicProxObj_apply, htop,
        EReal.top_add_of_ne_bot (epiScale_ne_bot (fun _ ↦ EReal.coe_ne_bot _) lam _)]
      exact le_top
  have henv (z : EuclideanSpace ℝ (Fin 2)) :
      (anisotropicEnv ψ kind p lam z).toReal = lam ^ (-p) * powerKernel kind p z := by
    rw [toReal_anisotropicEnv_eq hψ kind hp hlam z, hprox z]
    simp [ψ]
  have hgrad0 :
      gradient (fun z ↦ (anisotropicEnv ψ kind p lam z).toReal) (0 : EuclideanSpace ℝ (Fin 2)) =
        0 := by
    rw [gradient_toReal_anisotropicEnv hψ kind hp hlam 0, hprox 0, sub_zero, smul_zero,
      powerKernelGrad_zero]
  intro hdesc
  rw [hasAnisotropicDescent_iff_real (by linarith)] at hdesc
  let y : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
  have hy_ne : y ≠ 0 := by
    intro h
    have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) h
    simp [y] at h0
  have hineq := hdesc.2.2 y 0
  change (anisotropicEnv ψ kind p lam y).toReal ≤ (anisotropicEnv ψ kind p lam 0).toReal +
    L ^ p * powerKernel kind p (y - 0 + L⁻¹ • powerConjKernelGrad kind p
      (gradient (fun z ↦ (anisotropicEnv ψ kind p lam z).toReal) 0)) -
    L ^ p * powerKernel kind p (L⁻¹ • powerConjKernelGrad kind p
      (gradient (fun z ↦ (anisotropicEnv ψ kind p lam z).toReal) 0)) at hineq
  rw [henv y, henv 0, hgrad0, powerConjKernelGrad_zero, smul_zero, add_zero, sub_zero,
    powerKernel_zero kind (p := p) (by linarith), mul_zero, zero_add, mul_zero,
    sub_zero] at hineq
  have hker_pos : 0 < powerKernel kind p y := by
    have hnn := powerKernel_nonneg kind (p := p) (by linarith) y
    refine lt_of_le_of_ne hnn ?_
    intro h0
    exact hy_ne ((powerKernel_eq_zero_iff kind (p := p) (by linarith)).1 h0.symm)
  have hL_le : lam ^ (-p) ≤ L ^ p := le_of_mul_le_mul_right hineq hker_pos
  have hlt : L ^ p < (lam⁻¹) ^ p := Real.rpow_lt_rpow hL.le hL_lt hp
  rw [Real.inv_rpow hlam.le, ← Real.rpow_neg hlam.le] at hlt
  exact not_le_of_gt hlt hL_le

end Witnesses

end PaperLib.Optimization
