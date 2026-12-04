/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.LocallyConvex.PeriodicSchauder.Sec4_5_3.BruhatSpace
public import PaperLib.Analysis.LocallyConvex.PeriodicSchauder.Sec4_5_3.PeriodicBruhat
public import TauCeti.RepresentationTheory.Compact.Haar

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompLinear
import TauCeti.Analysis.Calculus.ParametricIntegral.Basic

/-!
# $G_1$-Isotypic Haar Projectors on Modulated Bruhat–Schwartz Spaces

This module constructs the continuous linear $G_1$-isotypic Haar projectors
$$(\Pi_\chi \phi)(g) = \int_{G_1} \overline{\chi(u)}\, \phi(u \cdot g)\, d\mu_{G_1}(u)$$
for every character $\chi \in \widehat{G_1}$ of the compact norm-one subgroup
$G_1 = \ker(|\cdot|_G)$ of an $\mathbb{R}_{>0}$-modulated locally compact abelian group $G$, on
both $\mathcal{S}_I(G)$ (`ModulatedExpSchwartz.isotypicProjCLM`) and
$\mathcal{S}(G/\gamma^{\mathbb{Z}})$ (`ModulatedPeriodicSmooth.isotypicProjCLM`), together with
the corresponding closed $G_1$-isotypic submodules (`isotypicSubmodule`):

1. **Haar measure and character orthogonality on $G_1$**:
   `normOneHaar`, `integral_character_eq_zero_of_ne_one`, `integral_character_one`,
   `integral_star_character_mul_character_self`, `integral_star_character_mul_character_of_ne`.
2. **Stage-level averaging (`stageIsotypicExpCLM`, `stageIsotypicPeriodicCLM`)**:
   Differentiation under the compact Haar integral
   (`TauCeti.contDiffOn_integral_of_continuous_jets`) shows that averaging any stage function
   $F(x_\rho(u), t)$ against $\overline{\chi(u)}$ yields a smooth, exponentially decaying (or
   twisted-periodic) function depending only on the single character $\chi$ and the radial
   coordinate $t$, continuously in the stage Fréchet seminorms.
3. **Isotypic projectors and submodules**:
   - Idempotence (`isotypicProjCLM_idempotent`) and pairwise orthogonality
     (`isotypicProjCLM_comp_of_ne`).
   - Commutation with inclusions (`inclCLM_isotypicProjCLM`), translations
     (`translateCLM_isotypicProjCLM`), difference operators (`diffOpCLM_isotypicProjCLM`),
     monogenic periodization (`periodizeCLM_isotypicProjCLM`), and smooth radial window sections
     (`mulWindowCLM_isotypicProjCLM`).
   - Closed $\chi$-isotypic submodules `ModulatedExpSchwartz.isotypicSubmodule` and
     `ModulatedPeriodicSmooth.isotypicSubmodule`, coinciding with the ranges of $\Pi_\chi$.

## Main declarations

* `normOneHaar`, `integral_character_eq_zero_of_ne_one`, `integral_character_one`
* `ModulatedExpSchwartz.isotypicProjCLM`, `ModulatedExpSchwartz.isotypicSubmodule`
* `ModulatedExpSchwartz.isotypicProjCLM_idempotent`,
  `ModulatedExpSchwartz.isotypicProjCLM_comp_of_ne`
* `ModulatedExpSchwartz.inclCLM_isotypicProjCLM`,
  `ModulatedExpSchwartz.translateCLM_isotypicProjCLM`,
  `ModulatedExpSchwartz.diffOpCLM_isotypicProjCLM`,
  `ModulatedExpSchwartz.periodizeCLM_isotypicProjCLM`,
  `ModulatedExpSchwartz.mulWindowCLM_isotypicProjCLM`
* `ModulatedPeriodicSmooth.isotypicProjCLM`, `ModulatedPeriodicSmooth.isotypicSubmodule`
* `ModulatedPeriodicSmooth.isotypicProjCLM_idempotent`,
  `ModulatedPeriodicSmooth.isotypicProjCLM_comp_of_ne`

## Source correspondence

* Corollary 4.5.3.1 (Parts (1) and (2)): compatibility of $\Phi_\gamma$, $P_\gamma$, $V_{I,\gamma}$,
  and $V_\gamma$ with passage to $G_1$-isotypes.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped BigOperators ContDiff NNReal Real

namespace PeriodicSchauder

open PaperLib.PeriodicSchauder

section IsotypicProjectors

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G]

/-! ### 1. Haar probability measure and character orthogonality on $G_1$ -/

/-- Canonical Borel measurable space on the compact norm-one subgroup $G_1 = \ker(|\cdot|_G)$. -/
scoped instance normOneMeasurableSpace (M : ModulatedLCA G) : MeasurableSpace M.normOne :=
  borel M.normOne

/-- The canonical Borel measurable space on $G_1$ satisfies `BorelSpace`. -/
scoped instance normOneBorelSpace (M : ModulatedLCA G) : BorelSpace M.normOne :=
  ⟨rfl⟩

/-- The canonical Haar probability measure on $G_1 = \ker(|\cdot|_G)$. -/
def normOneHaar (M : ModulatedLCA G) : Measure M.normOne :=
  TauCeti.haarProb M.normOne

/-- Definitional formula for `normOneHaar`. -/
theorem normOneHaar_def (M : ModulatedLCA G) : normOneHaar M = TauCeti.haarProb M.normOne := by
  rfl

scoped instance isProbabilityMeasure_normOneHaar (M : ModulatedLCA G) :
    IsProbabilityMeasure (normOneHaar M) :=
  TauCeti.isProbabilityMeasure_haarProb M.normOne

scoped instance isHaarMeasure_normOneHaar (M : ModulatedLCA G) :
    Measure.IsHaarMeasure (normOneHaar M) :=
  TauCeti.isHaarMeasure_haarProb M.normOne

scoped instance isMulRightInvariant_normOneHaar (M : ModulatedLCA G) :
    Measure.IsMulRightInvariant (normOneHaar M) :=
  TauCeti.isMulRightInvariant_haarProb M.normOne

section HaarOrthogonality

variable {M : ModulatedLCA G}

/-- Character orthogonality on the compact group $G_1$: the Haar integral of a nontrivial
continuous character $\chi : G_1 \to \mathbb{S}^1$ vanishes. -/
theorem integral_character_eq_zero_of_ne_one (χ : PontryaginDual M.normOne) (hχ : χ ≠ 1) :
    ∫ u : M.normOne, ((χ u : Circle) : ℂ) ∂(normOneHaar M) = 0 := by
  have hne : ∃ v : M.normOne, ((χ v : Circle) : ℂ) ≠ 1 := by
    by_contra! hall
    apply hχ
    ext v
    simpa using hall v
  obtain ⟨v, hv⟩ := hne
  have hshift :
      (∫ u : M.normOne, ((χ (v * u) : Circle) : ℂ) ∂(normOneHaar M)) =
        ∫ u : M.normOne, ((χ u : Circle) : ℂ) ∂(normOneHaar M) :=
    MeasureTheory.integral_mul_left_eq_self (μ := normOneHaar M)
      (fun u : M.normOne ↦ ((χ u : Circle) : ℂ)) v
  have hfactor :
      (∫ u : M.normOne, ((χ (v * u) : Circle) : ℂ) ∂(normOneHaar M)) =
        ((χ v : Circle) : ℂ) * ∫ u : M.normOne, ((χ u : Circle) : ℂ) ∂(normOneHaar M) := by
    have hmul : (fun u : M.normOne ↦ ((χ (v * u) : Circle) : ℂ)) =
        fun u : M.normOne ↦ ((χ v : Circle) : ℂ) * ((χ u : Circle) : ℂ) := by
      ext u; simp [map_mul]
    rw [hmul, MeasureTheory.integral_const_mul]
  have hzero : (((χ v : Circle) : ℂ) - 1) *
      (∫ u : M.normOne, ((χ u : Circle) : ℂ) ∂(normOneHaar M)) = 0 := by
    have heq : ((χ v : Circle) : ℂ) * ∫ u : M.normOne, ((χ u : Circle) : ℂ) ∂(normOneHaar M) =
        ∫ u : M.normOne, ((χ u : Circle) : ℂ) ∂(normOneHaar M) := by
      rw [← hfactor, hshift]
    linear_combination heq
  exact (mul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr hv)

/-- Haar integral of the trivial character equals `1`. -/
theorem integral_character_one :
    ∫ u : M.normOne, (((1 : PontryaginDual M.normOne) u : Circle) : ℂ) ∂(normOneHaar M) = 1 := by
  simp [MeasureTheory.integral_const]

/-- Complex-conjugate character self-orthogonality:
$\int_{G_1} \overline{\chi(u)} \chi(u)\,d\mu_{G_1}(u) = 1$. -/
theorem integral_star_character_mul_character_self (χ : PontryaginDual M.normOne) :
    ∫ u : M.normOne, star ((χ u : Circle) : ℂ) * ((χ u : Circle) : ℂ) ∂(normOneHaar M) = 1 := by
  have hmul : (fun u : M.normOne ↦ star ((χ u : Circle) : ℂ) * ((χ u : Circle) : ℂ)) =
      fun _ ↦ (1 : ℂ) := by
    ext u
    rw [Complex.star_def, ← Circle.coe_inv_eq_conj, ← Circle.coe_mul, inv_mul_cancel,
      Circle.coe_one]
  rw [hmul]
  simp [MeasureTheory.integral_const]

/-- Complex-conjugate character orthogonality for distinct characters:
$\int_{G_1} \overline{\chi_1(u)} \chi_2(u)\,d\mu_{G_1}(u) = 0$ for $\chi_1 \ne \chi_2$. -/
theorem integral_star_character_mul_character_of_ne {χ₁ χ₂ : PontryaginDual M.normOne}
    (hne : χ₁ ≠ χ₂) :
    ∫ u : M.normOne, star ((χ₁ u : Circle) : ℂ) * ((χ₂ u : Circle) : ℂ) ∂(normOneHaar M) = 0 := by
  have hmul : (fun u : M.normOne ↦ star ((χ₁ u : Circle) : ℂ) * ((χ₂ u : Circle) : ℂ)) =
      fun u : M.normOne ↦ (((χ₁⁻¹ * χ₂) u : Circle) : ℂ) := by
    ext u
    have hinv : ((χ₁⁻¹ u : Circle) : ℂ) = star ((χ₁ u : Circle) : ℂ) := by
      change (((χ₁ u)⁻¹ : Circle) : ℂ) = star ((χ₁ u : Circle) : ℂ)
      rw [Complex.star_def]
      exact Circle.coe_inv_eq_conj (χ₁ u)
    change star ((χ₁ u : Circle) : ℂ) * ((χ₂ u : Circle) : ℂ) =
      ((χ₁⁻¹ u : Circle) : ℂ) * ((χ₂ u : Circle) : ℂ)
    rw [hinv]
  rw [hmul]
  exact integral_character_eq_zero_of_ne_one (χ₁⁻¹ * χ₂) fun h1 ↦ hne (inv_mul_eq_one.mp h1)

end HaarOrthogonality

/-! ### 2. Shared smooth torus-character and Haar-jet helpers -/

section SharedStageHelpers

/-- The fundamental $\mathbb{Z}$-periodic exponential $p = (x, t) \mapsto e^{2\pi i x_0}$ on
$(\mathrm{Fin}\,1 \to \mathbb{R}) \times \mathbb{R}$. -/
private def expCharFun (p : (Fin 1 → ℝ) × ℝ) : ℂ :=
  Complex.exp ((2 * Real.pi * p.1 0 : ℝ) * Complex.I)

private theorem contDiff_expCharFun : ContDiff ℝ ∞ expCharFun := by
  have hcoord0 : ContDiff ℝ ∞ (fun p : (Fin 1 → ℝ) × ℝ ↦ p.1 (0 : Fin 1)) :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) (0 : Fin 1)).comp
      (ContinuousLinearMap.fst ℝ (Fin 1 → ℝ) ℝ)).contDiff
  have hlin : ContDiff ℝ ∞ (fun p : (Fin 1 → ℝ) × ℝ ↦
      ((2 * Real.pi * p.1 0 : ℝ) : ℂ) * Complex.I) :=
    (Complex.ofRealCLM.contDiff.comp (contDiff_const.mul hcoord0)).mul contDiff_const
  exact Complex.contDiff_exp.comp hlin

private theorem expCharFun_torusPeriodic (x : Fin 1 → ℝ) (m : Fin 1 → ℤ) (t : ℝ) :
    expCharFun (x + fun i ↦ (m i : ℝ), t) = expCharFun (x, t) := by
  dsimp only [expCharFun]
  rw [Pi.add_apply, mul_add]
  push_cast
  rw [add_mul, Complex.exp_add]
  have h1 : Complex.exp ((2 * Real.pi : ℂ) * (m 0 : ℂ) * Complex.I) = 1 := by
    have heq : (2 * Real.pi : ℂ) * (m 0 : ℂ) * Complex.I =
        (m 0 : ℂ) * (2 * Real.pi * Complex.I) := by ring
    rw [heq]
    exact Complex.exp_int_mul_two_pi_mul_I (m 0)
  rw [h1, mul_one]

private theorem exists_bound_iteratedFDeriv_expCharFun (j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p : (Fin 1 → ℝ) × ℝ, ‖iteratedFDeriv ℝ j expCharFun p‖ ≤ C := by
  let K : Set ((Fin 1 → ℝ) × ℝ) :=
    (Set.pi Set.univ fun _ : Fin 1 ↦ Set.Icc (0 : ℝ) 1) ×ˢ Set.Icc (0 : ℝ) 1
  have hK : IsCompact K := (isCompact_univ_pi fun _ ↦ isCompact_Icc).prod isCompact_Icc
  have hcont : Continuous (fun p : (Fin 1 → ℝ) × ℝ ↦ ‖iteratedFDeriv ℝ j expCharFun p‖) :=
    (contDiff_expCharFun.continuous_iteratedFDeriv (m := j) (by exact_mod_cast le_top)).norm
  obtain ⟨M₀, hM₀⟩ := hK.exists_bound_of_continuousOn hcont.continuousOn
  refine ⟨max M₀ 0, le_max_right M₀ 0, fun ⟨x, t⟩ ↦ ?_⟩
  let m : Fin 1 → ℤ := fun i ↦ -⌊x i⌋
  let x' : Fin 1 → ℝ := x + fun i ↦ (m i : ℝ)
  have hmem : (x', (0 : ℝ)) ∈ K := by
    refine ⟨fun i _ ↦ ?_, by simp⟩
    change x i + ((-⌊x i⌋ : ℤ) : ℝ) ∈ Set.Icc (0 : ℝ) 1
    push_cast
    exact ⟨by linarith [Int.floor_le (x i)], by linarith [Int.lt_floor_add_one (x i)]⟩
  have hshift : iteratedFDeriv ℝ j expCharFun (x', 0) = iteratedFDeriv ℝ j expCharFun (x, t) := by
    have heq : (fun q : (Fin 1 → ℝ) × ℝ ↦ expCharFun (q + (fun i ↦ (m i : ℝ), -t))) =
        expCharFun := by
      ext ⟨y, s⟩
      change expCharFun (y + fun i ↦ (m i : ℝ), s + -t) = expCharFun (y, s)
      exact expCharFun_torusPeriodic y m (s + -t)
    have h := iteratedFDeriv_comp_add_right (𝕜 := ℝ) (f := expCharFun)
      j (fun i ↦ (m i : ℝ), -t) (x, t)
    rw [heq] at h
    simpa [x'] using h.symm
  have hbd := hM₀ (x', 0) hmem
  rw [Real.norm_of_nonneg (norm_nonneg _), hshift] at hbd
  exact hbd.trans (le_max_left M₀ 0)

/-- Derivative formula and norm bound for the slice
$t \mapsto \overline{\chi(u)}\, F(x_\rho(u), t)$ of any smooth $\mathbb{Z}^d$-periodic function
$F : (\mathrm{Fin}\,d \to \mathbb{R}) \times \mathbb{R} \to \mathbb{C}$. -/
private theorem slice_iteratedFDeriv_eq {M : ModulatedLCA G} (ρ : CharTuple M)
    (χ : PontryaginDual M.normOne) {F : (Fin ρ.1 → ℝ) × ℝ → ℂ} (hF_smooth : ContDiff ℝ ∞ F)
    (k : ℕ) (u : M.normOne) (t : ℝ) :
    iteratedFDeriv ℝ k (fun s : ℝ ↦ star ((χ u : Circle) : ℂ) * F (fun i ↦ circleLift (ρ.2 i u), s))
        t =
      star ((χ u : Circle) : ℂ) •
        ((iteratedFDeriv ℝ k F (fun i ↦ circleLift (ρ.2 i u), t)).compContinuousLinearMap
          fun _ ↦ ContinuousLinearMap.inr ℝ (Fin ρ.1 → ℝ) ℝ) := by
  let mulC : ℂ →L[ℝ] ℂ :=
    (ContinuousLinearMap.id ℂ ℂ).smulRight (star ((χ u : Circle) : ℂ)) |>.restrictScalars ℝ
  have hslice_cd : ContDiff ℝ ∞ (fun s : ℝ ↦ F (fun i ↦ circleLift (ρ.2 i u), s)) :=
    hF_smooth.comp (contDiff_const.prodMk contDiff_id)
  have hw_comp : (fun s : ℝ ↦ star ((χ u : Circle) : ℂ) * F (fun i ↦ circleLift (ρ.2 i u), s)) =
      mulC ∘ (fun s : ℝ ↦ F (fun i ↦ circleLift (ρ.2 i u), s)) := by
    ext s; simp [mulC, mul_comm]
  refine ContinuousMultilinearMap.ext fun v ↦ ?_
  rw [hw_comp, mulC.iteratedFDeriv_comp_left
    (hslice_cd.of_le (mod_cast le_top)).contDiffAt le_rfl]
  have hslice_eq : (fun s : ℝ ↦ F (fun i ↦ circleLift (ρ.2 i u), s)) =
      (fun q : (Fin ρ.1 → ℝ) × ℝ ↦ F (q + (fun i ↦ circleLift (ρ.2 i u), 0))) ∘
        (ContinuousLinearMap.inr ℝ (Fin ρ.1 → ℝ) ℝ) := by
    ext s; simp
  rw [hslice_eq]
  have hshifted_cd : ContDiff ℝ ∞
      (fun q : (Fin ρ.1 → ℝ) × ℝ ↦ F (q + (fun i ↦ circleLift (ρ.2 i u), 0))) :=
    hF_smooth.comp ((contDiff_fst.add contDiff_const).prodMk (contDiff_snd.add contDiff_const))
  rw [(ContinuousLinearMap.inr ℝ (Fin ρ.1 → ℝ) ℝ).iteratedFDeriv_comp_right
    hshifted_cd t (mod_cast le_top)]
  rw [ContinuousLinearMap.inr_apply,
    iteratedFDeriv_comp_add_right (𝕜 := ℝ) (f := F)
      k (fun i ↦ circleLift (ρ.2 i u), (0 : ℝ)) (0, t)]
  simp [mulC, mul_comm]

private theorem norm_slice_iteratedFDeriv_le {M : ModulatedLCA G} (ρ : CharTuple M)
    (χ : PontryaginDual M.normOne) {F : (Fin ρ.1 → ℝ) × ℝ → ℂ} (hF_smooth : ContDiff ℝ ∞ F)
    (k : ℕ) (u : M.normOne) (t : ℝ) :
    ‖iteratedFDeriv ℝ k
        (fun s : ℝ ↦ star ((χ u : Circle) : ℂ) * F (fun i ↦ circleLift (ρ.2 i u), s)) t‖ ≤
      ‖iteratedFDeriv ℝ k F (fun i ↦ circleLift (ρ.2 i u), t)‖ := by
  rw [slice_iteratedFDeriv_eq ρ χ hF_smooth k u t, norm_smul, norm_star, Circle.norm_coe, one_mul]
  have hinr_norm : ‖ContinuousLinearMap.inr ℝ (Fin ρ.1 → ℝ) ℝ‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun s ↦ ?_
    simp
  have hle := (iteratedFDeriv ℝ k F (fun i ↦ circleLift (ρ.2 i u), t))
    |>.norm_compContinuousLinearMap_le (fun _ : Fin k ↦ ContinuousLinearMap.inr ℝ (Fin ρ.1 → ℝ) ℝ)
  refine hle.trans ?_
  have hprod : (∏ _i : Fin k, ‖ContinuousLinearMap.inr ℝ (Fin ρ.1 → ℝ) ℝ‖) ≤ 1 := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact pow_le_one₀ (norm_nonneg _) hinr_norm
  exact mul_le_of_le_one_right (norm_nonneg _) hprod

private theorem continuousOn_slice_jets {M : ModulatedLCA G} (ρ : CharTuple M)
    (χ : PontryaginDual M.normOne) {F : (Fin ρ.1 → ℝ) × ℝ → ℂ} (hF_smooth : ContDiff ℝ ∞ F)
    (hF_per : ∀ (x : Fin ρ.1 → ℝ) (m : Fin ρ.1 → ℤ) (t : ℝ),
      F (x + fun i ↦ (m i : ℝ), t) = F (x, t))
    (k : ℕ) :
    ContinuousOn
      (fun p : M.normOne × ℝ ↦
        iteratedFDeriv ℝ k
          (fun s : ℝ ↦ star ((χ p.1 : Circle) : ℂ) * F (fun i ↦ circleLift (ρ.2 i p.1), s)) p.2)
      (Set.univ ×ˢ Set.univ) := by
  rw [Set.univ_prod_univ, continuousOn_univ]
  have hjet_eq : (fun p : M.normOne × ℝ ↦
      iteratedFDeriv ℝ k
        (fun s : ℝ ↦ star ((χ p.1 : Circle) : ℂ) * F (fun i ↦ circleLift (ρ.2 i p.1), s)) p.2) =
      fun p : M.normOne × ℝ ↦
        star ((χ p.1 : Circle) : ℂ) •
          ((iteratedFDeriv ℝ k F (fun i ↦ circleLift (ρ.2 i p.1), p.2)).compContinuousLinearMap
            fun _ ↦ ContinuousLinearMap.inr ℝ (Fin ρ.1 → ℝ) ℝ) := by
    funext ⟨u, t⟩
    exact slice_iteratedFDeriv_eq ρ χ hF_smooth k u t
  rw [hjet_eq]
  have hχ_cont : Continuous (fun p : M.normOne × ℝ ↦ star ((χ p.1 : Circle) : ℂ)) :=
    continuous_star.comp (continuous_subtype_val.comp (χ.continuous.comp continuous_fst))
  have hD_per : ∀ (x : Fin ρ.1 → ℝ) (m : Fin ρ.1 → ℤ) (t : ℝ),
      iteratedFDeriv ℝ k F (x + fun i ↦ (m i : ℝ), t) = iteratedFDeriv ℝ k F (x, t) :=
    fun x m t ↦ by
      have heq : (fun q : (Fin ρ.1 → ℝ) × ℝ ↦ F (q + (fun i ↦ (m i : ℝ), 0))) = F := by
        ext ⟨y, s⟩; simpa using hF_per y m s
      have h := iteratedFDeriv_comp_add_right (𝕜 := ℝ) (f := F)
        k (fun i ↦ (m i : ℝ), (0 : ℝ)) (x, t)
      rw [heq] at h
      simpa using h.symm
  have hD_cont : Continuous (fun p : M.normOne × ℝ ↦
      iteratedFDeriv ℝ k F (fun i ↦ circleLift (ρ.2 i p.1), p.2)) := by
    have h1 := continuous_comp_pi_circleLift_prod_of_torusPeriodic
      (hF_smooth.continuous_iteratedFDeriv (m := k) (by exact_mod_cast le_top)) hD_per
    have h2 : Continuous (fun p : M.normOne × ℝ ↦ (fun i : Fin ρ.1 ↦ ρ.2 i p.1, p.2)) :=
      (continuous_pi fun i ↦ (ρ.2 i).continuous.comp continuous_fst).prodMk continuous_snd
    exact h1.comp h2
  let preComp :
      (((Fin ρ.1 → ℝ) × ℝ) [×k]→L[ℝ] ℂ) →L[ℝ] (ℝ [×k]→L[ℝ] ℂ) :=
    ContinuousMultilinearMap.compContinuousLinearMapL
      (fun _ : Fin k ↦ ContinuousLinearMap.inr ℝ (Fin ρ.1 → ℝ) ℝ)
  exact hχ_cont.smul (preComp.continuous.comp hD_cont)

/-- Helper factoring the Haar integral of a stage pullback over $G_1$. -/
private theorem integral_stage_pullback_eq {M : ModulatedLCA G} (ρ : CharTuple M)
    (χ : PontryaginDual M.normOne) (F : (Fin ρ.1 → ℝ) × ℝ → ℂ) (g : G) :
    (∫ u : M.normOne, star ((χ u : Circle) : ℂ) * F (M.charCoords ρ.2 ((u : G) * g))
        ∂(normOneHaar M)) =
      expCharFun (M.charCoords (fun _ : Fin 1 ↦ χ) g) *
        ∫ u : M.normOne, star ((χ u : Circle) : ℂ) * F (fun i ↦ circleLift (ρ.2 i u), M.logNorm g)
          ∂(normOneHaar M) := by
  let μ : Measure M.normOne := normOneHaar M
  have hshift := (MeasureTheory.integral_mul_right_eq_self (μ := μ)
    (fun u : M.normOne ↦ star ((χ u : Circle) : ℂ) * F (M.charCoords ρ.2 ((u : G) * g)))
    (M.projNormOne g)⁻¹).symm
  rw [hshift]
  have hsimp : (fun u : M.normOne ↦
      star ((χ (u * (M.projNormOne g)⁻¹) : Circle) : ℂ) *
        F (M.charCoords ρ.2 (((u * (M.projNormOne g)⁻¹ : M.normOne) : G) * g))) =
      fun u : M.normOne ↦ ((χ (M.projNormOne g) : Circle) : ℂ) *
        (star ((χ u : Circle) : ℂ) * F (fun i ↦ circleLift (ρ.2 i u), M.logNorm g)) := by
    ext u
    have hcoord : M.charCoords ρ.2 (((u * (M.projNormOne g)⁻¹ : M.normOne) : G) * g) =
        (fun i ↦ circleLift (ρ.2 i u), M.logNorm g) := by
      refine Prod.ext (funext fun i ↦ ?_) ?_
      · simp only [ModulatedLCA.charCoords_fst, M.projNormOne_mul, M.projNormOne_coe,
          inv_mul_cancel_right]
      · rw [ModulatedLCA.charCoords_snd, M.logNorm_mul, M.logNorm_coe, zero_add]
    rw [hcoord, map_mul, map_inv]
    have hstar_inv : star ((((χ (M.projNormOne g))⁻¹ : Circle) : ℂ)) =
        ((χ (M.projNormOne g) : Circle) : ℂ) := by
      rw [Circle.coe_inv_eq_conj]; simp
    rw [Circle.coe_mul, star_mul', hstar_inv]
    ring
  rw [hsimp, MeasureTheory.integral_const_mul]
  change ((χ (M.projNormOne g) : Circle) : ℂ) * _ =
    Complex.exp ((2 * Real.pi * circleLift (χ (M.projNormOne g)) : ℝ) * Complex.I) * _
  rw [complexExp_two_pi_mul_circleLift]

end SharedStageHelpers

/-! ### 3. $G_1$-isotypic Haar projector on $\mathcal{S}_I(G)$ -/

/-- Stage-level $G_1$-isotypic averaging map `TorusExpSchwartz d I →L[ℂ] TorusExpSchwartz 1 I`:
sends $F$ to $(y, t) \mapsto e^{2\pi i y} \int_{G_1} \overline{\chi(w)}\, F(x_\rho(w), t)\,
d\mu_{G_1}(w)$. -/
private def stageIsotypicExpCLM {M : ModulatedLCA G} {I : Set ℝ}
    (ρ : CharTuple M) (χ : PontryaginDual M.normOne) :
    TorusExpSchwartz ρ.1 I →L[ℂ] TorusExpSchwartz 1 I := by
  let μ : Measure M.normOne := normOneHaar M
  let wFun (F : TorusExpSchwartz ρ.1 I) (u : M.normOne) (t : ℝ) : ℂ :=
    star ((χ u : Circle) : ℂ) * F (fun i ↦ circleLift (ρ.2 i u), t)
  have hw_contDiff : ∀ (F : TorusExpSchwartz ρ.1 I) (u : M.normOne),
      ContDiff ℝ ∞ (wFun F u) := fun F u ↦
    contDiff_const.mul (F.contDiff.comp (contDiff_const.prodMk contDiff_id))
  have hw_jets : ∀ (F : TorusExpSchwartz ρ.1 I) (k : ℕ),
      ContinuousOn (fun p : M.normOne × ℝ ↦ iteratedFDeriv ℝ k (wFun F p.1) p.2)
        (Set.univ ×ˢ Set.univ) := fun F k ↦
    continuousOn_slice_jets ρ χ F.contDiff F.torusPeriodic k
  have hf_smooth : ∀ F : TorusExpSchwartz ρ.1 I,
      ContDiff ℝ ∞ (fun t : ℝ ↦ ∫ u : M.normOne, wFun F u t ∂μ) := fun F ↦ by
    rw [← contDiffOn_univ]
    exact TauCeti.contDiffOn_integral_of_continuous_jets (μ := μ) isOpen_univ
      (fun u ↦ (hw_contDiff F u).contDiffOn) (hw_jets F)
  have hf_deriv : ∀ (F : TorusExpSchwartz ρ.1 I) (k : ℕ) (t : ℝ),
      iteratedFDeriv ℝ k (fun s : ℝ ↦ ∫ u : M.normOne, wFun F u s ∂μ) t =
        ∫ u : M.normOne, iteratedFDeriv ℝ k (wFun F u) t ∂μ := fun F k t ↦
    TauCeti.iteratedFDeriv_integral_of_continuous_jets (μ := μ) isOpen_univ
      (fun u ↦ (hw_contDiff F u).contDiffOn) (hw_jets F) k (Set.mem_univ t)
  have hf_norm_le : ∀ (F : TorusExpSchwartz ρ.1 I) (σ : I) (k m : ℕ) (t : ℝ),
      Real.exp ((σ : ℝ) * t) * (1 + |t|) ^ k *
        ‖iteratedFDeriv ℝ m (fun s : ℝ ↦ ∫ u : M.normOne, wFun F u s ∂μ) t‖ ≤
        TorusExpSchwartz.seminorm σ k m F := fun F σ k m t ↦ by
    rw [hf_deriv F m t]
    have hpos : 0 < Real.exp ((σ : ℝ) * t) * (1 + |t|) ^ k := by positivity
    have hpt : ∀ u : M.normOne,
        ‖iteratedFDeriv ℝ m (wFun F u) t‖ ≤
          TorusExpSchwartz.seminorm σ k m F / (Real.exp ((σ : ℝ) * t) * (1 + |t|) ^ k) := fun u ↦ by
      rw [le_div_iff₀ hpos]
      calc ‖iteratedFDeriv ℝ m (wFun F u) t‖ * (Real.exp ((σ : ℝ) * t) * (1 + |t|) ^ k)
          = Real.exp ((σ : ℝ) * t) * (1 + |t|) ^ k * ‖iteratedFDeriv ℝ m (wFun F u) t‖ := by ring
        _ ≤ Real.exp ((σ : ℝ) * t) * (1 + |t|) ^ k *
            ‖iteratedFDeriv ℝ m F (fun i ↦ circleLift (ρ.2 i u), t)‖ := by
            gcongr; exact norm_slice_iteratedFDeriv_le ρ χ F.contDiff m u t
        _ ≤ TorusExpSchwartz.seminorm σ k m F :=
            TorusExpSchwartz.le_seminorm σ k m F (fun i ↦ circleLift (ρ.2 i u), t)
    have hnorm : ‖∫ u : M.normOne, iteratedFDeriv ℝ m (wFun F u) t ∂μ‖ ≤
        TorusExpSchwartz.seminorm σ k m F / (Real.exp ((σ : ℝ) * t) * (1 + |t|) ^ k) := by
      have hle := MeasureTheory.norm_integral_le_of_norm_le_const (μ := μ) (ae_of_all _ hpt)
      have hprob : (μ Set.univ).toReal = 1 := by simp [μ]
      simpa [hprob] using hle
    calc Real.exp ((σ : ℝ) * t) * (1 + |t|) ^ k *
          ‖∫ u : M.normOne, iteratedFDeriv ℝ m (wFun F u) t ∂μ‖
        ≤ Real.exp ((σ : ℝ) * t) * (1 + |t|) ^ k *
          (TorusExpSchwartz.seminorm σ k m F / (Real.exp ((σ : ℝ) * t) * (1 + |t|) ^ k)) := by
          gcongr
      _ = TorusExpSchwartz.seminorm σ k m F := mul_div_cancel₀ _ hpos.ne'
  choose Cexp hCexp_nn hCexp using exists_bound_iteratedFDeriv_expCharFun
  let L : TorusExpSchwartz ρ.1 I →ₗ[ℂ] TorusExpSchwartz 1 I :=
    { toFun := fun F ↦
        { toFun := fun p ↦ expCharFun p * ∫ u : M.normOne, wFun F u p.2 ∂μ
          smooth' := contDiff_expCharFun.mul ((hf_smooth F).comp contDiff_snd)
          torusPeriodic' := fun x m t ↦ by rw [expCharFun_torusPeriodic x m t]
          decay' := fun σ k n ↦ by
            refine ⟨∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) * Cexp j *
                TorusExpSchwartz.seminorm σ k (n - j) F, fun p ↦ ?_⟩
            have hleib :
                ‖iteratedFDeriv ℝ n (fun q : (Fin 1 → ℝ) × ℝ ↦
                    expCharFun q * ∫ u : M.normOne, wFun F u q.2 ∂μ) p‖ ≤
                  ∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) *
                    ‖iteratedFDeriv ℝ j expCharFun p‖ *
                    ‖iteratedFDeriv ℝ (n - j)
                      (fun q : (Fin 1 → ℝ) × ℝ ↦ ∫ u : M.normOne, wFun F u q.2 ∂μ) p‖ :=
              norm_iteratedFDeriv_mul_le contDiff_expCharFun
                ((hf_smooth F).comp contDiff_snd) p (n := n) (mod_cast le_top)
            calc Real.exp ((σ : ℝ) * p.2) * (1 + |p.2|) ^ k *
                  ‖iteratedFDeriv ℝ n (fun q : (Fin 1 → ℝ) × ℝ ↦
                    expCharFun q * ∫ u : M.normOne, wFun F u q.2 ∂μ) p‖
                ≤ Real.exp ((σ : ℝ) * p.2) * (1 + |p.2|) ^ k *
                  ∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) *
                    ‖iteratedFDeriv ℝ j expCharFun p‖ *
                    ‖iteratedFDeriv ℝ (n - j)
                      (fun q : (Fin 1 → ℝ) × ℝ ↦ ∫ u : M.normOne, wFun F u q.2 ∂μ) p‖ :=
                  mul_le_mul_of_nonneg_left hleib (by positivity)
              _ = ∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) *
                    ‖iteratedFDeriv ℝ j expCharFun p‖ *
                    (Real.exp ((σ : ℝ) * p.2) * (1 + |p.2|) ^ k *
                      ‖iteratedFDeriv ℝ (n - j)
                        (fun q : (Fin 1 → ℝ) × ℝ ↦ ∫ u : M.normOne, wFun F u q.2 ∂μ) p‖) := by
                  rw [Finset.mul_sum]; congr 1 with j; ring
              _ ≤ ∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) * Cexp j *
                    TorusExpSchwartz.seminorm σ k (n - j) F := by
                  refine Finset.sum_le_sum fun j _ ↦ ?_
                  have h1 := hCexp j p
                  have hsnd := TauCeti.norm_iteratedFDeriv_comp_snd_le (𝕜 := ℝ)
                    (f := fun s : ℝ ↦ ∫ u : M.normOne, wFun F u s ∂μ) p (i := n - j)
                  have h2 : Real.exp ((σ : ℝ) * p.2) * (1 + |p.2|) ^ k *
                      ‖iteratedFDeriv ℝ (n - j)
                        (fun q : (Fin 1 → ℝ) × ℝ ↦ ∫ u : M.normOne, wFun F u q.2 ∂μ) p‖ ≤
                      TorusExpSchwartz.seminorm σ k (n - j) F :=
                    (mul_le_mul_of_nonneg_left hsnd (by positivity)).trans
                      (hf_norm_le F σ k (n - j) p.2)
                  calc (n.choose j : ℝ) * ‖iteratedFDeriv ℝ j expCharFun p‖ *
                        (Real.exp ((σ : ℝ) * p.2) * (1 + |p.2|) ^ k *
                          ‖iteratedFDeriv ℝ (n - j)
                            (fun q : (Fin 1 → ℝ) × ℝ ↦ ∫ u : M.normOne, wFun F u q.2 ∂μ) p‖)
                      ≤ (n.choose j : ℝ) * Cexp j *
                        (Real.exp ((σ : ℝ) * p.2) * (1 + |p.2|) ^ k *
                          ‖iteratedFDeriv ℝ (n - j)
                            (fun q : (Fin 1 → ℝ) × ℝ ↦ ∫ u : M.normOne, wFun F u q.2 ∂μ) p‖) := by
                        gcongr
                    _ ≤ (n.choose j : ℝ) * Cexp j *
                        TorusExpSchwartz.seminorm σ k (n - j) F := by
                        have := hCexp_nn j; gcongr }
      map_add' := fun F₁ F₂ ↦ TorusExpSchwartz.ext fun p ↦ by
        have hint : ∀ F : TorusExpSchwartz ρ.1 I, Integrable (fun u : M.normOne ↦ wFun F u p.2) μ :=
          fun F ↦ by
            have hcont : Continuous (fun u : M.normOne ↦ wFun F u p.2) := by
              have h := hw_jets F 0
              rw [Set.univ_prod_univ, continuousOn_univ] at h
              have hcomp := h.comp (continuous_id.prodMk continuous_const :
                Continuous fun u : M.normOne ↦ (u, p.2))
              have h0 := (continuousMultilinearCurryFin0 ℝ ℝ ℂ).continuous.comp hcomp
              simpa [Function.comp_def, iteratedFDeriv_zero_apply] using h0
            exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
        have hadd_eq : (fun u : M.normOne ↦ wFun (F₁ + F₂) u p.2) =
            fun u ↦ wFun F₁ u p.2 + wFun F₂ u p.2 := by ext u; simp [wFun, mul_add]
        change expCharFun p * (∫ u, wFun (F₁ + F₂) u p.2 ∂μ) =
          expCharFun p * (∫ u, wFun F₁ u p.2 ∂μ) + expCharFun p * (∫ u, wFun F₂ u p.2 ∂μ)
        rw [hadd_eq, MeasureTheory.integral_add (hint F₁) (hint F₂), mul_add]
      map_smul' := fun c F ↦ TorusExpSchwartz.ext fun p ↦ by
        have hsmul_eq : (fun u : M.normOne ↦ wFun (c • F) u p.2) =
            fun u ↦ c * wFun F u p.2 := by ext u; simp [wFun]; ring
        change expCharFun p * (∫ u, wFun (c • F) u p.2 ∂μ) =
          c * (expCharFun p * (∫ u, wFun F u p.2 ∂μ))
        rw [hsmul_eq, MeasureTheory.integral_const_mul]; ring }
  refine { toLinearMap := L, cont := ?_ }
  refine WithSeminorms.continuous_of_isBounded (TorusExpSchwartz.withSeminorms ρ.1 I)
    (TorusExpSchwartz.withSeminorms 1 I) L fun ⟨σ, k, n⟩ ↦ ?_
  let s : Finset (I × ℕ × ℕ) := (Finset.range (n + 1)).image fun j ↦ (σ, k, n - j)
  let Ctot : ℝ≥0 := ⟨∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) * Cexp j,
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (Nat.cast_nonneg _) (hCexp_nn j)⟩
  refine ⟨s, Ctot, fun F ↦ ?_⟩
  refine TorusExpSchwartz.seminorm_le_bound σ k n (L F) fun p ↦ ?_
  have hleib :
      ‖iteratedFDeriv ℝ n (fun q : (Fin 1 → ℝ) × ℝ ↦
          expCharFun q * ∫ u : M.normOne, wFun F u q.2 ∂μ) p‖ ≤
        ∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) *
          ‖iteratedFDeriv ℝ j expCharFun p‖ *
          ‖iteratedFDeriv ℝ (n - j)
            (fun q : (Fin 1 → ℝ) × ℝ ↦ ∫ u : M.normOne, wFun F u q.2 ∂μ) p‖ :=
    norm_iteratedFDeriv_mul_le contDiff_expCharFun
      ((hf_smooth F).comp contDiff_snd) p (n := n) (mod_cast le_top)
  have hsup_le : ∀ j ∈ Finset.range (n + 1),
      TorusExpSchwartz.seminorm σ k (n - j) F ≤
        (s.sup (TorusExpSchwartz.seminormFamily ρ.1 I)) F := fun j hj ↦ by
    have hmem : (σ, k, n - j) ∈ s := Finset.mem_image.mpr ⟨j, hj, rfl⟩
    exact Seminorm.le_def.mp (Finset.le_sup (f := TorusExpSchwartz.seminormFamily ρ.1 I) hmem) F
  calc Real.exp ((σ : ℝ) * p.2) * (1 + |p.2|) ^ k *
        ‖iteratedFDeriv ℝ n (fun q : (Fin 1 → ℝ) × ℝ ↦
          expCharFun q * ∫ u : M.normOne, wFun F u q.2 ∂μ) p‖
      ≤ Real.exp ((σ : ℝ) * p.2) * (1 + |p.2|) ^ k *
        ∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) *
          ‖iteratedFDeriv ℝ j expCharFun p‖ *
          ‖iteratedFDeriv ℝ (n - j)
            (fun q : (Fin 1 → ℝ) × ℝ ↦ ∫ u : M.normOne, wFun F u q.2 ∂μ) p‖ :=
        mul_le_mul_of_nonneg_left hleib (by positivity)
    _ = ∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) *
          ‖iteratedFDeriv ℝ j expCharFun p‖ *
          (Real.exp ((σ : ℝ) * p.2) * (1 + |p.2|) ^ k *
            ‖iteratedFDeriv ℝ (n - j)
              (fun q : (Fin 1 → ℝ) × ℝ ↦ ∫ u : M.normOne, wFun F u q.2 ∂μ) p‖) := by
        rw [Finset.mul_sum]; congr 1 with j; ring
    _ ≤ ∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) * Cexp j *
          (s.sup (TorusExpSchwartz.seminormFamily ρ.1 I)) F := by
        refine Finset.sum_le_sum fun j hj ↦ ?_
        have h1 := hCexp j p
        have hsnd := TauCeti.norm_iteratedFDeriv_comp_snd_le (𝕜 := ℝ)
          (f := fun s : ℝ ↦ ∫ u : M.normOne, wFun F u s ∂μ) p (i := n - j)
        have h2 : Real.exp ((σ : ℝ) * p.2) * (1 + |p.2|) ^ k *
            ‖iteratedFDeriv ℝ (n - j)
              (fun q : (Fin 1 → ℝ) × ℝ ↦ ∫ u : M.normOne, wFun F u q.2 ∂μ) p‖ ≤
            (s.sup (TorusExpSchwartz.seminormFamily ρ.1 I)) F :=
          (mul_le_mul_of_nonneg_left hsnd (by positivity)).trans
            ((hf_norm_le F σ k (n - j) p.2).trans (hsup_le j hj))
        calc (n.choose j : ℝ) * ‖iteratedFDeriv ℝ j expCharFun p‖ *
              (Real.exp ((σ : ℝ) * p.2) * (1 + |p.2|) ^ k *
                ‖iteratedFDeriv ℝ (n - j)
                  (fun q : (Fin 1 → ℝ) × ℝ ↦ ∫ u : M.normOne, wFun F u q.2 ∂μ) p‖)
            ≤ (n.choose j : ℝ) * Cexp j *
              (Real.exp ((σ : ℝ) * p.2) * (1 + |p.2|) ^ k *
                ‖iteratedFDeriv ℝ (n - j)
                  (fun q : (Fin 1 → ℝ) × ℝ ↦ ∫ u : M.normOne, wFun F u q.2 ∂μ) p‖) := by gcongr
          _ ≤ (n.choose j : ℝ) * Cexp j *
              (s.sup (TorusExpSchwartz.seminormFamily ρ.1 I)) F := by
              have := hCexp_nn j; gcongr
    _ = (Ctot • s.sup (TorusExpSchwartz.seminormFamily ρ.1 I)) F := by
        change _ = (∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) * Cexp j) * _
        rw [Finset.sum_mul]

private theorem stageIsotypicExpCLM_apply {M : ModulatedLCA G} {I : Set ℝ}
    (ρ : CharTuple M) (χ : PontryaginDual M.normOne) (F : TorusExpSchwartz ρ.1 I)
    (p : (Fin 1 → ℝ) × ℝ) :
    stageIsotypicExpCLM ρ χ F p =
      expCharFun p *
        ∫ u : M.normOne, star ((χ u : Circle) : ℂ) * F (fun i ↦ circleLift (ρ.2 i u), p.2)
          ∂(normOneHaar M) := rfl

namespace ModulatedExpSchwartz

variable {M : ModulatedLCA G} {I : Set ℝ}

/-- The $G_1$-isotypic Haar projector $\Pi_\chi : \mathcal{S}_I(G) \to \mathcal{S}_I(G)$
associated to a character $\chi \in \widehat{G_1}$:
$$(\Pi_\chi \phi)(g) = \int_{G_1} \overline{\chi(u)}\, \phi(u \cdot g)\, d\mu_{G_1}(u).$$ -/
def isotypicProjCLM (χ : PontryaginDual M.normOne) :
    ModulatedExpSchwartz M I →L[ℂ] ModulatedExpSchwartz M I :=
  let μ : Measure M.normOne := normOneHaar M
  let χTuple : CharTuple M := ⟨1, fun _ ↦ χ⟩
  let toFunIso (φ : ModulatedExpSchwartz M I) : ModulatedExpSchwartz M I :=
    { toFun := fun g ↦ ∫ u : M.normOne, star ((χ u : Circle) : ℂ) * φ ((u : G) * g) ∂μ
      exists_stage' := by
        obtain ⟨ρ, F, hF⟩ := φ.exists_stage
        refine ⟨χTuple, stageIsotypicExpCLM ρ χ F, fun g ↦ ?_⟩
        have heq : (fun u : M.normOne ↦ star ((χ u : Circle) : ℂ) * φ ((u : G) * g)) =
            fun u ↦ star ((χ u : Circle) : ℂ) * F (M.charCoords ρ.2 ((u : G) * g)) := by
          ext u; rw [hF]
        rw [heq, stageIsotypicExpCLM_apply]
        exact integral_stage_pullback_eq ρ χ F g }
  liftCLM
    { toFun := toFunIso
      map_add' := fun φ₁ φ₂ ↦ ext fun g ↦ by
        have hint : ∀ φ : ModulatedExpSchwartz M I,
            Integrable (fun u : M.normOne ↦ star ((χ u : Circle) : ℂ) * φ ((u : G) * g)) μ :=
          fun φ ↦ ((continuous_star.comp (continuous_subtype_val.comp χ.continuous)).mul
            (φ.continuous.comp ((continuous_subtype_val).mul continuous_const)))
            |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
        have hadd : (fun u : M.normOne ↦
            star ((χ u : Circle) : ℂ) * (φ₁ + φ₂) ((u : G) * g)) =
            fun u ↦ star ((χ u : Circle) : ℂ) * φ₁ ((u : G) * g) +
              star ((χ u : Circle) : ℂ) * φ₂ ((u : G) * g) := by
          ext u; simp [mul_add]
        change (∫ u, star ((χ u : Circle) : ℂ) * (φ₁ + φ₂) ((u : G) * g) ∂μ) =
          (∫ u, star ((χ u : Circle) : ℂ) * φ₁ ((u : G) * g) ∂μ) +
          (∫ u, star ((χ u : Circle) : ℂ) * φ₂ ((u : G) * g) ∂μ)
        rw [hadd, MeasureTheory.integral_add (hint φ₁) (hint φ₂)]
      map_smul' := fun c φ ↦ ext fun g ↦ by
        have hsmul : (fun u : M.normOne ↦
            star ((χ u : Circle) : ℂ) * (c • φ) ((u : G) * g)) =
            fun u ↦ c * (star ((χ u : Circle) : ℂ) * φ ((u : G) * g)) := by
          ext u; simp; ring
        change (∫ u, star ((χ u : Circle) : ℂ) * (c • φ) ((u : G) * g) ∂μ) =
          c * ∫ u, star ((χ u : Circle) : ℂ) * φ ((u : G) * g) ∂μ
        rw [hsmul, MeasureTheory.integral_const_mul] }
    fun ρ ↦ by
      have hcomp : (toFunIso ∘ stageLinearMap M I ρ) =
          stageCLM M I χTuple ∘ stageIsotypicExpCLM ρ χ := by
        ext F g
        change (∫ u : M.normOne,
            star ((χ u : Circle) : ℂ) * F (M.charCoords ρ.2 ((u : G) * g)) ∂μ) =
          stageIsotypicExpCLM ρ χ F (M.charCoords χTuple.2 g)
        rw [stageIsotypicExpCLM_apply]
        exact integral_stage_pullback_eq ρ χ F g
      change Continuous (toFunIso ∘ stageLinearMap M I ρ)
      rw [hcomp]
      exact (stageCLM M I χTuple).continuous.comp (stageIsotypicExpCLM ρ χ).continuous

@[simp]
theorem isotypicProjCLM_apply (χ : PontryaginDual M.normOne)
    (φ : ModulatedExpSchwartz M I) (g : G) :
    isotypicProjCLM (M := M) (I := I) χ φ g =
      ∫ u : M.normOne, star ((χ u : Circle) : ℂ) * φ ((u : G) * g) ∂(normOneHaar M) := by
  rfl

/-- Left $G_1$-equivariance of $\Pi_\chi \phi$: $(\Pi_\chi \phi)(v \cdot g) =
\chi(v)\, (\Pi_\chi \phi)(g)$ for all $v \in G_1$. -/
theorem isotypicProjCLM_mul_normOne (χ : PontryaginDual M.normOne)
    (φ : ModulatedExpSchwartz M I) (v : M.normOne) (g : G) :
    isotypicProjCLM χ φ ((v : G) * g) = ((χ v : Circle) : ℂ) * isotypicProjCLM χ φ g := by
  let μ : Measure M.normOne := normOneHaar M
  rw [isotypicProjCLM_apply, isotypicProjCLM_apply]
  have hshift := (MeasureTheory.integral_mul_right_eq_self (μ := μ)
    (fun u : M.normOne ↦ star ((χ u : Circle) : ℂ) * φ ((u : G) * ((v : G) * g))) v⁻¹).symm
  rw [hshift, ← MeasureTheory.integral_const_mul]
  congr 1 with u
  have hmul : ((u * v⁻¹ : M.normOne) : G) * ((v : G) * g) = (u : G) * g := by
    simp only [Subgroup.coe_mul, Subgroup.coe_inv]
    group
  rw [hmul, map_mul, map_inv, Circle.coe_mul, star_mul', Circle.coe_inv_eq_conj]
  simp only [Complex.star_def, starRingEnd_self_apply]
  ring

/-- Idempotence of the $G_1$-isotypic projector $\Pi_\chi$ on $\mathcal{S}_I(G)$. -/
@[simp]
theorem isotypicProjCLM_idempotent (χ : PontryaginDual M.normOne)
    (φ : ModulatedExpSchwartz M I) :
    isotypicProjCLM χ (isotypicProjCLM χ φ) = isotypicProjCLM χ φ := by
  ext g
  rw [isotypicProjCLM_apply]
  have hrew : (fun u : M.normOne ↦
      star ((χ u : Circle) : ℂ) * isotypicProjCLM χ φ ((u : G) * g)) =
      fun u : M.normOne ↦
        (star ((χ u : Circle) : ℂ) * ((χ u : Circle) : ℂ)) * isotypicProjCLM χ φ g := by
    ext u
    rw [isotypicProjCLM_mul_normOne, mul_assoc]
  rw [hrew, MeasureTheory.integral_mul_const, integral_star_character_mul_character_self, one_mul]

/-- Pairwise orthogonality of distinct $G_1$-isotypic projectors on $\mathcal{S}_I(G)$. -/
theorem isotypicProjCLM_comp_of_ne {χ₁ χ₂ : PontryaginDual M.normOne} (hne : χ₁ ≠ χ₂)
    (φ : ModulatedExpSchwartz M I) :
    isotypicProjCLM χ₁ (isotypicProjCLM χ₂ φ) = 0 := by
  ext g
  rw [isotypicProjCLM_apply, zero_apply]
  have hrew : (fun u : M.normOne ↦
      star ((χ₁ u : Circle) : ℂ) * isotypicProjCLM χ₂ φ ((u : G) * g)) =
      fun u : M.normOne ↦
        (star ((χ₁ u : Circle) : ℂ) * ((χ₂ u : Circle) : ℂ)) * isotypicProjCLM χ₂ φ g := by
    ext u
    rw [isotypicProjCLM_mul_normOne, mul_assoc]
  rw [hrew, MeasureTheory.integral_mul_const, integral_star_character_mul_character_of_ne hne,
    zero_mul]

/-- $\Pi_\chi$ commutes with monotonicity inclusions $\mathcal{S}_J(G) \to \mathcal{S}_I(G)$. -/
theorem inclCLM_isotypicProjCLM {I J : Set ℝ} (hIJ : I ⊆ J)
    (χ : PontryaginDual M.normOne) (φ : ModulatedExpSchwartz M J) :
    inclCLM hIJ (isotypicProjCLM χ φ) = isotypicProjCLM χ (inclCLM hIJ φ) := by
  ext g
  simp only [inclCLM_apply, isotypicProjCLM_apply]

/-- $\Pi_\chi$ commutes with all translations $T_h$ ($h \in G$), because $G$ is abelian. -/
theorem translateCLM_isotypicProjCLM (h : G) (χ : PontryaginDual M.normOne)
    (φ : ModulatedExpSchwartz M I) :
    translateCLM h (isotypicProjCLM χ φ) = isotypicProjCLM χ (translateCLM h φ) := by
  ext g
  simp only [translateCLM_apply, isotypicProjCLM_apply]
  congr 1 with u
  rw [mul_assoc]

/-- $\Pi_\chi$ commutes with the monogenic difference operator $P_\gamma$. -/
theorem diffOpCLM_isotypicProjCLM (γ : G) (χ : PontryaginDual M.normOne)
    (φ : ModulatedExpSchwartz M I) :
    diffOpCLM γ (isotypicProjCLM χ φ) = isotypicProjCLM χ (diffOpCLM γ φ) := by
  ext g
  simp only [diffOpCLM_apply, isotypicProjCLM_apply]
  have h1 := congrArg (fun u : ModulatedExpSchwartz M I ↦ u g)
    (translateCLM_isotypicProjCLM γ χ φ)
  have hint : ∀ ψ : ModulatedExpSchwartz M I,
      Integrable (fun u : M.normOne ↦ star ((χ u : Circle) : ℂ) * ψ ((u : G) * g))
        (normOneHaar M) :=
    fun ψ ↦ ((continuous_star.comp (continuous_subtype_val.comp χ.continuous)).mul
      (ψ.continuous.comp (continuous_subtype_val.mul continuous_const)))
      |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hsub : (fun u : M.normOne ↦
      star ((χ u : Circle) : ℂ) * (φ ((u : G) * g) - φ ((u : G) * g * γ))) =
      fun u ↦ star ((χ u : Circle) : ℂ) * φ ((u : G) * g) -
        star ((χ u : Circle) : ℂ) * (translateCLM γ φ) ((u : G) * g) := by
    ext u; simp [mul_sub]
  rw [hsub, MeasureTheory.integral_sub (hint φ) (hint (translateCLM γ φ))]
  simpa [translateCLM_apply] using congrArg (fun z ↦ isotypicProjCLM χ φ g - z) h1

/-- The $\chi$-isotypic subspace $\mathcal{S}_I(G)_\chi$ consisting of all $\phi \in
\mathcal{S}_I(G)$ transforming by $\phi(v \cdot g) = \chi(v)\,\phi(g)$ for all $v \in G_1$ and
$g \in G$. -/
def isotypicSubmodule (M : ModulatedLCA G) (I : Set ℝ) (χ : PontryaginDual M.normOne) :
    Submodule ℂ (ModulatedExpSchwartz M I) where
  carrier := {φ | ∀ (v : M.normOne) (g : G), φ ((v : G) * g) = ((χ v : Circle) : ℂ) * φ g}
  zero_mem' _ _ := by simp
  add_mem' hφ hψ v g := by simp [hφ v g, hψ v g, mul_add]
  smul_mem' c _ hφ v g := by simp [hφ v g]; ring

@[simp]
theorem mem_isotypicSubmodule_iff (χ : PontryaginDual M.normOne) (φ : ModulatedExpSchwartz M I) :
    φ ∈ isotypicSubmodule M I χ ↔
      ∀ (v : M.normOne) (g : G), φ ((v : G) * g) = ((χ v : Circle) : ℂ) * φ g :=
  Iff.rfl

/-- The image of $\Pi_\chi$ on $\mathcal{S}_I(G)$ lies in the $\chi$-isotypic submodule. -/
theorem isotypicProjCLM_mem_isotypicSubmodule (χ : PontryaginDual M.normOne)
    (φ : ModulatedExpSchwartz M I) :
    isotypicProjCLM χ φ ∈ isotypicSubmodule M I χ :=
  isotypicProjCLM_mul_normOne χ φ

/-- $\Pi_\chi$ fixes every element of $\mathcal{S}_I(G)_\chi$. -/
theorem isotypicProjCLM_eq_self_of_mem {χ : PontryaginDual M.normOne}
    {φ : ModulatedExpSchwartz M I} (hφ : φ ∈ isotypicSubmodule M I χ) :
    isotypicProjCLM χ φ = φ := by
  ext g
  simp only [isotypicProjCLM_apply]
  have hrew : (fun u : M.normOne ↦ star ((χ u : Circle) : ℂ) * φ ((u : G) * g)) =
      fun u ↦ (star ((χ u : Circle) : ℂ) * ((χ u : Circle) : ℂ)) * φ g := by
    ext u; rw [hφ u g, mul_assoc]
  rw [hrew, MeasureTheory.integral_mul_const, integral_star_character_mul_character_self, one_mul]

/-- Characterization of $\mathcal{S}_I(G)_\chi$ as the fixed-point subspace of $\Pi_\chi$. -/
theorem mem_isotypicSubmodule_iff_isotypicProjCLM_eq (χ : PontryaginDual M.normOne)
    (φ : ModulatedExpSchwartz M I) :
    φ ∈ isotypicSubmodule M I χ ↔ isotypicProjCLM χ φ = φ :=
  ⟨isotypicProjCLM_eq_self_of_mem, fun h ↦ h ▸ isotypicProjCLM_mem_isotypicSubmodule χ φ⟩

/-- Identification of $\mathcal{S}_I(G)_\chi$ with the range of $\Pi_\chi$. -/
theorem isotypicSubmodule_eq_range_isotypicProjCLM (χ : PontryaginDual M.normOne) :
    isotypicSubmodule M I χ =
      LinearMap.range (isotypicProjCLM (M := M) (I := I) χ).toLinearMap := by
  ext φ
  constructor
  · intro hφ
    exact ⟨φ, isotypicProjCLM_eq_self_of_mem hφ⟩
  · rintro ⟨ψ, rfl⟩
    exact isotypicProjCLM_mem_isotypicSubmodule χ ψ

/-- The $\chi$-isotypic subspace $\mathcal{S}_I(G)_\chi$ is closed whenever $I$ is nonempty. -/
theorem isClosed_isotypicSubmodule (hI : I.Nonempty) (χ : PontryaginDual M.normOne) :
    IsClosed (isotypicSubmodule M I χ : Set (ModulatedExpSchwartz M I)) := by
  have : T2Space (ModulatedExpSchwartz M I) := t2Space_of_nonempty hI
  have heq : (isotypicSubmodule M I χ : Set (ModulatedExpSchwartz M I)) =
      {φ | isotypicProjCLM χ φ = φ} := by
    ext φ; exact mem_isotypicSubmodule_iff_isotypicProjCLM_eq χ φ
  rw [heq]
  exact isClosed_eq (isotypicProjCLM χ).continuous continuous_id

end ModulatedExpSchwartz

/-! ### 4. $G_1$-isotypic Haar projector on $\mathcal{S}(G/\gamma^{\mathbb{Z}})$ -/

/-- Stage-level $G_1$-isotypic averaging on twisted periodic functions:
sends $H \in \text{TorusPeriodicSmooth } d\;\theta_\rho\;a$ to
$(y, t) \mapsto e^{2\pi i y} \int_{G_1} \overline{\chi(w)}\, H(x_\rho(w), t)\, d\mu_{G_1}(w)$. -/
private def stageIsotypicPeriodicCLM {M : ModulatedLCA G} {γ : G}
    [Fact (0 < M.logPeriod γ)] (ρ : CharTuple M) (χ : PontryaginDual M.normOne) :
    TorusPeriodicSmooth ρ.1 (M.charTwist ρ.2 γ) (M.logPeriod γ) →L[ℂ]
      TorusPeriodicSmooth 1 (M.charTwist (fun _ : Fin 1 ↦ χ) γ) (M.logPeriod γ) := by
  have ha : 0 < M.logPeriod γ := Fact.out
  let μ : Measure M.normOne := normOneHaar M
  let wFun (H : TorusPeriodicSmooth ρ.1 (M.charTwist ρ.2 γ) (M.logPeriod γ))
      (u : M.normOne) (t : ℝ) : ℂ :=
    star ((χ u : Circle) : ℂ) * H (fun i ↦ circleLift (ρ.2 i u), t)
  have hw_contDiff : ∀ H u, ContDiff ℝ ∞ (wFun H u) := fun H u ↦
    contDiff_const.mul (H.contDiff.comp (contDiff_const.prodMk contDiff_id))
  have hw_jets : ∀ H (k : ℕ),
      ContinuousOn (fun p : M.normOne × ℝ ↦ iteratedFDeriv ℝ k (wFun H p.1) p.2)
        (Set.univ ×ˢ Set.univ) := fun H k ↦
    continuousOn_slice_jets ρ χ H.contDiff H.torusPeriodic k
  have hf_smooth : ∀ H, ContDiff ℝ ∞ (fun t : ℝ ↦ ∫ u : M.normOne, wFun H u t ∂μ) := fun H ↦ by
    rw [← contDiffOn_univ]
    exact TauCeti.contDiffOn_integral_of_continuous_jets (μ := μ) isOpen_univ
      (fun u ↦ (hw_contDiff H u).contDiffOn) (hw_jets H)
  have hf_deriv : ∀ H (k : ℕ) (t : ℝ),
      iteratedFDeriv ℝ k (fun s : ℝ ↦ ∫ u : M.normOne, wFun H u s ∂μ) t =
        ∫ u : M.normOne, iteratedFDeriv ℝ k (wFun H u) t ∂μ := fun H k t ↦
    TauCeti.iteratedFDeriv_integral_of_continuous_jets (μ := μ) isOpen_univ
      (fun u ↦ (hw_contDiff H u).contDiffOn) (hw_jets H) k (Set.mem_univ t)
  have hf_norm_le : ∀ H (m : ℕ) (t : ℝ),
      ‖iteratedFDeriv ℝ m (fun s : ℝ ↦ ∫ u : M.normOne, wFun H u s ∂μ) t‖ ≤
        TorusPeriodicSmooth.seminormVal m H := fun H m t ↦ by
    rw [hf_deriv H m t]
    have hpt : ∀ u : M.normOne,
        ‖iteratedFDeriv ℝ m (wFun H u) t‖ ≤ TorusPeriodicSmooth.seminormVal m H := fun u ↦
      (norm_slice_iteratedFDeriv_le ρ χ H.contDiff m u t).trans
        (TorusPeriodicSmooth.le_seminormVal ha m H (fun i ↦ circleLift (ρ.2 i u), t))
    have hle := MeasureTheory.norm_integral_le_of_norm_le_const (μ := μ) (ae_of_all _ hpt)
    have hprob : (μ Set.univ).toReal = 1 := by simp [μ]
    simpa [hprob] using hle
  choose Cexp hCexp_nn hCexp using exists_bound_iteratedFDeriv_expCharFun
  let L : TorusPeriodicSmooth ρ.1 (M.charTwist ρ.2 γ) (M.logPeriod γ) →ₗ[ℂ]
      TorusPeriodicSmooth 1 (M.charTwist (fun _ : Fin 1 ↦ χ) γ) (M.logPeriod γ) :=
    { toFun := fun H ↦
        { toFun := fun p ↦ expCharFun p * ∫ u : M.normOne, wFun H u p.2 ∂μ
          smooth' := contDiff_expCharFun.mul ((hf_smooth H).comp contDiff_snd)
          torusPeriodic' := fun x m t ↦ by rw [expCharFun_torusPeriodic x m t]
          shiftPeriodic' := fun x t ↦ by
            change expCharFun (x + M.charTwist (fun _ : Fin 1 ↦ χ) γ, t + M.logPeriod γ) *
                (∫ u : M.normOne, star ((χ u : Circle) : ℂ) *
                  H (fun i ↦ circleLift (ρ.2 i u), t + M.logPeriod γ) ∂μ) =
              expCharFun (x, t) *
                (∫ u : M.normOne, star ((χ u : Circle) : ℂ) *
                  H (fun i ↦ circleLift (ρ.2 i u), t) ∂μ)
            have hexp_shift :
                expCharFun (x + M.charTwist (fun _ : Fin 1 ↦ χ) γ, t + M.logPeriod γ) =
                  expCharFun (x, t) * ((χ (M.projNormOne γ) : Circle) : ℂ) := by
              change Complex.exp
                  (((2 * Real.pi * (x 0 + circleLift (χ (M.projNormOne γ))) : ℝ) : ℂ) *
                    Complex.I) =
                Complex.exp (((2 * Real.pi * x 0 : ℝ) : ℂ) * Complex.I) *
                  ((χ (M.projNormOne γ) : Circle) : ℂ)
              rw [mul_add, Complex.ofReal_add, add_mul, Complex.exp_add,
                complexExp_two_pi_mul_circleLift]
            rw [hexp_shift, mul_assoc]
            congr 1
            have hshift := (MeasureTheory.integral_mul_right_eq_self (μ := μ)
              (fun u : M.normOne ↦ star ((χ u : Circle) : ℂ) *
                H (fun i ↦ circleLift (ρ.2 i u), t + M.logPeriod γ))
              (M.projNormOne γ)).symm
            rw [hshift, ← MeasureTheory.integral_const_mul]
            congr 1 with u
            have hH_shift : H (fun i ↦ circleLift (ρ.2 i (u * M.projNormOne γ)),
                t + M.logPeriod γ) = H (fun i ↦ circleLift (ρ.2 i u), t) := by
              have hex : ∀ i : Fin ρ.1, ∃ m : ℤ,
                  circleLift (ρ.2 i (u * M.projNormOne γ)) =
                    circleLift (ρ.2 i u) + M.charTwist ρ.2 γ i + m := fun i ↦ by
                rw [map_mul]
                exact exists_int_circleLift_mul _ _
              choose m hm using hex
              have hvec : (fun i ↦ circleLift (ρ.2 i (u * M.projNormOne γ))) =
                  (fun i ↦ circleLift (ρ.2 i u)) + M.charTwist ρ.2 γ + fun i ↦ (m i : ℝ) :=
                funext hm
              rw [hvec, H.torusPeriodic, H.shiftPeriodic]
            rw [hH_shift, map_mul, Circle.coe_mul, star_mul']
            have hunit : ((χ (M.projNormOne γ) : Circle) : ℂ) *
                star ((χ (M.projNormOne γ) : Circle) : ℂ) = 1 := by
              rw [Complex.star_def, ← Circle.coe_inv_eq_conj, ← Circle.coe_mul,
                mul_inv_cancel, Circle.coe_one]
            calc ((χ (M.projNormOne γ) : Circle) : ℂ) *
                  (star ((χ u : Circle) : ℂ) * star ((χ (M.projNormOne γ) : Circle) : ℂ) *
                    H (fun i ↦ circleLift (ρ.2 i u), t))
                = (((χ (M.projNormOne γ) : Circle) : ℂ) *
                    star ((χ (M.projNormOne γ) : Circle) : ℂ)) *
                    (star ((χ u : Circle) : ℂ) * H (fun i ↦ circleLift (ρ.2 i u), t)) := by ring
              _ = star ((χ u : Circle) : ℂ) * H (fun i ↦ circleLift (ρ.2 i u), t) := by
                  rw [hunit, one_mul] }
      map_add' := fun H₁ H₂ ↦ TorusPeriodicSmooth.ext fun p ↦ by
        have hint : ∀ H, Integrable (fun u : M.normOne ↦ wFun H u p.2) μ := fun H ↦ by
          have hcont : Continuous (fun u : M.normOne ↦ wFun H u p.2) := by
            have h := hw_jets H 0
            rw [Set.univ_prod_univ, continuousOn_univ] at h
            have hcomp := h.comp (continuous_id.prodMk continuous_const :
              Continuous fun u : M.normOne ↦ (u, p.2))
            have h0 := (continuousMultilinearCurryFin0 ℝ ℝ ℂ).continuous.comp hcomp
            simpa [Function.comp_def, iteratedFDeriv_zero_apply] using h0
          exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
        have hadd_eq : (fun u : M.normOne ↦ wFun (H₁ + H₂) u p.2) =
            fun u ↦ wFun H₁ u p.2 + wFun H₂ u p.2 := by ext u; simp [wFun, mul_add]
        change expCharFun p * (∫ u, wFun (H₁ + H₂) u p.2 ∂μ) =
          expCharFun p * (∫ u, wFun H₁ u p.2 ∂μ) + expCharFun p * (∫ u, wFun H₂ u p.2 ∂μ)
        rw [hadd_eq, MeasureTheory.integral_add (hint H₁) (hint H₂), mul_add]
      map_smul' := fun c H ↦ TorusPeriodicSmooth.ext fun p ↦ by
        have hsmul_eq : (fun u : M.normOne ↦ wFun (c • H) u p.2) =
            fun u ↦ c * wFun H u p.2 := by ext u; simp [wFun]; ring
        change expCharFun p * (∫ u, wFun (c • H) u p.2 ∂μ) =
          c * (expCharFun p * (∫ u, wFun H u p.2 ∂μ))
        rw [hsmul_eq, MeasureTheory.integral_const_mul]; ring }
  refine { toLinearMap := L, cont := ?_ }
  refine WithSeminorms.continuous_of_isBounded
    (TorusPeriodicSmooth.withSeminorms ρ.1 (M.charTwist ρ.2 γ) (M.logPeriod γ))
    (TorusPeriodicSmooth.withSeminorms 1 (M.charTwist (fun _ : Fin 1 ↦ χ) γ) (M.logPeriod γ))
    L fun n ↦ ?_
  let Ctot : ℝ≥0 := ⟨∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) * Cexp j,
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (Nat.cast_nonneg _) (hCexp_nn j)⟩
  refine ⟨Finset.range (n + 1), Ctot, fun H ↦ ?_⟩
  refine TorusPeriodicSmooth.seminormVal_le_bound n (L H) fun p ↦ ?_
  have hleib :
      ‖iteratedFDeriv ℝ n (fun q : (Fin 1 → ℝ) × ℝ ↦
          expCharFun q * ∫ u : M.normOne, wFun H u q.2 ∂μ) p‖ ≤
        ∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) *
          ‖iteratedFDeriv ℝ j expCharFun p‖ *
          ‖iteratedFDeriv ℝ (n - j)
            (fun q : (Fin 1 → ℝ) × ℝ ↦ ∫ u : M.normOne, wFun H u q.2 ∂μ) p‖ :=
    norm_iteratedFDeriv_mul_le contDiff_expCharFun
      ((hf_smooth H).comp contDiff_snd) p (n := n) (mod_cast le_top)
  have hsup_le : ∀ j ∈ Finset.range (n + 1),
      TorusPeriodicSmooth.seminormVal (n - j) H ≤
        ((Finset.range (n + 1)).sup
          (TorusPeriodicSmooth.seminormFamily ρ.1 (M.charTwist ρ.2 γ) (M.logPeriod γ))) H := by
    intro j _
    have hmem : n - j ∈ Finset.range (n + 1) := Finset.mem_range.mpr (by omega)
    exact Seminorm.le_def.mp (Finset.le_sup
      (f := TorusPeriodicSmooth.seminormFamily ρ.1 (M.charTwist ρ.2 γ) (M.logPeriod γ)) hmem) H
  calc ‖iteratedFDeriv ℝ n (fun q : (Fin 1 → ℝ) × ℝ ↦
          expCharFun q * ∫ u : M.normOne, wFun H u q.2 ∂μ) p‖
      ≤ ∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) *
          ‖iteratedFDeriv ℝ j expCharFun p‖ *
          ‖iteratedFDeriv ℝ (n - j)
            (fun q : (Fin 1 → ℝ) × ℝ ↦ ∫ u : M.normOne, wFun H u q.2 ∂μ) p‖ := hleib
    _ ≤ ∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) * Cexp j *
          ((Finset.range (n + 1)).sup
            (TorusPeriodicSmooth.seminormFamily ρ.1 (M.charTwist ρ.2 γ) (M.logPeriod γ))) H := by
        refine Finset.sum_le_sum fun j hj ↦ ?_
        have h1 := hCexp j p
        have hsnd := TauCeti.norm_iteratedFDeriv_comp_snd_le (𝕜 := ℝ)
          (f := fun s : ℝ ↦ ∫ u : M.normOne, wFun H u s ∂μ) p (i := n - j)
        have h2 := hsnd.trans ((hf_norm_le H (n - j) p.2).trans (hsup_le j hj))
        calc (n.choose j : ℝ) * ‖iteratedFDeriv ℝ j expCharFun p‖ *
              ‖iteratedFDeriv ℝ (n - j)
                (fun q : (Fin 1 → ℝ) × ℝ ↦ ∫ u : M.normOne, wFun H u q.2 ∂μ) p‖
            ≤ (n.choose j : ℝ) * Cexp j *
              ‖iteratedFDeriv ℝ (n - j)
                (fun q : (Fin 1 → ℝ) × ℝ ↦ ∫ u : M.normOne, wFun H u q.2 ∂μ) p‖ := by gcongr
          _ ≤ (n.choose j : ℝ) * Cexp j *
              ((Finset.range (n + 1)).sup
                (TorusPeriodicSmooth.seminormFamily ρ.1
                  (M.charTwist ρ.2 γ) (M.logPeriod γ))) H :=
              mul_le_mul_of_nonneg_left h2 (mul_nonneg (Nat.cast_nonneg _) (hCexp_nn j))
    _ = (Ctot • ((Finset.range (n + 1)).sup
          (TorusPeriodicSmooth.seminormFamily ρ.1 (M.charTwist ρ.2 γ) (M.logPeriod γ)))) H := by
        change _ = (∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) * Cexp j) * _
        rw [Finset.sum_mul]

private theorem stageIsotypicPeriodicCLM_apply {M : ModulatedLCA G} {γ : G}
    [Fact (0 < M.logPeriod γ)] (ρ : CharTuple M) (χ : PontryaginDual M.normOne)
    (H : TorusPeriodicSmooth ρ.1 (M.charTwist ρ.2 γ) (M.logPeriod γ))
    (p : (Fin 1 → ℝ) × ℝ) :
    stageIsotypicPeriodicCLM ρ χ H p =
      expCharFun p *
        ∫ u : M.normOne, star ((χ u : Circle) : ℂ) * H (fun i ↦ circleLift (ρ.2 i u), p.2)
          ∂(normOneHaar M) := rfl

namespace ModulatedPeriodicSmooth

variable {M : ModulatedLCA G} {γ : G}

/-- The $G_1$-isotypic Haar projector $\Pi_\chi : \mathcal{S}(G/\gamma^{\mathbb{Z}}) \to
\mathcal{S}(G/\gamma^{\mathbb{Z}})$ associated to a character $\chi \in \widehat{G_1}$:
$$(\Pi_\chi \psi)(\llbracket g \rrbracket) =
  \int_{G_1} \overline{\chi(u)}\, \psi(\llbracket u \cdot g \rrbracket)\, d\mu_{G_1}(u).$$ -/
def isotypicProjCLM [Fact (0 < M.logPeriod γ)] (χ : PontryaginDual M.normOne) :
    ModulatedPeriodicSmooth M γ →L[ℂ] ModulatedPeriodicSmooth M γ :=
  let μ : Measure M.normOne := normOneHaar M
  let χTuple : CharTuple M := ⟨1, fun _ ↦ χ⟩
  let toFunIso (ψ : ModulatedPeriodicSmooth M γ) : ModulatedPeriodicSmooth M γ :=
    { toFun := Quotient.lift
        (fun g : G ↦ ∫ u : M.normOne,
          star ((χ u : Circle) : ℂ) * ψ (QuotientGroup.mk ((u : G) * g)) ∂μ)
        fun g₁ g₂ hrel ↦ by
          have hmem : g₁⁻¹ * g₂ ∈ Subgroup.zpowers γ :=
            (QuotientGroup.leftRel_apply (s := Subgroup.zpowers γ)).mp hrel
          congr 1 with u
          congr 2
          rw [QuotientGroup.eq]
          have heq : ((u : G) * g₁)⁻¹ * ((u : G) * g₂) = g₁⁻¹ * g₂ := by group
          rw [heq]
          exact hmem
      exists_stage' := by
        obtain ⟨ρ, H, hH⟩ := ψ.exists_stage
        refine ⟨χTuple, stageIsotypicPeriodicCLM ρ χ H, fun g ↦ ?_⟩
        have heq : (fun u : M.normOne ↦
            star ((χ u : Circle) : ℂ) * ψ (QuotientGroup.mk ((u : G) * g))) =
            fun u ↦ star ((χ u : Circle) : ℂ) * H (M.charCoords ρ.2 ((u : G) * g)) := by
          ext u; rw [hH]
        change (∫ u : M.normOne,
          star ((χ u : Circle) : ℂ) * ψ (QuotientGroup.mk ((u : G) * g)) ∂μ) = _
        rw [heq, stageIsotypicPeriodicCLM_apply]
        exact integral_stage_pullback_eq ρ χ H g }
  liftCLM
    { toFun := toFunIso
      map_add' := fun ψ₁ ψ₂ ↦ ext fun g ↦ by
        have hint : ∀ ψ : ModulatedPeriodicSmooth M γ,
            Integrable (fun u : M.normOne ↦
              star ((χ u : Circle) : ℂ) * ψ (QuotientGroup.mk ((u : G) * g))) μ :=
          fun ψ ↦ ((continuous_star.comp (continuous_subtype_val.comp χ.continuous)).mul
            (ψ.continuous.comp (QuotientGroup.continuous_mk.comp
              (continuous_subtype_val.mul continuous_const)))).integrable_of_hasCompactSupport
              (HasCompactSupport.of_compactSpace _)
        have hadd : (fun u : M.normOne ↦
            star ((χ u : Circle) : ℂ) * (ψ₁ + ψ₂) (QuotientGroup.mk ((u : G) * g))) =
            fun u ↦ star ((χ u : Circle) : ℂ) * ψ₁ (QuotientGroup.mk ((u : G) * g)) +
              star ((χ u : Circle) : ℂ) * ψ₂ (QuotientGroup.mk ((u : G) * g)) := by
          ext u; simp [mul_add]
        change (∫ u, star ((χ u : Circle) : ℂ) * (ψ₁ + ψ₂) (QuotientGroup.mk ((u : G) * g)) ∂μ) =
          (∫ u, star ((χ u : Circle) : ℂ) * ψ₁ (QuotientGroup.mk ((u : G) * g)) ∂μ) +
          (∫ u, star ((χ u : Circle) : ℂ) * ψ₂ (QuotientGroup.mk ((u : G) * g)) ∂μ)
        rw [hadd, MeasureTheory.integral_add (hint ψ₁) (hint ψ₂)]
      map_smul' := fun c ψ ↦ ext fun g ↦ by
        have hsmul : (fun u : M.normOne ↦
            star ((χ u : Circle) : ℂ) * (c • ψ) (QuotientGroup.mk ((u : G) * g))) =
            fun u ↦ c * (star ((χ u : Circle) : ℂ) * ψ (QuotientGroup.mk ((u : G) * g))) := by
          ext u; simp; ring
        change (∫ u, star ((χ u : Circle) : ℂ) * (c • ψ) (QuotientGroup.mk ((u : G) * g)) ∂μ) =
          c * ∫ u, star ((χ u : Circle) : ℂ) * ψ (QuotientGroup.mk ((u : G) * g)) ∂μ
        rw [hsmul, MeasureTheory.integral_const_mul] }
    fun ρ ↦ by
      have hcomp : (toFunIso ∘ stageLinearMap M γ ρ) =
          stageCLM M γ χTuple ∘ stageIsotypicPeriodicCLM ρ χ := by
        ext H g
        change (∫ u : M.normOne,
            star ((χ u : Circle) : ℂ) * H (M.charCoords ρ.2 ((u : G) * g)) ∂μ) =
          stageIsotypicPeriodicCLM ρ χ H (M.charCoords χTuple.2 g)
        rw [stageIsotypicPeriodicCLM_apply]
        exact integral_stage_pullback_eq ρ χ H g
      change Continuous (toFunIso ∘ stageLinearMap M γ ρ)
      rw [hcomp]
      exact (stageCLM M γ χTuple).continuous.comp (stageIsotypicPeriodicCLM ρ χ).continuous

@[simp]
theorem isotypicProjCLM_mk [Fact (0 < M.logPeriod γ)] (χ : PontryaginDual M.normOne)
    (ψ : ModulatedPeriodicSmooth M γ) (g : G) :
    isotypicProjCLM (M := M) (γ := γ) χ ψ (QuotientGroup.mk g) =
      ∫ u : M.normOne, star ((χ u : Circle) : ℂ) * ψ (QuotientGroup.mk ((u : G) * g))
        ∂(normOneHaar M) := by
  rfl

/-- Left $G_1$-equivariance of $\Pi_\chi \psi$ on $G/\gamma^{\mathbb{Z}}$. -/
theorem isotypicProjCLM_mul_normOne [Fact (0 < M.logPeriod γ)] (χ : PontryaginDual M.normOne)
    (ψ : ModulatedPeriodicSmooth M γ) (v : M.normOne) (g : G) :
    isotypicProjCLM χ ψ (QuotientGroup.mk ((v : G) * g)) =
      ((χ v : Circle) : ℂ) * isotypicProjCLM χ ψ (QuotientGroup.mk g) := by
  let μ : Measure M.normOne := normOneHaar M
  rw [isotypicProjCLM_mk, isotypicProjCLM_mk]
  have hshift := (MeasureTheory.integral_mul_right_eq_self (μ := μ)
    (fun u : M.normOne ↦
      star ((χ u : Circle) : ℂ) * ψ (QuotientGroup.mk ((u : G) * ((v : G) * g)))) v⁻¹).symm
  rw [hshift, ← MeasureTheory.integral_const_mul]
  congr 1 with u
  have hmul : ((u * v⁻¹ : M.normOne) : G) * ((v : G) * g) = (u : G) * g := by
    simp only [Subgroup.coe_mul, Subgroup.coe_inv]; group
  rw [hmul, map_mul, map_inv, Circle.coe_mul, star_mul', Circle.coe_inv_eq_conj]
  simp only [Complex.star_def, starRingEnd_self_apply]
  ring

/-- Idempotence of $\Pi_\chi$ on $\mathcal{S}(G/\gamma^{\mathbb{Z}})$. -/
@[simp]
theorem isotypicProjCLM_idempotent [Fact (0 < M.logPeriod γ)] (χ : PontryaginDual M.normOne)
    (ψ : ModulatedPeriodicSmooth M γ) :
    isotypicProjCLM χ (isotypicProjCLM χ ψ) = isotypicProjCLM χ ψ := by
  ext g
  rw [isotypicProjCLM_mk]
  have hrew : (fun u : M.normOne ↦
      star ((χ u : Circle) : ℂ) * isotypicProjCLM χ ψ (QuotientGroup.mk ((u : G) * g))) =
      fun u : M.normOne ↦
        (star ((χ u : Circle) : ℂ) * ((χ u : Circle) : ℂ)) *
          isotypicProjCLM χ ψ (QuotientGroup.mk g) := by
    ext u
    rw [isotypicProjCLM_mul_normOne, mul_assoc]
  rw [hrew, MeasureTheory.integral_mul_const, integral_star_character_mul_character_self, one_mul]

/-- Pairwise orthogonality of distinct $G_1$-isotypic projectors on
$\mathcal{S}(G/\gamma^{\mathbb{Z}})$. -/
theorem isotypicProjCLM_comp_of_ne [Fact (0 < M.logPeriod γ)]
    {χ₁ χ₂ : PontryaginDual M.normOne} (hne : χ₁ ≠ χ₂) (ψ : ModulatedPeriodicSmooth M γ) :
    isotypicProjCLM χ₁ (isotypicProjCLM χ₂ ψ) = 0 := by
  ext g
  rw [isotypicProjCLM_mk, zero_apply]
  have hrew : (fun u : M.normOne ↦
      star ((χ₁ u : Circle) : ℂ) * isotypicProjCLM χ₂ ψ (QuotientGroup.mk ((u : G) * g))) =
      fun u : M.normOne ↦
        (star ((χ₁ u : Circle) : ℂ) * ((χ₂ u : Circle) : ℂ)) *
          isotypicProjCLM χ₂ ψ (QuotientGroup.mk g) := by
    ext u
    rw [isotypicProjCLM_mul_normOne, mul_assoc]
  rw [hrew, MeasureTheory.integral_mul_const, integral_star_character_mul_character_of_ne hne,
    zero_mul]

/-- The $\chi$-isotypic subspace $\mathcal{S}(G/\gamma^{\mathbb{Z}})_\chi$ of periodic smooth
functions transforming by $\psi(\llbracket v \cdot g \rrbracket) =
\chi(v)\,\psi(\llbracket g \rrbracket)$ for all $v \in G_1$ and $g \in G$. -/
def isotypicSubmodule (M : ModulatedLCA G) (γ : G) (χ : PontryaginDual M.normOne) :
    Submodule ℂ (ModulatedPeriodicSmooth M γ) where
  carrier := {ψ | ∀ (v : M.normOne) (g : G),
    ψ (QuotientGroup.mk ((v : G) * g)) = ((χ v : Circle) : ℂ) * ψ (QuotientGroup.mk g)}
  zero_mem' _ _ := by simp
  add_mem' h₁ h₂ v g := by
    simp only [add_apply, h₁ v g, h₂ v g, mul_add]
  smul_mem' c _ h v g := by
    simp only [smul_apply, h v g]
    ring

@[simp]
theorem mem_isotypicSubmodule_iff (χ : PontryaginDual M.normOne)
    (ψ : ModulatedPeriodicSmooth M γ) :
    ψ ∈ isotypicSubmodule M γ χ ↔
      ∀ (v : M.normOne) (g : G),
        ψ (QuotientGroup.mk ((v : G) * g)) = ((χ v : Circle) : ℂ) * ψ (QuotientGroup.mk g) :=
  Iff.rfl

/-- The image of $\Pi_\chi$ on $\mathcal{S}(G/\gamma^{\mathbb{Z}})$ lies in the
$\chi$-isotypic submodule. -/
theorem isotypicProjCLM_mem_isotypicSubmodule [Fact (0 < M.logPeriod γ)]
    (χ : PontryaginDual M.normOne) (ψ : ModulatedPeriodicSmooth M γ) :
    isotypicProjCLM χ ψ ∈ isotypicSubmodule M γ χ :=
  isotypicProjCLM_mul_normOne χ ψ

/-- $\Pi_\chi$ fixes every element of $\mathcal{S}(G/\gamma^{\mathbb{Z}})_\chi$. -/
theorem isotypicProjCLM_eq_self_of_mem [Fact (0 < M.logPeriod γ)] {χ : PontryaginDual M.normOne}
    {ψ : ModulatedPeriodicSmooth M γ} (hψ : ψ ∈ isotypicSubmodule M γ χ) :
    isotypicProjCLM χ ψ = ψ := by
  ext g
  simp only [isotypicProjCLM_mk]
  have hrew : (fun u : M.normOne ↦
      star ((χ u : Circle) : ℂ) * ψ (QuotientGroup.mk ((u : G) * g))) =
      fun u ↦ (star ((χ u : Circle) : ℂ) * ((χ u : Circle) : ℂ)) * ψ (QuotientGroup.mk g) := by
    ext u; rw [hψ u g, mul_assoc]
  rw [hrew, MeasureTheory.integral_mul_const, integral_star_character_mul_character_self, one_mul]

/-- Characterization of $\mathcal{S}(G/\gamma^{\mathbb{Z}})_\chi$ as the fixed-point subspace of
$\Pi_\chi$. -/
theorem mem_isotypicSubmodule_iff_isotypicProjCLM_eq [Fact (0 < M.logPeriod γ)]
    (χ : PontryaginDual M.normOne) (ψ : ModulatedPeriodicSmooth M γ) :
    ψ ∈ isotypicSubmodule M γ χ ↔ isotypicProjCLM χ ψ = ψ :=
  ⟨isotypicProjCLM_eq_self_of_mem, fun h ↦ h ▸ isotypicProjCLM_mem_isotypicSubmodule χ ψ⟩

/-- Identification of $\mathcal{S}(G/\gamma^{\mathbb{Z}})_\chi$ with the range of $\Pi_\chi$. -/
theorem isotypicSubmodule_eq_range_isotypicProjCLM [Fact (0 < M.logPeriod γ)]
    (χ : PontryaginDual M.normOne) :
    isotypicSubmodule M γ χ =
      LinearMap.range (isotypicProjCLM (M := M) (γ := γ) χ).toLinearMap := by
  ext ψ
  constructor
  · intro hψ
    exact ⟨ψ, isotypicProjCLM_eq_self_of_mem hψ⟩
  · rintro ⟨η, rfl⟩
    exact isotypicProjCLM_mem_isotypicSubmodule χ η

/-- The $\chi$-isotypic subspace $\mathcal{S}(G/\gamma^{\mathbb{Z}})_\chi$ is closed. -/
theorem isClosed_isotypicSubmodule [Fact (0 < M.logPeriod γ)] (χ : PontryaginDual M.normOne) :
    IsClosed (isotypicSubmodule M γ χ : Set (ModulatedPeriodicSmooth M γ)) := by
  have heq : (isotypicSubmodule M γ χ : Set (ModulatedPeriodicSmooth M γ)) =
      {ψ | isotypicProjCLM χ ψ = ψ} := by
    ext ψ; exact mem_isotypicSubmodule_iff_isotypicProjCLM_eq χ ψ
  rw [heq]
  exact isClosed_eq (isotypicProjCLM χ).continuous continuous_id

end ModulatedPeriodicSmooth

/-! ### 5. Commutation of $\Pi_\chi$ with monogenic periodization and radial window sections -/

/-- Monogenic periodization $\Phi_\gamma$ commutes with every $G_1$-isotypic Haar projector
$\Pi_\chi$, via `MeasureTheory.integral_tsum_of_summable_integral_norm`. -/
theorem ModulatedExpSchwartz.periodizeCLM_isotypicProjCLM {M : ModulatedLCA G} {I : Set ℝ} {γ : G}
    [Fact (0 < M.logPeriod γ)] (h0 : (0 : ℝ) ∈ I) (χ : PontryaginDual M.normOne)
    (φ : ModulatedExpSchwartz M I) :
    ModulatedExpSchwartz.periodizeCLM (γ := γ) h0 (ModulatedExpSchwartz.isotypicProjCLM χ φ) =
      ModulatedPeriodicSmooth.isotypicProjCLM χ
        (ModulatedExpSchwartz.periodizeCLM (γ := γ) h0 φ) := by
  have ha : 0 < M.logPeriod γ := Fact.out
  let μ : Measure M.normOne := normOneHaar M
  obtain ⟨ρ, F, hF⟩ := φ.exists_stage
  ext g
  simp only [ModulatedExpSchwartz.periodizeCLM_mk, ModulatedExpSchwartz.isotypicProjCLM_apply,
    ModulatedPeriodicSmooth.isotypicProjCLM_mk]
  have hrhs : (fun u : M.normOne ↦
      star ((χ u : Circle) : ℂ) * ∑' k : ℤ, φ (((u : G) * g) * γ ^ k)) =
      fun u : M.normOne ↦
        ∑' k : ℤ, star ((χ u : Circle) : ℂ) * φ ((u : G) * (g * γ ^ k)) := by
    ext u
    rw [← tsum_mul_left]
    congr 1 with k
    rw [mul_assoc]
  rw [hrhs]
  refine MeasureTheory.integral_tsum_of_summable_integral_norm (μ := μ)
    (F := fun k u ↦ star ((χ u : Circle) : ℂ) * φ ((u : G) * (g * γ ^ k))) ?_ ?_
  · intro k
    exact ((continuous_star.comp (continuous_subtype_val.comp χ.continuous)).mul
      (φ.continuous.comp (continuous_subtype_val.mul continuous_const)))
      |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  · obtain ⟨B, _, hB⟩ := exists_uniform_bound_tsum_inv_sq_shift ha
    refine Summable.of_nonneg_of_le (fun k ↦ MeasureTheory.integral_nonneg fun _ ↦ norm_nonneg _)
      (fun k ↦ ?_) ((hB (M.logNorm g)).1.mul_left (TorusExpSchwartz.seminorm ⟨0, h0⟩ 2 0 F))
    have hpt : ∀ u : M.normOne,
        ‖star ((χ u : Circle) : ℂ) * φ ((u : G) * (g * γ ^ k))‖ ≤
          TorusExpSchwartz.seminorm ⟨0, h0⟩ 2 0 F *
            ((1 + |M.logNorm g + (k : ℝ) * M.logPeriod γ|) ^ 2)⁻¹ := fun u ↦ by
      rw [norm_mul, norm_star, Circle.norm_coe, one_mul, hF]
      have hlog : (M.charCoords ρ.2 ((u : G) * (g * γ ^ k))).2 =
          M.logNorm g + (k : ℝ) * M.logPeriod γ := by
        rw [ModulatedLCA.charCoords_snd, M.logNorm_mul, M.logNorm_coe, zero_add, M.logNorm_mul,
          M.logNorm_zpow, M.logPeriod_def]
      have hle := TorusExpSchwartz.le_seminorm ⟨0, h0⟩ 2 0 F
        (M.charCoords ρ.2 ((u : G) * (g * γ ^ k)))
      simp only [zero_mul, Real.exp_zero, one_mul, norm_iteratedFDeriv_zero, hlog] at hle
      have hpos : 0 < (1 + |M.logNorm g + (k : ℝ) * M.logPeriod γ|) ^ 2 := by positivity
      rw [← div_eq_mul_inv, le_div_iff₀ hpos]
      linarith [mul_comm ((1 + |M.logNorm g + (k : ℝ) * M.logPeriod γ|) ^ 2)
        ‖F (M.charCoords ρ.2 ((u : G) * (g * γ ^ k)))‖]
    have hle := MeasureTheory.integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _)
      (integrable_const (μ := μ) _) (ae_of_all _ hpt)
    have hprob : (μ Set.univ).toReal = 1 := by simp [μ]
    simpa [MeasureTheory.integral_const, hprob] using hle

/-- Radial window multiplication `mulWindowCLM` commutes with every $G_1$-isotypic Haar projector
$\Pi_\chi$, because $\chi_{\mathrm{win}}(\log |u \cdot g|_G) = \chi_{\mathrm{win}}(\log |g|_G)$
for all $u \in G_1$. -/
theorem ModulatedExpSchwartz.mulWindowCLM_isotypicProjCLM {M : ModulatedLCA G} {I : Set ℝ} {γ : G}
    [Fact (0 < M.logPeriod γ)] {w : ℝ → ℝ}
    (hw_smooth : ContDiff ℝ ∞ w) (hw_supp : HasCompactSupport w)
    (χ : PontryaginDual M.normOne) (ψ : ModulatedPeriodicSmooth M γ) :
    ModulatedExpSchwartz.mulWindowCLM (I := I) hw_smooth hw_supp
        (ModulatedPeriodicSmooth.isotypicProjCLM χ ψ) =
      ModulatedExpSchwartz.isotypicProjCLM χ
        (ModulatedExpSchwartz.mulWindowCLM (I := I) hw_smooth hw_supp ψ) := by
  ext g
  simp only [ModulatedExpSchwartz.mulWindowCLM_apply, ModulatedExpSchwartz.isotypicProjCLM_apply,
    ModulatedPeriodicSmooth.isotypicProjCLM_mk, ← MeasureTheory.integral_const_mul]
  congr 1 with u
  rw [M.logNorm_mul, M.logNorm_coe, zero_add]
  ring

end IsotypicProjectors

end PeriodicSchauder
