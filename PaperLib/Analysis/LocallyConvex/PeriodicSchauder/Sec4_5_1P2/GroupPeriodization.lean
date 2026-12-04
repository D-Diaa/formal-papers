/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.LocallyConvex.PeriodicSchauder.Sec4_5_1P2.SmoothPeriodicModulated

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.MeasureTheory.Group.Integral

/-!
# Isotypic Projection $\Psi_\chi$ and Group Periodization $\Phi_\gamma$

Develops the group-level isotypic projection and periodization operators on an
$\mathbb{R}_{>0}$-modulated LCA group $(G, |\cdot|_G, \tau)$ with $\gamma \in G$ satisfying
$\log|\gamma|_G \neq 0$ and unitary character $\chi \in \widehat{G}$:

1. **Compact isotypic projection $\Psi_\chi$ on $\mathcal{S}(G/\gamma^{\mathbb{Z}})$**:
   `SmoothPeriodicModulated.isotypicProjCLM`, with idempotence, closed range
   $\mathcal{S}_\chi(G/\gamma^{\mathbb{Z}})$, relative openness onto its range, and fiberwise
   Fourier coefficient functionals `SmoothPeriodicModulated.fiberFourierCoeffCLM` ($a_{\chi,m}$).
2. **Group periodization $\Phi_\gamma : \mathcal{S}_E(G) \to_L
   \mathcal{S}(G/\gamma^{\mathbb{Z}})$**:
   `ExpSchwartzModulated.periodizeCLM`, together with its continuous linear right inverse
   `periodizeRightInverseCLM` built from a smooth compactly supported partition of unity, proving
   surjectivity and openness (`periodizeCLM_surjective`, `periodizeCLM_isOpenMap`).

## Main declarations

- `PeriodicSchauder.Monogenic.SmoothPeriodicModulated.isotypicProjCLM`
- `PeriodicSchauder.Monogenic.SmoothPeriodicModulated.isotypicProjCLM_idempotent`
- `PeriodicSchauder.Monogenic.SmoothPeriodicModulated.range_isotypicProjCLM_eq_isotypicSubspace`
- `PeriodicSchauder.Monogenic.SmoothPeriodicModulated.isOpenMap_rangeRestrict_isotypicProjCLM`
- `PeriodicSchauder.Monogenic.SmoothPeriodicModulated.fiberFourierCoeffCLM`
- `PeriodicSchauder.Monogenic.SmoothPeriodicModulated.isBiorthogonal_fiberCharElem`
- `PeriodicSchauder.Monogenic.ExpSchwartzModulated.periodizeCLM`
- `PeriodicSchauder.Monogenic.ExpSchwartzModulated.periodizeRightInverseCLM`
- `PeriodicSchauder.Monogenic.ExpSchwartzModulated.periodizeCLM_rightInverse`
- `PeriodicSchauder.Monogenic.ExpSchwartzModulated.periodizeCLM_surjective`
- `PeriodicSchauder.Monogenic.ExpSchwartzModulated.periodizeCLM_isOpenMap`
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped BigOperators ComplexOrder ContDiff NNReal
open scoped PeriodicSchauder.Monogenic.SmoothPeriodicModulated

namespace PeriodicSchauder.Monogenic

open PaperLib.PeriodicSchauder

/-! ### 1. Isotypic projection $\Psi_\chi$ on $\mathcal{S}(G/\gamma^{\mathbb{Z}})$ -/

section SmoothPeriodicProj

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]

namespace SmoothPeriodicModulated

variable {M : ModulatedLCA G} {γ : G}

section WithBorel

variable [MeasurableSpace G] [BorelSpace G]

omit [SecondCountableTopology G] in
private lemma hasDerivAt_integral_isotypic (hγ : M.logNorm γ ≠ 0) (χ : PontryaginDual G)
    (f : SmoothPeriodicModulated M γ) (n : ℕ) (k₀ : M.normOne) (u : ℝ) :
    HasDerivAt
      (fun v : ℝ ↦ ∫ h : M.normOne,
        (star (χ (h : G) : ℂ)) *
          iteratedDeriv n (fun w : ℝ ↦ f (((h * k₀ : M.normOne) : G) * M.expSection w)) v
          ∂TauCeti.haarProb M.normOne)
      (∫ h : M.normOne,
        (star (χ (h : G) : ℂ)) *
          iteratedDeriv (n + 1) (fun w : ℝ ↦ f (((h * k₀ : M.normOne) : G) * M.expSection w)) u
          ∂TauCeti.haarProb M.normOne) u := by
  let μ₁ : Measure M.normOne := TauCeti.haarProb M.normOne
  let F : ℝ → M.normOne → ℂ := fun v h ↦
    (star (χ (h : G) : ℂ)) *
      iteratedDeriv n (fun w : ℝ ↦ f (((h * k₀ : M.normOne) : G) * M.expSection w)) v
  let F' : ℝ → M.normOne → ℂ := fun v h ↦
    (star (χ (h : G) : ℂ)) *
      iteratedDeriv (n + 1) (fun w : ℝ ↦ f (((h * k₀ : M.normOne) : G) * M.expSection w)) v
  have hcont_star : Continuous (fun h : M.normOne ↦ star (χ (h : G) : ℂ)) :=
    continuous_star.comp (continuous_subtype_val.comp (χ.continuous.comp continuous_subtype_val))
  have hF_meas : ∀ v : ℝ, AEStronglyMeasurable (F v) μ₁ := fun v ↦
    (hcont_star.mul ((f.continuous_iteratedDerivSlice' n).comp
      ((continuous_id.mul continuous_const).prodMk continuous_const))).aestronglyMeasurable
  have hF'_meas : AEStronglyMeasurable (F' u) μ₁ :=
    (hcont_star.mul ((f.continuous_iteratedDerivSlice' (n + 1)).comp
      ((continuous_id.mul continuous_const).prodMk continuous_const))).aestronglyMeasurable
  have hF_int : Integrable (F u) μ₁ :=
    (hcont_star.mul ((f.continuous_iteratedDerivSlice' n).comp
      ((continuous_id.mul continuous_const).prodMk
        continuous_const))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hbound : ∀ (v : ℝ) (h : M.normOne), ‖F' v h‖ ≤ derivSeminorm hγ (n + 1) f := fun v h ↦ by
    dsimp only [F']
    rw [norm_mul, norm_star, Circle.norm_coe, one_mul]
    exact norm_iteratedDeriv_le_derivSeminorm hγ (n + 1) f (h * k₀) v
  have hdiff : ∀ (h : M.normOne) (v : ℝ), HasDerivAt (fun w ↦ F w h) (F' v h) v := fun h v ↦ by
    dsimp only [F, F']
    rw [iteratedDeriv_succ]
    have hd := (ExpSchwartzReal.contDiff_iteratedDeriv_of_smooth
      (f.smoothSlice' (h * k₀)) n).differentiable (by simp) v
    exact hd.hasDerivAt.const_mul _
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds u zero_lt_one)
    (Filter.Eventually.of_forall hF_meas) hF_int hF'_meas
    (Filter.Eventually.of_forall fun h v _ ↦ hbound v h)
    (integrable_const _)
    (Filter.Eventually.of_forall fun h v _ ↦ hdiff h v)).2

omit [SecondCountableTopology G] in
private lemma iteratedDeriv_integral_isotypic (hγ : M.logNorm γ ≠ 0) (χ : PontryaginDual G)
    (f : SmoothPeriodicModulated M γ) (k₀ : M.normOne) (n : ℕ) :
    iteratedDeriv n (fun v : ℝ ↦ ∫ h : M.normOne,
        (star (χ (h : G) : ℂ)) * f (((h * k₀ : M.normOne) : G) * M.expSection v)
          ∂TauCeti.haarProb M.normOne) =
      fun v : ℝ ↦ ∫ h : M.normOne,
        (star (χ (h : G) : ℂ)) *
          iteratedDeriv n (fun w : ℝ ↦ f (((h * k₀ : M.normOne) : G) * M.expSection w)) v
          ∂TauCeti.haarProb M.normOne := by
  induction n with
  | zero => ext v; simp [iteratedDeriv_zero]
  | succ n ih =>
    ext v
    rw [iteratedDeriv_succ, ih]
    exact (hasDerivAt_integral_isotypic hγ χ f n k₀ v).deriv

/-- Underlying function of the isotypic projection $\Psi_\chi$ on `SmoothPeriodicModulated M γ`. -/
noncomputable def isotypicProjFun (M : ModulatedLCA G) {γ : G} (hγ : M.logNorm γ ≠ 0)
    (χ : PontryaginDual G) (f : SmoothPeriodicModulated M γ) :
    SmoothPeriodicModulated M γ where
  toFun g := ∫ h : M.normOne, (star (χ (h : G) : ℂ)) * f ((h : G) * g) ∂TauCeti.haarProb M.normOne
  smoothSlice' k₀ := by
    have hrew : (fun v : ℝ ↦ ∫ h : M.normOne,
          (star (χ (h : G) : ℂ)) * f ((h : G) * ((k₀ : G) * M.expSection v))
            ∂TauCeti.haarProb M.normOne) =
        fun v : ℝ ↦ ∫ h : M.normOne,
          (star (χ (h : G) : ℂ)) * f (((h * k₀ : M.normOne) : G) * M.expSection v)
            ∂TauCeti.haarProb M.normOne := by
      ext v; congr 1; ext h; rw [Subgroup.coe_mul, mul_assoc]
    rw [hrew]
    refine contDiff_top_of_forall_differentiable_iteratedDeriv fun n ↦ ?_
    rw [iteratedDeriv_integral_isotypic hγ χ f k₀ n]
    exact fun u ↦ (hasDerivAt_integral_isotypic hγ χ f n k₀ u).differentiableAt
  continuous_iteratedDerivSlice' n := by
    have _ : SecondCountableTopology M.normOne :=
      Topology.IsInducing.subtypeVal.secondCountableTopology
    have _ : FirstCountableTopology (M.normOne × ℝ) := inferInstance
    have hcont_star : Continuous (fun h : M.normOne ↦ star (χ (h : G) : ℂ)) :=
      continuous_star.comp (continuous_subtype_val.comp (χ.continuous.comp continuous_subtype_val))
    have hrew : (fun p : M.normOne × ℝ ↦
          iteratedDeriv n (fun v : ℝ ↦ ∫ h : M.normOne,
            (star (χ (h : G) : ℂ)) * f ((h : G) * ((p.1 : G) * M.expSection v))
              ∂TauCeti.haarProb M.normOne) p.2) =
        fun p : M.normOne × ℝ ↦ ∫ h : M.normOne,
          (star (χ (h : G) : ℂ)) *
            iteratedDeriv n (fun w : ℝ ↦ f (((h * p.1 : M.normOne) : G) * M.expSection w)) p.2
            ∂TauCeti.haarProb M.normOne := by
      ext ⟨k₀, u⟩
      have hs : (fun v : ℝ ↦ ∫ h : M.normOne,
            (star (χ (h : G) : ℂ)) * f ((h : G) * ((k₀ : G) * M.expSection v))
              ∂TauCeti.haarProb M.normOne) =
          fun v : ℝ ↦ ∫ h : M.normOne,
            (star (χ (h : G) : ℂ)) * f (((h * k₀ : M.normOne) : G) * M.expSection v)
              ∂TauCeti.haarProb M.normOne := by
        ext v; congr 1; ext h; rw [Subgroup.coe_mul, mul_assoc]
      rw [hs, iteratedDeriv_integral_isotypic hγ χ f k₀ n]
    rw [hrew]
    refine continuous_of_dominated (bound := fun _ ↦ derivSeminorm hγ n f) ?_ ?_
      (integrable_const _) ?_
    · intro p
      exact (hcont_star.mul ((f.continuous_iteratedDerivSlice' n).comp
        ((continuous_id.mul continuous_const).prodMk continuous_const))).aestronglyMeasurable
    · intro p
      refine Filter.Eventually.of_forall fun h ↦ ?_
      rw [norm_mul, norm_star, Circle.norm_coe, one_mul]
      exact norm_iteratedDeriv_le_derivSeminorm hγ n f (h * p.1) p.2
    · refine Filter.Eventually.of_forall fun h ↦ ?_
      exact continuous_const.mul ((f.continuous_iteratedDerivSlice' n).comp
        ((continuous_const.mul continuous_fst).prodMk continuous_snd))
  periodic' g := by
    congr 1; ext h
    rw [mul_left_comm, f.periodic ((h : G) * g)]

/-- The **isotypic projection** $\Psi_\chi : \mathcal{S}(G/\gamma^{\mathbb{Z}}) \to
\mathcal{S}(G/\gamma^{\mathbb{Z}})$ sending
$(\Psi_\chi f)(g) = \int_{G_1} \overline{\chi(h)}\,f(h g)\,d\mu_1(h)$. -/
noncomputable def isotypicProjCLM (M : ModulatedLCA G) {γ : G}
    [hγ : Fact (M.logNorm γ ≠ 0)] (χ : PontryaginDual G) :
    SmoothPeriodicModulated M γ →L[ℂ] SmoothPeriodicModulated M γ :=
  let μ₁ : Measure M.normOne := TauCeti.haarProb M.normOne
  have hcont_star : Continuous (fun h : M.normOne ↦ star (χ (h : G) : ℂ)) :=
    continuous_star.comp (continuous_subtype_val.comp (χ.continuous.comp continuous_subtype_val))
  let toLin : SmoothPeriodicModulated M γ →ₗ[ℂ] SmoothPeriodicModulated M γ :=
    { toFun := isotypicProjFun M hγ.out χ
      map_add' := fun f₁ f₂ ↦ by
        refine DFunLike.ext _ _ fun g ↦ ?_
        change (∫ h : M.normOne, (star (χ (h : G) : ℂ)) * (f₁ ((h : G) * g) + f₂ ((h : G) * g))
            ∂μ₁) =
          (∫ h : M.normOne, (star (χ (h : G) : ℂ)) * f₁ ((h : G) * g) ∂μ₁) +
          (∫ h : M.normOne, (star (χ (h : G) : ℂ)) * f₂ ((h : G) * g) ∂μ₁)
        have h1 : Integrable (fun h : M.normOne ↦ (star (χ (h : G) : ℂ)) * f₁ ((h : G) * g)) μ₁ :=
          (hcont_star.mul (f₁.continuous.comp
            (continuous_subtype_val.mul continuous_const))).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)
        have h2 : Integrable (fun h : M.normOne ↦ (star (χ (h : G) : ℂ)) * f₂ ((h : G) * g)) μ₁ :=
          (hcont_star.mul (f₂.continuous.comp
            (continuous_subtype_val.mul continuous_const))).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)
        have hsum : (fun h : M.normOne ↦ (star (χ (h : G) : ℂ)) *
              (f₁ ((h : G) * g) + f₂ ((h : G) * g))) =
            fun h : M.normOne ↦ (star (χ (h : G) : ℂ)) * f₁ ((h : G) * g) +
              (star (χ (h : G) : ℂ)) * f₂ ((h : G) * g) :=
          funext fun h ↦ mul_add _ _ _
        rw [hsum]
        exact integral_add h1 h2
      map_smul' := fun c f ↦ by
        refine DFunLike.ext _ _ fun g ↦ ?_
        change (∫ h : M.normOne, (star (χ (h : G) : ℂ)) * (c * f ((h : G) * g)) ∂μ₁) =
          c * ∫ h : M.normOne, (star (χ (h : G) : ℂ)) * f ((h : G) * g) ∂μ₁
        have hfun : (fun h : M.normOne ↦ (star (χ (h : G) : ℂ)) * (c * f ((h : G) * g))) =
            fun h : M.normOne ↦ c * ((star (χ (h : G) : ℂ)) * f ((h : G) * g)) := by
          ext h; ring
        rw [hfun, integral_const_mul] }
  { toLinearMap := toLin
    cont := (withSeminorms_ck M γ).continuous_of_isBounded
      (withSeminorms_ck M γ) toLin fun n ↦
      ⟨{n}, 1, fun f ↦ by
        simp only [Seminorm.comp_apply, Finset.sup_singleton, one_smul]
        change ckSeminorm hγ.out n (isotypicProjFun M hγ.out χ f) ≤ ckSeminorm hγ.out n f
        rw [ckSeminorm_apply, ckSeminorm_apply]
        refine Finset.sum_le_sum fun j _ ↦ ?_
        refine derivSeminorm_le_of_forall hγ.out j (isotypicProjFun M hγ.out χ f) fun k₀ u ↦ ?_
        have hs : (fun v : ℝ ↦ isotypicProjFun M hγ.out χ f ((k₀ : G) * M.expSection v)) =
            fun v : ℝ ↦ ∫ h : M.normOne,
              (star (χ (h : G) : ℂ)) * f (((h * k₀ : M.normOne) : G) * M.expSection v) ∂μ₁ := by
          ext v
          change (∫ h : M.normOne,
            (star (χ (h : G) : ℂ)) * f ((h : G) * ((k₀ : G) * M.expSection v)) ∂μ₁) = _
          congr 1; ext h; rw [Subgroup.coe_mul, mul_assoc]
        rw [hs, iteratedDeriv_integral_isotypic hγ.out χ f k₀ j]
        calc ‖∫ h : M.normOne,
              (star (χ (h : G) : ℂ)) *
                iteratedDeriv j (fun w : ℝ ↦ f (((h * k₀ : M.normOne) : G) * M.expSection w)) u
                ∂μ₁‖
            ≤ ∫ h : M.normOne,
                ‖(star (χ (h : G) : ℂ)) *
                  iteratedDeriv j (fun w : ℝ ↦ f (((h * k₀ : M.normOne) : G) * M.expSection w)) u‖
                  ∂μ₁ := norm_integral_le_integral_norm _
          _ ≤ ∫ _ : M.normOne, derivSeminorm hγ.out j f ∂μ₁ := by
              refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
                (integrable_const _) (Filter.Eventually.of_forall fun h ↦ ?_)
              dsimp only
              rw [norm_mul, norm_star, Circle.norm_coe, one_mul]
              exact norm_iteratedDeriv_le_derivSeminorm hγ.out j f (h * k₀) u
          _ = derivSeminorm hγ.out j f := by
              rw [integral_const, probReal_univ, one_smul]⟩ }

@[simp, grind =]
theorem isotypicProjCLM_apply (M : ModulatedLCA G) {γ : G} [Fact (M.logNorm γ ≠ 0)]
    (χ : PontryaginDual G) (f : SmoothPeriodicModulated M γ) (g : G) :
    isotypicProjCLM M χ f g =
      ∫ h : M.normOne, (star (χ (h : G) : ℂ)) * f ((h : G) * g) ∂TauCeti.haarProb M.normOne := rfl

/-- `isotypicProjCLM M χ f` lies in `isotypicSubspace M γ χ`. -/
theorem isotypicProjCLM_mem_isotypicSubspace (M : ModulatedLCA G) {γ : G}
    [hγ : Fact (M.logNorm γ ≠ 0)] (χ : PontryaginDual G) (f : SmoothPeriodicModulated M γ) :
    isotypicProjCLM M χ f ∈ isotypicSubspace M γ χ := by
  intro k g
  rw [isotypicProjCLM_apply, isotypicProjCLM_apply]
  let μ₁ : Measure M.normOne := TauCeti.haarProb M.normOne
  have hshift := integral_mul_right_eq_self (μ := μ₁)
    (fun h : M.normOne ↦ (star (χ (h : G) : ℂ)) * f ((h : G) * g)) k
  rw [← hshift, ← integral_const_mul]
  congr 1; ext h
  have hchar : (χ (k : G) : ℂ) * star (χ ((h * k : M.normOne) : G) : ℂ) =
      star (χ (h : G) : ℂ) := by
    rw [Subgroup.coe_mul, map_mul, Circle.coe_mul, star_mul']
    have hunit : (χ (k : G) : ℂ) * star (χ (k : G) : ℂ) = 1 := by
      rw [Complex.star_def, ← Circle.coe_inv_eq_conj, ← Circle.coe_mul, mul_inv_cancel,
        Circle.coe_one]
    calc (χ (k : G) : ℂ) * (star (χ (h : G) : ℂ) * star (χ (k : G) : ℂ))
        = ((χ (k : G) : ℂ) * star (χ (k : G) : ℂ)) * star (χ (h : G) : ℂ) := by ring
      _ = star (χ (h : G) : ℂ) := by rw [hunit, one_mul]
  calc (star (χ (h : G) : ℂ)) * f ((h : G) * ((k : G) * g))
      = ((χ (k : G) : ℂ) * star (χ ((h * k : M.normOne) : G) : ℂ)) *
          f (((h * k : M.normOne) : G) * g) := by
        rw [hchar, Subgroup.coe_mul, mul_assoc]
    _ = (χ (k : G) : ℂ) * (star (χ ((h * k : M.normOne) : G) : ℂ) *
          f (((h * k : M.normOne) : G) * g)) := by ring

/-- `isotypicProjCLM M χ` fixes every element of `isotypicSubspace M γ χ`. -/
theorem isotypicProjCLM_eq_self_of_mem (M : ModulatedLCA G) {γ : G}
    [hγ : Fact (M.logNorm γ ≠ 0)] (χ : PontryaginDual G) {f : SmoothPeriodicModulated M γ}
    (hf : f ∈ isotypicSubspace M γ χ) :
    isotypicProjCLM M χ f = f := by
  refine DFunLike.ext _ _ fun g ↦ ?_
  rw [isotypicProjCLM_apply]
  have hpt : ∀ h : M.normOne, (star (χ (h : G) : ℂ)) * f ((h : G) * g) = f g := fun h ↦ by
    rw [hf h g, ← mul_assoc]
    have hunit : star (χ (h : G) : ℂ) * (χ (h : G) : ℂ) = 1 := by
      rw [Complex.star_def, ← Circle.coe_inv_eq_conj, ← Circle.coe_mul, inv_mul_cancel,
        Circle.coe_one]
    rw [hunit, one_mul]
  simp_rw [hpt]
  rw [integral_const, probReal_univ, one_smul]

/-- **Idempotence** of $\Psi_\chi$ on $\mathcal{S}(G/\gamma^{\mathbb{Z}})$. -/
theorem isotypicProjCLM_idempotent (M : ModulatedLCA G) {γ : G} [Fact (M.logNorm γ ≠ 0)]
    (χ : PontryaginDual G) (f : SmoothPeriodicModulated M γ) :
    isotypicProjCLM M χ (isotypicProjCLM M χ f) = isotypicProjCLM M χ f :=
  isotypicProjCLM_eq_self_of_mem M χ (isotypicProjCLM_mem_isotypicSubspace M χ f)

/-- The range of `isotypicProjCLM M χ` is precisely `isotypicSubspace M γ χ`. -/
theorem range_isotypicProjCLM_eq_isotypicSubspace (M : ModulatedLCA G) {γ : G}
    [hγ : Fact (M.logNorm γ ≠ 0)] (χ : PontryaginDual G) :
    LinearMap.range (isotypicProjCLM M (γ := γ) χ).toLinearMap = isotypicSubspace M γ χ := by
  ext f
  simp only [LinearMap.mem_range, ContinuousLinearMap.coe_coe]
  exact ⟨fun ⟨g, hg⟩ ↦ hg ▸ isotypicProjCLM_mem_isotypicSubspace M χ g,
    fun hf ↦ ⟨f, isotypicProjCLM_eq_self_of_mem M χ hf⟩⟩

/-- `isotypicProjCLM M χ` has closed range in `SmoothPeriodicModulated M γ`. -/
theorem isClosed_range_isotypicProjCLM (M : ModulatedLCA G) {γ : G} [hγ : Fact (M.logNorm γ ≠ 0)]
    (χ : PontryaginDual G) :
    IsClosed (Set.range (isotypicProjCLM M (γ := γ) χ)) := by
  have heq : Set.range (isotypicProjCLM M (γ := γ) χ) =
      (isotypicSubspace M γ χ : Set (SmoothPeriodicModulated M γ)) := by
    rw [← range_isotypicProjCLM_eq_isotypicSubspace M (γ := γ) χ]
    rfl
  rw [heq]
  exact isClosed_isotypicSubspace M χ

/-- `isotypicProjCLM M χ` is relatively open onto its range. -/
theorem isOpenMap_rangeRestrict_isotypicProjCLM (M : ModulatedLCA G) {γ : G}
    [hγ : Fact (M.logNorm γ ≠ 0)] (χ : PontryaginDual G) :
    IsOpenMap (isotypicProjCLM M (γ := γ) χ).toLinearMap.rangeRestrict := by
  intro U hU
  rw [isOpen_iff_mem_nhds]
  rintro ⟨y, hy⟩ ⟨x, hxU, hxy⟩
  have hyeq : y = isotypicProjCLM M χ x := (congr_arg Subtype.val hxy).symm
  let S : LinearMap.range (isotypicProjCLM M (γ := γ) χ).toLinearMap →
      SmoothPeriodicModulated M γ :=
    fun z ↦ (z : SmoothPeriodicModulated M γ) - y + x
  have hS_cont : Continuous S :=
    (continuous_subtype_val.sub continuous_const).add continuous_const
  have hS_y : S ⟨y, hy⟩ = x := by simp [S]
  have hmem : S ⁻¹' U ∈
      𝓝 (⟨y, hy⟩ : LinearMap.range (isotypicProjCLM M (γ := γ) χ).toLinearMap) :=
    hS_cont.continuousAt.preimage_mem_nhds (by rw [hS_y]; exact hU.mem_nhds hxU)
  refine Filter.mem_of_superset hmem fun z hz ↦ ⟨S z, hz, Subtype.ext ?_⟩
  change isotypicProjCLM M χ ((z : SmoothPeriodicModulated M γ) - y + x) = z.1
  obtain ⟨w, hw⟩ := z.2
  have hzfix : isotypicProjCLM M χ z.1 = z.1 := by
    rw [← hw]; exact isotypicProjCLM_idempotent M χ w
  have hyfix : isotypicProjCLM M χ y = y := by
    rw [hyeq]; exact isotypicProjCLM_idempotent M χ x
  rw [map_add, map_sub, hzfix, hyfix, ← hyeq, sub_add_cancel]

end WithBorel

/-- The $m$-th **fiber Fourier coefficient functional**
`a_{χ,m} : StrongDual ℂ (SmoothPeriodicModulated M γ)` on $\mathcal{S}(G/\gamma^{\mathbb{Z}})$,
obtained by composing the $\mathbb{R}/L\mathbb{Z}$ Fourier coefficient
`fourierCoeffCLM |M.logNorm γ| (signIndex M γ m)` with `isotypicEquivPeriodic` and the isotypic
projection `isotypicProjCLM`. On $f \in \mathcal{S}_\chi(G/\gamma^{\mathbb{Z}})$,
$a_{\chi,m}(f) = |\log|\gamma|_G|^{-1} \int_0^{|\log|\gamma|_G|}
f(\tau(e^u)) e^{i \cdot \mathrm{twistRate} \cdot u - 2\pi i \mathrm{sign}(m) u / L}\,du$. -/
noncomputable def fiberFourierCoeffCLM [MeasurableSpace G] [BorelSpace G] (M : ModulatedLCA G)
    {γ : G} [Fact (M.logNorm γ ≠ 0)] (χ : PontryaginDual G) (m : ℤ) :
    StrongDual ℂ (SmoothPeriodicModulated M γ) :=
  let P : SmoothPeriodicModulated M γ →L[ℂ] isotypicSubspace M γ χ :=
    { toLinearMap := (isotypicProjCLM M χ).toLinearMap.codRestrict
        (isotypicSubspace M γ χ) (isotypicProjCLM_mem_isotypicSubspace M χ)
      cont := (isotypicProjCLM M χ).continuous.subtype_mk _ }
  ((SmoothPeriodic.fourierCoeffCLM (L := |M.logNorm γ|) (signIndex M γ m)).comp
    (isotypicEquivPeriodic M χ).toContinuousLinearMap).comp P

@[simp, grind =]
theorem fiberFourierCoeffCLM_apply [MeasurableSpace G] [BorelSpace G] (M : ModulatedLCA G)
    {γ : G} [Fact (M.logNorm γ ≠ 0)] (χ : PontryaginDual G) (m : ℤ)
    (f : SmoothPeriodicModulated M γ) :
    fiberFourierCoeffCLM M χ m f =
      SmoothPeriodic.fourierCoeff |M.logNorm γ| (signIndex M γ m)
        (isotypicEquivPeriodic M χ
          ⟨isotypicProjCLM M χ f, isotypicProjCLM_mem_isotypicSubspace M χ f⟩) := rfl

theorem fiberFourierCoeffCLM_of_mem [MeasurableSpace G] [BorelSpace G] (M : ModulatedLCA G)
    {γ : G} [hγ : Fact (M.logNorm γ ≠ 0)] (χ : PontryaginDual G) (m : ℤ)
    {f : SmoothPeriodicModulated M γ} (hf : f ∈ isotypicSubspace M γ χ) :
    fiberFourierCoeffCLM M χ m f =
      SmoothPeriodic.fourierCoeff |M.logNorm γ| (signIndex M γ m)
        (isotypicEquivPeriodic M χ ⟨f, hf⟩) := by
  rw [fiberFourierCoeffCLM_apply]
  congr 2
  exact Subtype.ext (isotypicProjCLM_eq_self_of_mem M χ hf)

/-- **Biorthogonality** of `fiberCharElem M hγ.out χ` and `fiberFourierCoeffCLM M χ`. -/
theorem isBiorthogonal_fiberCharElem [MeasurableSpace G] [BorelSpace G] (M : ModulatedLCA G)
    {γ : G} [hγ : Fact (M.logNorm γ ≠ 0)] (χ : PontryaginDual G) :
    IsBiorthogonal (fun m ↦ (fiberCharElem M hγ.out χ m : SmoothPeriodicModulated M γ))
      (fiberFourierCoeffCLM M χ) := by
  have hpos : 0 < |M.logNorm γ| := abs_pos.mpr hγ.out
  refine ⟨fun m ↦ ?_, fun m n hmn ↦ ?_⟩
  · rw [fiberFourierCoeffCLM_of_mem M χ m (fiberCharElem M hγ.out χ m).2]
    change SmoothPeriodic.fourierCoeff |M.logNorm γ| (signIndex M γ m)
      (isotypicEquivPeriodic M χ (fiberCharElem M hγ.out χ m)) = 1
    rw [isotypicEquivPeriodic_fiberCharElem, SmoothPeriodic.fourierCoeff_fourierMode hpos]
    simp
  · rw [fiberFourierCoeffCLM_of_mem M χ m (fiberCharElem M hγ.out χ n).2]
    change SmoothPeriodic.fourierCoeff |M.logNorm γ| (signIndex M γ m)
      (isotypicEquivPeriodic M χ (fiberCharElem M hγ.out χ n)) = 0
    rw [isotypicEquivPeriodic_fiberCharElem, SmoothPeriodic.fourierCoeff_fourierMode hpos]
    have hne : signIndex M γ m ≠ signIndex M γ n :=
      fun h ↦ hmn ((signIndexEquiv M γ).injective h)
    simp [hne]

end SmoothPeriodicModulated

end SmoothPeriodicProj

/-! ### 2. Group periodization $\Phi_\gamma$ -/

section GroupPeriodizationSection

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]

namespace ExpSchwartzModulated

variable {M : ModulatedLCA G} {γ : G}

omit [SecondCountableTopology G] in
private lemma expDecay_of_zpow (φ : ExpSchwartzModulated M)
    (n : ℕ) (k : M.normOne) (u : ℝ) :
    let L : ℝ := |M.logNorm γ|
    ∃ C : ℝ, C = expSeminorm M 1 n φ * Real.exp (|u|) ∧ ∀ m : ℤ,
      ‖iteratedDeriv n (fun v : ℝ ↦ φ (γ ^ m * ((k : G) * M.expSection v))) u‖ ≤
        C * (Real.exp (-L)) ^ m.natAbs := by
  intro L
  refine ⟨expSeminorm M 1 n φ * Real.exp (|u|), rfl, fun m ↦ ?_⟩
  have hm_eq : ∀ v : ℝ, γ ^ m * ((k : G) * M.expSection v) =
      ((M.projNormOne (γ ^ m) * k : M.normOne) : G) * M.expSection (v + (m : ℝ) * M.logNorm γ) :=
    fun v ↦ by
      have hgm : γ ^ m = (M.projNormOne (γ ^ m) : G) * M.expSection (M.logNorm (γ ^ m)) :=
        M.eq_projNormOne_mul_expSection _
      conv_lhs => rw [hgm]
      rw [M.logNorm_zpow, Subgroup.coe_mul, M.expSection_add]
      ac_rfl
  have hfun : (fun v : ℝ ↦ φ (γ ^ m * ((k : G) * M.expSection v))) =
      fun v : ℝ ↦ (φ.slice (M.projNormOne (γ ^ m) * k)) (v + (m : ℝ) * M.logNorm γ) :=
    funext fun v ↦ congr_arg φ (hm_eq v)
  rw [hfun, iteratedDeriv_comp_add_right]
  have hraw := norm_iteratedDeriv_le_exp_neg 1 n φ (M.projNormOne (γ ^ m) * k)
    (u + (m : ℝ) * M.logNorm γ)
  simp only [Nat.cast_one, one_mul] at hraw
  have htri : (m.natAbs : ℝ) * L - |u| ≤ |u + (m : ℝ) * M.logNorm γ| := by
    have h1 := abs_sub_abs_le_abs_sub ((m : ℝ) * M.logNorm γ) (-u)
    have hnat : (m.natAbs : ℝ) = |(m : ℝ)| := by
      rw [← Int.cast_abs, Int.abs_eq_natAbs]; simp
    rw [sub_neg_eq_add, add_comm, abs_mul, abs_neg, ← hnat] at h1
    exact h1
  calc ‖iteratedDeriv n (φ.slice (M.projNormOne (γ ^ m) * k)) (u + (m : ℝ) * M.logNorm γ)‖
      ≤ expSeminorm M 1 n φ * Real.exp (-|u + (m : ℝ) * M.logNorm γ|) := hraw
    _ ≤ expSeminorm M 1 n φ * Real.exp (|u| + (m.natAbs : ℝ) * (-L)) := by
        gcongr; linarith
    _ = (expSeminorm M 1 n φ * Real.exp (|u|)) * (Real.exp (-L)) ^ m.natAbs := by
        rw [Real.exp_add, Real.exp_nat_mul]; ring

omit [SecondCountableTopology G] in
private lemma summable_exp_neg_abs_mul (hγ : M.logNorm γ ≠ 0) :
    Summable (fun m : ℤ ↦ (Real.exp (-|M.logNorm γ|)) ^ m.natAbs) := by
  have hq : Real.exp (-|M.logNorm γ|) < 1 := by
    rw [Real.exp_lt_one_iff]; linarith [abs_pos.mpr hγ]
  have hgeom : Summable (fun k : ℕ ↦ (Real.exp (-|M.logNorm γ|)) ^ k) :=
    summable_geometric_of_lt_one (Real.exp_pos _).le hq
  rw [summable_int_iff_summable_nat_and_neg]
  exact ⟨hgeom.congr fun _ ↦ by simp, hgeom.congr fun _ ↦ by simp⟩

omit [SecondCountableTopology G] in
private lemma hasDerivAt_tsum_periodize (hγ : M.logNorm γ ≠ 0) (φ : ExpSchwartzModulated M)
    (n : ℕ) (k : M.normOne) (u : ℝ) :
    HasDerivAt
      (fun v : ℝ ↦ ∑' m : ℤ,
        iteratedDeriv n (fun w : ℝ ↦ φ (γ ^ m * ((k : G) * M.expSection w))) v)
      (∑' m : ℤ,
        iteratedDeriv (n + 1) (fun w : ℝ ↦ φ (γ ^ m * ((k : G) * M.expSection w))) u) u := by
  set L : ℝ := |M.logNorm γ|
  set R : ℝ := |u| + 1
  have hbound : ∀ (j : ℕ) (m : ℤ) (v : ℝ), v ∈ Set.Ioo (u - 1) (u + 1) →
      ‖iteratedDeriv j (fun w : ℝ ↦ φ (γ ^ m * ((k : G) * M.expSection w))) v‖ ≤
        (expSeminorm M 1 j φ * Real.exp R) * (Real.exp (-L)) ^ m.natAbs := fun j m v hv ↦ by
    obtain ⟨C, rfl, hbd⟩ := expDecay_of_zpow φ j k v
    have hvR : |v| ≤ R := by
      rw [abs_le]; constructor <;> linarith [hv.1, hv.2, le_abs_self u, neg_abs_le u]
    calc ‖iteratedDeriv j (fun w : ℝ ↦ φ (γ ^ m * ((k : G) * M.expSection w))) v‖
        ≤ (expSeminorm M 1 j φ * Real.exp |v|) * (Real.exp (-L)) ^ m.natAbs := hbd m
      _ ≤ (expSeminorm M 1 j φ * Real.exp R) * (Real.exp (-L)) ^ m.natAbs := by gcongr
  have hgeom_int := summable_exp_neg_abs_mul hγ
  have hmem : u ∈ Set.Ioo (u - 1) (u + 1) := ⟨by linarith, by linarith⟩
  have hsum_n : Summable (fun m : ℤ ↦
      iteratedDeriv n (fun w : ℝ ↦ φ (γ ^ m * ((k : G) * M.expSection w))) u) :=
    Summable.of_norm_bounded (hgeom_int.mul_left _) fun m ↦ hbound n m u hmem
  refine hasDerivAt_tsum_of_isPreconnected
    (u := fun m : ℤ ↦ (expSeminorm M 1 (n + 1) φ * Real.exp R) * (Real.exp (-L)) ^ m.natAbs)
    (t := Set.Ioo (u - 1) (u + 1)) (hgeom_int.mul_left _) isOpen_Ioo isPreconnected_Ioo
    (fun m v _ ↦ ?_) (fun m v hv ↦ hbound (n + 1) m v hv) hmem hsum_n hmem
  rw [iteratedDeriv_succ]
  have hm_eq : (fun w : ℝ ↦ φ (γ ^ m * ((k : G) * M.expSection w))) =
      fun w : ℝ ↦ (φ.slice (M.projNormOne (γ ^ m) * k)) (w + (m : ℝ) * M.logNorm γ) := by
    ext w
    have hgm : γ ^ m = (M.projNormOne (γ ^ m) : G) * M.expSection (M.logNorm (γ ^ m)) :=
      M.eq_projNormOne_mul_expSection _
    have harg : γ ^ m * ((k : G) * M.expSection w) =
        ((M.projNormOne (γ ^ m) * k : M.normOne) : G) *
          M.expSection (w + (m : ℝ) * M.logNorm γ) := by
      conv_lhs => rw [hgm]
      rw [M.logNorm_zpow, Subgroup.coe_mul, M.expSection_add]
      ac_rfl
    exact congr_arg φ harg
  have hs_smooth : ContDiff ℝ (⊤ : ℕ∞) (fun w : ℝ ↦ φ (γ ^ m * ((k : G) * M.expSection w))) := by
    rw [hm_eq]
    exact ((φ.slice (M.projNormOne (γ ^ m) * k)).smooth).comp (contDiff_id.add contDiff_const)
  exact ((ExpSchwartzReal.contDiff_iteratedDeriv_of_smooth hs_smooth n).differentiable
    (by simp) v).hasDerivAt

omit [SecondCountableTopology G] in
private lemma iteratedDeriv_tsum_periodize (hγ : M.logNorm γ ≠ 0) (φ : ExpSchwartzModulated M)
    (k : M.normOne) (n : ℕ) :
    iteratedDeriv n (fun v : ℝ ↦ ∑' m : ℤ, φ (γ ^ m * ((k : G) * M.expSection v))) =
      fun v : ℝ ↦ ∑' m : ℤ,
        iteratedDeriv n (fun w : ℝ ↦ φ (γ ^ m * ((k : G) * M.expSection w))) v := by
  induction n with
  | zero => ext v; simp [iteratedDeriv_zero]
  | succ n ih =>
    ext v
    rw [iteratedDeriv_succ, ih]
    exact (hasDerivAt_tsum_periodize hγ φ n k v).deriv

/-- Underlying function of the group periodization $\Phi_\gamma$ on `ExpSchwartzModulated M`. -/
noncomputable def periodizeFun (M : ModulatedLCA G) {γ : G} (hγ : M.logNorm γ ≠ 0)
    (φ : ExpSchwartzModulated M) : SmoothPeriodicModulated M γ where
  toFun g := ∑' m : ℤ, φ (γ ^ m * g)
  smoothSlice' k := by
    refine contDiff_top_of_forall_differentiable_iteratedDeriv fun n ↦ ?_
    rw [iteratedDeriv_tsum_periodize hγ φ k n]
    exact fun u ↦ (hasDerivAt_tsum_periodize hγ φ n k u).differentiableAt
  continuous_iteratedDerivSlice' n := by
    have hrew : (fun p : M.normOne × ℝ ↦
          iteratedDeriv n (fun v : ℝ ↦ ∑' m : ℤ, φ (γ ^ m * ((p.1 : G) * M.expSection v))) p.2) =
        fun p : M.normOne × ℝ ↦ ∑' m : ℤ,
          iteratedDeriv n (fun w : ℝ ↦ φ (γ ^ m * ((p.1 : G) * M.expSection w))) p.2 := by
      ext ⟨k, u⟩
      exact congr_fun (iteratedDeriv_tsum_periodize hγ φ k n) u
    rw [hrew]
    rw [← continuousOn_univ]
    intro ⟨k₀, u₀⟩ _
    have hnhds : Set.univ ×ˢ Set.Icc (u₀ - 1) (u₀ + 1) ∈ 𝓝 (k₀, u₀) := by
      refine mem_nhds_iff.mpr ⟨Set.univ ×ˢ Set.Ioo (u₀ - 1) (u₀ + 1), ?_,
        isOpen_univ.prod isOpen_Ioo, ⟨Set.mem_univ k₀, ⟨by linarith, by linarith⟩⟩⟩
      exact Set.prod_mono Subset.rfl Set.Ioo_subset_Icc_self
    refine ContinuousAt.continuousWithinAt ?_
    refine ContinuousOn.continuousAt ?_ hnhds
    refine continuousOn_tsum (u := fun m : ℤ ↦
        (expSeminorm M 1 n φ * Real.exp (|u₀| + 1)) * (Real.exp (-|M.logNorm γ|)) ^ m.natAbs)
      (fun m ↦ ?_) ((summable_exp_neg_abs_mul hγ).mul_left _) fun m ⟨k, u⟩ ⟨_, hu⟩ ↦ ?_
    · have hfn : (fun p : M.normOne × ℝ ↦
            iteratedDeriv n (fun w : ℝ ↦ φ (γ ^ m * ((p.1 : G) * M.expSection w))) p.2) =
          fun p : M.normOne × ℝ ↦
            iteratedDeriv n (fun w : ℝ ↦ φ (((M.projNormOne (γ ^ m) * p.1 : M.normOne) : G) *
              M.expSection w)) (p.2 + (m : ℝ) * M.logNorm γ) := by
        ext ⟨k, u⟩
        have hm_eq : (fun w : ℝ ↦ φ (γ ^ m * ((k : G) * M.expSection w))) =
            fun w : ℝ ↦
              (fun v : ℝ ↦ φ (((M.projNormOne (γ ^ m) * k : M.normOne) : G) * M.expSection v))
                (w + (m : ℝ) * M.logNorm γ) := by
          ext w
          have hgm : γ ^ m = (M.projNormOne (γ ^ m) : G) * M.expSection (M.logNorm (γ ^ m)) :=
            M.eq_projNormOne_mul_expSection _
          have harg : γ ^ m * ((k : G) * M.expSection w) =
              ((M.projNormOne (γ ^ m) * k : M.normOne) : G) *
                M.expSection (w + (m : ℝ) * M.logNorm γ) := by
            conv_lhs => rw [hgm]
            rw [M.logNorm_zpow, Subgroup.coe_mul, M.expSection_add]
            ac_rfl
          exact congr_arg φ harg
        rw [hm_eq]
        exact iteratedDeriv_comp_add_right n
          (fun v : ℝ ↦ φ (((M.projNormOne (γ ^ m) * k : M.normOne) : G) * M.expSection v))
          ((m : ℝ) * M.logNorm γ) u
      rw [hfn]
      exact ((φ.continuous_iteratedDerivSlice' n).comp
        ((continuous_const.mul continuous_fst).prodMk
          (continuous_snd.add continuous_const))).continuousOn
    · obtain ⟨C, rfl, hbd⟩ := expDecay_of_zpow φ n k u
      have huR : |u| ≤ |u₀| + 1 := by
        rw [abs_le]; constructor <;> linarith [hu.1, hu.2, le_abs_self u₀, neg_abs_le u₀]
      exact (hbd m).trans (by gcongr)
  periodic' g := by
    rw [← (Equiv.addRight (1 : ℤ)).tsum_eq (fun m : ℤ ↦ φ (γ ^ m * g))]
    congr 1; ext m
    change φ (γ ^ m * (γ * g)) = φ (γ ^ (m + 1) * g)
    rw [zpow_add_one]
    congr 1; ac_rfl

/-- The **group periodization operator**
$\Phi_\gamma : \mathcal{S}_E(G) \to_L \mathcal{S}(G/\gamma^{\mathbb{Z}})$ sending
$(\Phi_\gamma \varphi)(g) = \sum_{n \in \mathbb{Z}} \varphi(\gamma^n g)$. -/
noncomputable def periodizeCLM (M : ModulatedLCA G) {γ : G}
    [hγ : Fact (M.logNorm γ ≠ 0)] :
    ExpSchwartzModulated M →L[ℂ] SmoothPeriodicModulated M γ :=
  let toLin : ExpSchwartzModulated M →ₗ[ℂ] SmoothPeriodicModulated M γ :=
    { toFun := periodizeFun M hγ.out
      map_add' := fun φ₁ φ₂ ↦ by
        refine DFunLike.ext _ _ fun g ↦ ?_
        change (∑' m : ℤ, (φ₁ (γ ^ m * g) + φ₂ (γ ^ m * g))) =
          (∑' m : ℤ, φ₁ (γ ^ m * g)) + ∑' m : ℤ, φ₂ (γ ^ m * g)
        have hs : ∀ ψ : ExpSchwartzModulated M, Summable (fun m : ℤ ↦ ψ (γ ^ m * g)) := fun ψ ↦ by
          obtain ⟨C, rfl, hbd⟩ :=
            expDecay_of_zpow (γ := γ) ψ 0 (M.projNormOne g) (M.logNorm g)
          refine Summable.of_norm_bounded
            (g := fun i : ℤ ↦
              expSeminorm M 1 0 ψ * Real.exp |M.logNorm g| * Real.exp (-|M.logNorm γ|) ^ i.natAbs)
            ((summable_exp_neg_abs_mul hγ.out).mul_left _) fun m ↦ ?_
          have hg := hbd m
          rw [iteratedDeriv_zero] at hg
          rwa [← M.eq_projNormOne_mul_expSection g] at hg
        exact (hs φ₁).tsum_add (hs φ₂)
      map_smul' := fun c φ ↦ by
        refine DFunLike.ext _ _ fun g ↦ ?_
        change (∑' m : ℤ, c * φ (γ ^ m * g)) = c * ∑' m : ℤ, φ (γ ^ m * g)
        exact tsum_mul_left }
  { toLinearMap := toLin
    cont := withSeminorms.continuous_of_isBounded
      (SmoothPeriodicModulated.withSeminorms_ck M γ) toLin fun n ↦ by
      set L : ℝ := |M.logNorm γ|
      have hL : 0 < L := abs_pos.mpr hγ.out
      have h1q : 0 < 1 - Real.exp (-L) := by
        have : Real.exp (-L) < 1 := by rw [Real.exp_lt_one_iff]; linarith
        linarith
      set C0 : ℝ := 2 / (1 - Real.exp (-L))
      have hC0_nn : 0 ≤ C0 := by positivity
      set C : ℝ := ((n : ℝ) + 1) * C0
      refine ⟨{max 1 n}, ⟨C, by positivity⟩, fun φ ↦ ?_⟩
      simp only [Seminorm.comp_apply, Finset.sup_singleton]
      change SmoothPeriodicModulated.ckSeminorm hγ.out n (periodizeFun M hγ.out φ) ≤
        C * seminorm M (max 1 n) φ
      rw [SmoothPeriodicModulated.ckSeminorm_apply]
      calc ∑ j ∈ Finset.range (n + 1),
            SmoothPeriodicModulated.derivSeminorm hγ.out j (periodizeFun M hγ.out φ)
          ≤ ∑ j ∈ Finset.range (n + 1), C0 * expSeminorm M 1 j φ := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            refine SmoothPeriodicModulated.derivSeminorm_le_of_forall hγ.out j _ fun k u ↦ ?_
            have hslice : (fun v : ℝ ↦ periodizeFun M hγ.out φ ((k : G) * M.expSection v)) =
                fun v : ℝ ↦ ∑' m : ℤ, φ (γ ^ m * ((k : G) * M.expSection v)) := rfl
            rw [hslice, iteratedDeriv_tsum_periodize hγ.out φ k j]
            have hdom : ∀ m : ℤ,
                ‖iteratedDeriv j (fun w : ℝ ↦ φ (γ ^ m * ((k : G) * M.expSection w))) u‖ ≤
                  expSeminorm M 1 j φ * Real.exp (-1 * |u + (m : ℝ) * M.logNorm γ|) := fun m ↦ by
              have hm_eq : (fun w : ℝ ↦ φ (γ ^ m * ((k : G) * M.expSection w))) =
                  fun w : ℝ ↦
                    (φ.slice (M.projNormOne (γ ^ m) * k)) (w + (m : ℝ) * M.logNorm γ) := by
                ext w
                have hgm : γ ^ m = (M.projNormOne (γ ^ m) : G) * M.expSection (M.logNorm (γ ^ m)) :=
                  M.eq_projNormOne_mul_expSection _
                have harg : γ ^ m * ((k : G) * M.expSection w) =
                    ((M.projNormOne (γ ^ m) * k : M.normOne) : G) *
                      M.expSection (w + (m : ℝ) * M.logNorm γ) := by
                  conv_lhs => rw [hgm]
                  rw [M.logNorm_zpow, Subgroup.coe_mul, M.expSection_add]
                  ac_rfl
                exact congr_arg φ harg
              rw [hm_eq, iteratedDeriv_comp_add_right]
              simpa [Nat.cast_one, neg_one_mul] using
                norm_iteratedDeriv_le_exp_neg 1 j φ (M.projNormOne (γ ^ m) * k)
                  (u + (m : ℝ) * M.logNorm γ)
            have hsum_exp :
                Summable (fun m : ℤ ↦ Real.exp (-1 * |u + (m : ℝ) * M.logNorm γ|)) := by
              have h1 := ExpSchwartzReal.summable_exp_neg_shift hL zero_lt_one
                (if 0 < M.logNorm γ then u else -u)
              rcases lt_or_gt_of_ne hγ.out with hneg | hpos
              · simp only [not_lt.mpr hneg.le, ↓reduceIte] at h1
                have heq : (fun m : ℤ ↦ Real.exp (-1 * |u + (m : ℝ) * M.logNorm γ|)) =
                    fun m : ℤ ↦ Real.exp (-1 * |-u + (m : ℝ) * L|) := by
                  ext m; congr 2
                  have hlin : |u + (m : ℝ) * M.logNorm γ| = |-u + (m : ℝ) * L| := by
                    rw [← abs_neg (u + (m : ℝ) * M.logNorm γ), neg_add]
                    have hLneg : L = -M.logNorm γ := abs_of_neg hneg
                    rw [hLneg]; ring_nf
                  exact hlin
                rwa [heq]
              · simp only [hpos, ↓reduceIte] at h1
                have heq : (fun m : ℤ ↦ Real.exp (-1 * |u + (m : ℝ) * M.logNorm γ|)) =
                    fun m : ℤ ↦ Real.exp (-1 * |u + (m : ℝ) * L|) := by
                  ext m; congr 2
                  have hLpos : L = M.logNorm γ := abs_of_pos hpos
                  rw [hLpos]
                rwa [heq]
            have hsum_norm : Summable (fun m : ℤ ↦
                ‖iteratedDeriv j (fun w : ℝ ↦ φ (γ ^ m * ((k : G) * M.expSection w))) u‖) :=
              (hsum_exp.mul_left _).of_nonneg_of_le (fun _ ↦ norm_nonneg _) hdom
            have htsum_le : ∑' m : ℤ, Real.exp (-1 * |u + (m : ℝ) * M.logNorm γ|) ≤ C0 := by
              rcases lt_or_gt_of_ne hγ.out with hneg | hpos
              · have heq : (fun m : ℤ ↦ Real.exp (-1 * |u + (m : ℝ) * M.logNorm γ|)) =
                    fun m : ℤ ↦ Real.exp (-1 * |-u + (m : ℝ) * L|) := by
                  ext m; congr 2
                  have hlin : |u + (m : ℝ) * M.logNorm γ| = |-u + (m : ℝ) * L| := by
                    rw [← abs_neg (u + (m : ℝ) * M.logNorm γ), neg_add]
                    have hLneg : L = -M.logNorm γ := abs_of_neg hneg
                    rw [hLneg]; ring_nf
                  exact hlin
                rw [heq]
                simpa [C0, neg_one_mul] using
                  ExpSchwartzReal.tsum_exp_neg_shift_le hL zero_lt_one (-u)
              · have heq : (fun m : ℤ ↦ Real.exp (-1 * |u + (m : ℝ) * M.logNorm γ|)) =
                    fun m : ℤ ↦ Real.exp (-1 * |u + (m : ℝ) * L|) := by
                  ext m; congr 2
                  have hLpos : L = M.logNorm γ := abs_of_pos hpos
                  rw [hLpos]
                rw [heq]
                simpa [C0, neg_one_mul] using
                  ExpSchwartzReal.tsum_exp_neg_shift_le hL zero_lt_one u
            calc ‖∑' m : ℤ, iteratedDeriv j (fun w : ℝ ↦ φ (γ ^ m * ((k : G) * M.expSection w))) u‖
                ≤ ∑' m : ℤ,
                    ‖iteratedDeriv j (fun w : ℝ ↦ φ (γ ^ m * ((k : G) * M.expSection w))) u‖ :=
                  norm_tsum_le_tsum_norm hsum_norm
              _ ≤ ∑' m : ℤ,
                    expSeminorm M 1 j φ * Real.exp (-1 * |u + (m : ℝ) * M.logNorm γ|) :=
                  hsum_norm.tsum_le_tsum hdom (hsum_exp.mul_left _)
              _ = expSeminorm M 1 j φ * ∑' m : ℤ, Real.exp (-1 * |u + (m : ℝ) * M.logNorm γ|) :=
                  tsum_mul_left
              _ ≤ expSeminorm M 1 j φ * C0 := by gcongr
              _ = C0 * expSeminorm M 1 j φ := mul_comm _ _
        _ ≤ ∑ _j ∈ Finset.range (n + 1), C0 * seminorm M (max 1 n) φ := by
            refine Finset.sum_le_sum fun j hj ↦ ?_
            have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
            exact mul_le_mul_of_nonneg_left
              (expSeminorm_le_seminorm (le_max_left 1 n) (hjn.trans (le_max_right 1 n)) φ) hC0_nn
        _ = C * seminorm M (max 1 n) φ := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
            push_cast; dsimp only [C]; ring }

omit [SecondCountableTopology G] in
@[simp, grind =]
theorem periodizeCLM_apply (M : ModulatedLCA G) {γ : G} [Fact (M.logNorm γ ≠ 0)]
    (φ : ExpSchwartzModulated M) (g : G) :
    periodizeCLM M (γ := γ) φ g = ∑' m : ℤ, φ (γ ^ m * g) := rfl

/-- Continuous linear right inverse of `periodizeCLM M` built from a smooth compactly supported
periodic partition of unity `ψ(log |g|_G)`. -/
noncomputable def periodizeRightInverseCLM (M : ModulatedLCA G) {γ : G}
    [hγ : Fact (M.logNorm γ ≠ 0)] :
    SmoothPeriodicModulated M γ →L[ℂ] ExpSchwartzModulated M :=
  let L : ℝ := |M.logNorm γ|
  have hL : 0 < L := abs_pos.mpr hγ.out
  let ψ := (ExpSchwartzReal.exists_smooth_compactSupport_partition hL).choose
  have hψ_smooth : ContDiff ℝ (⊤ : ℕ∞) ψ :=
    (ExpSchwartzReal.exists_smooth_compactSupport_partition hL).choose_spec.1
  have hψ_supp : HasCompactSupport ψ :=
    (ExpSchwartzReal.exists_smooth_compactSupport_partition hL).choose_spec.2.1
  let ψC : ℝ → ℂ := fun u ↦ (ψ u : ℂ)
  have hψC_smooth : ContDiff ℝ (⊤ : ℕ∞) ψC := Complex.ofRealCLM.contDiff.comp hψ_smooth
  have hψC_supp : HasCompactSupport ψC := hψ_supp.comp_left Complex.ofReal_zero
  have hψC_bd : ∀ (k j : ℕ), ∃ M0 : ℝ, 0 ≤ M0 ∧ ∀ u : ℝ,
      Real.exp ((k : ℝ) * |u|) * ‖iteratedDeriv j ψC u‖ ≤ M0 := fun k j ↦ by
    have hcs : HasCompactSupport (fun u : ℝ ↦ Real.exp ((k : ℝ) * |u|) * ‖iteratedDeriv j ψC u‖) :=
      (ExpSchwartzReal.hasCompactSupport_iteratedDeriv hψC_supp j).norm.mul_left
    have hcont : Continuous (fun u : ℝ ↦ Real.exp ((k : ℝ) * |u|) * ‖iteratedDeriv j ψC u‖) :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_abs)).mul
        ((ExpSchwartzReal.contDiff_iteratedDeriv_of_smooth hψC_smooth j).continuous.norm)
    obtain ⟨M0, hM0⟩ := hcont.bounded_above_of_compact_support hcs
    refine ⟨max M0 0, le_max_right M0 0, fun u ↦ ?_⟩
    have hnn : 0 ≤ Real.exp ((k : ℝ) * |u|) * ‖iteratedDeriv j ψC u‖ := by positivity
    exact (by simpa [Real.norm_of_nonneg hnn] using hM0 u : _ ≤ M0).trans (le_max_left M0 0)
  let raw : SmoothPeriodicModulated M γ → ExpSchwartzModulated M := fun f ↦
    ⟨fun g ↦ ψC (M.logNorm g) * f g,
      fun k ↦ by
        have hs : (fun u : ℝ ↦ ψC (M.logNorm ((k : G) * M.expSection u)) *
              f ((k : G) * M.expSection u)) =
            fun u : ℝ ↦ ψC u * f ((k : G) * M.expSection u) := by
          ext u
          have hk_log : M.logNorm (k : G) = 0 := M.logNorm_coe k
          simp [hk_log]
        rw [hs]
        exact hψC_smooth.mul (f.smoothSlice' k),
      fun n ↦ by
        have hfun : (fun p : M.normOne × ℝ ↦
              iteratedDeriv n (fun u : ℝ ↦ ψC (M.logNorm ((p.1 : G) * M.expSection u)) *
                f ((p.1 : G) * M.expSection u)) p.2) =
            fun p : M.normOne × ℝ ↦
              ∑ j ∈ Finset.range (n + 1), (n.choose j : ℂ) * iteratedDeriv j ψC p.2 *
                iteratedDeriv (n - j) (fun v : ℝ ↦ f ((p.1 : G) * M.expSection v)) p.2 := by
          ext ⟨k, u⟩
          have hs : (fun v : ℝ ↦ ψC (M.logNorm ((k : G) * M.expSection v)) *
                f ((k : G) * M.expSection v)) =
              fun v : ℝ ↦ ψC v * f ((k : G) * M.expSection v) := by
            ext v
            have hk_log : M.logNorm (k : G) = 0 := M.logNorm_coe k
            simp [hk_log]
          rw [hs]
          have h1 := iteratedDeriv_mul (n := n) (x := u)
            (hψC_smooth.contDiffAt.of_le (mod_cast le_top))
            ((f.smoothSlice' k).contDiffAt.of_le (mod_cast le_top))
          change iteratedDeriv n (ψC * fun v : ℝ ↦ f ((k : G) * M.expSection v)) u = _
          convert h1 using 1
        rw [hfun]
        refine continuous_finsetSum _ fun j _ ↦ ?_
        exact (continuous_const.mul
          ((ExpSchwartzReal.contDiff_iteratedDeriv_of_smooth hψC_smooth j).continuous.comp
            continuous_snd)).mul (f.continuous_iteratedDerivSlice' (n - j)),
      fun m n ↦ by
        choose M0 hM0_nn hM0_le using hψC_bd m
        set C : ℝ := ∑ j ∈ Finset.range (n + 1),
          (n.choose j : ℝ) * M0 j * SmoothPeriodicModulated.ckSeminorm hγ.out n f
        refine ⟨C, fun k u ↦ ?_⟩
        have hs : (fun v : ℝ ↦ ψC (M.logNorm ((k : G) * M.expSection v)) *
              f ((k : G) * M.expSection v)) =
            fun v : ℝ ↦ ψC v * f ((k : G) * M.expSection v) := by
          ext v
          have hk_log : M.logNorm (k : G) = 0 := M.logNorm_coe k
          simp [hk_log]
        rw [hs]
        have hleib : iteratedDeriv n (fun v : ℝ ↦ ψC v * f ((k : G) * M.expSection v)) u =
            ∑ j ∈ Finset.range (n + 1), (n.choose j : ℂ) * iteratedDeriv j ψC u *
              iteratedDeriv (n - j) (fun v : ℝ ↦ f ((k : G) * M.expSection v)) u := by
          have h1 := iteratedDeriv_mul (n := n) (x := u)
            (hψC_smooth.contDiffAt.of_le (mod_cast le_top))
            ((f.smoothSlice' k).contDiffAt.of_le (mod_cast le_top))
          change iteratedDeriv n (ψC * fun v : ℝ ↦ f ((k : G) * M.expSection v)) u = _
          convert h1 using 1
        rw [hleib]
        calc Real.exp ((m : ℝ) * |u|) *
              ‖∑ j ∈ Finset.range (n + 1), (n.choose j : ℂ) * iteratedDeriv j ψC u *
                iteratedDeriv (n - j) (fun v : ℝ ↦ f ((k : G) * M.expSection v)) u‖
            ≤ Real.exp ((m : ℝ) * |u|) *
                ∑ j ∈ Finset.range (n + 1),
                  ‖(n.choose j : ℂ) * iteratedDeriv j ψC u *
                    iteratedDeriv (n - j) (fun v : ℝ ↦ f ((k : G) * M.expSection v)) u‖ :=
              mul_le_mul_of_nonneg_left (norm_sum_le _ _) (Real.exp_pos _).le
          _ = ∑ j ∈ Finset.range (n + 1),
                (n.choose j : ℝ) * (Real.exp ((m : ℝ) * |u|) * ‖iteratedDeriv j ψC u‖) *
                  ‖iteratedDeriv (n - j) (fun v : ℝ ↦ f ((k : G) * M.expSection v)) u‖ := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [norm_mul, norm_mul, Complex.norm_natCast]; ring
          _ ≤ ∑ j ∈ Finset.range (n + 1),
                (n.choose j : ℝ) * M0 j * SmoothPeriodicModulated.ckSeminorm hγ.out n f := by
              refine Finset.sum_le_sum fun j _ ↦ ?_
              have hd_le :
                  ‖iteratedDeriv (n - j) (fun v : ℝ ↦ f ((k : G) * M.expSection v)) u‖ ≤
                    SmoothPeriodicModulated.ckSeminorm hγ.out n f :=
                (SmoothPeriodicModulated.norm_iteratedDeriv_le_derivSeminorm
                  hγ.out (n - j) f k u).trans
                  (SmoothPeriodicModulated.derivSeminorm_le_ckSeminorm hγ.out (Nat.sub_le n j) f)
              refine mul_le_mul ?_ hd_le (norm_nonneg _)
                (mul_nonneg (Nat.cast_nonneg _) (hM0_nn j))
              exact mul_le_mul_of_nonneg_left (hM0_le j u) (Nat.cast_nonneg _)⟩
  let toLin : SmoothPeriodicModulated M γ →ₗ[ℂ] ExpSchwartzModulated M :=
    { toFun := raw
      map_add' := fun f₁ f₂ ↦ by
        refine DFunLike.ext _ _ fun g ↦ ?_
        change ψC (M.logNorm g) * (f₁ g + f₂ g) = ψC (M.logNorm g) * f₁ g + ψC (M.logNorm g) * f₂ g
        ring
      map_smul' := fun c f ↦ by
        refine DFunLike.ext _ _ fun g ↦ ?_
        change ψC (M.logNorm g) * (c * f g) = c * (ψC (M.logNorm g) * f g)
        ring }
  { toLinearMap := toLin
    cont := (SmoothPeriodicModulated.withSeminorms_ck M γ).continuous_of_isBounded
      withSeminorms toLin fun r ↦ by
      have hbound : ∀ (m n : ℕ), ∃ C : ℝ, 0 ≤ C ∧ ∀ f : SmoothPeriodicModulated M γ,
          expSeminorm M m n (raw f) ≤ C * SmoothPeriodicModulated.ckSeminorm hγ.out n f := by
        intro m n
        choose M0 hM0_nn hM0_le using hψC_bd m
        set C : ℝ := ∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) * M0 j
        refine ⟨C, Finset.sum_nonneg fun j _ ↦ mul_nonneg (Nat.cast_nonneg _) (hM0_nn j),
          fun f ↦ ?_⟩
        refine expSeminorm_le_of_forall m n (raw f) fun k u ↦ ?_
        have hs : (⇑((raw f).slice k) : ℝ → ℂ) =
            fun v : ℝ ↦ ψC v * f ((k : G) * M.expSection v) := by
          ext v
          have hk_log : M.logNorm (k : G) = 0 := M.logNorm_coe k
          change ψC (M.logNorm ((k : G) * M.expSection v)) * f ((k : G) * M.expSection v) = _
          simp [hk_log]
        rw [hs]
        have hleib : iteratedDeriv n (fun v : ℝ ↦ ψC v * f ((k : G) * M.expSection v)) u =
            ∑ j ∈ Finset.range (n + 1), (n.choose j : ℂ) * iteratedDeriv j ψC u *
              iteratedDeriv (n - j) (fun v : ℝ ↦ f ((k : G) * M.expSection v)) u := by
          have h1 := iteratedDeriv_mul (n := n) (x := u)
            (hψC_smooth.contDiffAt.of_le (mod_cast le_top))
            ((f.smoothSlice' k).contDiffAt.of_le (mod_cast le_top))
          change iteratedDeriv n (ψC * fun v : ℝ ↦ f ((k : G) * M.expSection v)) u = _
          convert h1 using 1
        rw [hleib]
        calc Real.exp ((m : ℝ) * |u|) *
              ‖∑ j ∈ Finset.range (n + 1), (n.choose j : ℂ) * iteratedDeriv j ψC u *
                iteratedDeriv (n - j) (fun v : ℝ ↦ f ((k : G) * M.expSection v)) u‖
            ≤ Real.exp ((m : ℝ) * |u|) *
                ∑ j ∈ Finset.range (n + 1),
                  ‖(n.choose j : ℂ) * iteratedDeriv j ψC u *
                    iteratedDeriv (n - j) (fun v : ℝ ↦ f ((k : G) * M.expSection v)) u‖ :=
              mul_le_mul_of_nonneg_left (norm_sum_le _ _) (Real.exp_pos _).le
          _ = ∑ j ∈ Finset.range (n + 1),
                (n.choose j : ℝ) * (Real.exp ((m : ℝ) * |u|) * ‖iteratedDeriv j ψC u‖) *
                  ‖iteratedDeriv (n - j) (fun v : ℝ ↦ f ((k : G) * M.expSection v)) u‖ := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [norm_mul, norm_mul, Complex.norm_natCast]; ring
          _ ≤ ∑ j ∈ Finset.range (n + 1),
                (n.choose j : ℝ) * M0 j * SmoothPeriodicModulated.ckSeminorm hγ.out n f := by
              refine Finset.sum_le_sum fun j _ ↦ ?_
              have hd_le :
                  ‖iteratedDeriv (n - j) (fun v : ℝ ↦ f ((k : G) * M.expSection v)) u‖ ≤
                    SmoothPeriodicModulated.ckSeminorm hγ.out n f :=
                (SmoothPeriodicModulated.norm_iteratedDeriv_le_derivSeminorm
                  hγ.out (n - j) f k u).trans
                  (SmoothPeriodicModulated.derivSeminorm_le_ckSeminorm hγ.out (Nat.sub_le n j) f)
              refine mul_le_mul ?_ hd_le (norm_nonneg _)
                (mul_nonneg (Nat.cast_nonneg _) (hM0_nn j))
              exact mul_le_mul_of_nonneg_left (hM0_le j u) (Nat.cast_nonneg _)
          _ = C * SmoothPeriodicModulated.ckSeminorm hγ.out n f := by rw [← Finset.sum_mul]
      choose C hC_nn hC_le using hbound
      set Ctot : ℝ := ∑ m ∈ Finset.range (r + 1), ∑ n ∈ Finset.range (r + 1), C m n
      have hCtot_nn : 0 ≤ Ctot :=
        Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ hC_nn _ _
      refine ⟨{r}, ⟨Ctot, hCtot_nn⟩, fun f ↦ ?_⟩
      simp only [Seminorm.comp_apply, Finset.sup_singleton]
      change seminorm M r (raw f) ≤ Ctot * SmoothPeriodicModulated.ckSeminorm hγ.out r f
      rw [seminorm_apply]
      calc ∑ m ∈ Finset.range (r + 1), ∑ n ∈ Finset.range (r + 1), expSeminorm M m n (raw f)
          ≤ ∑ m ∈ Finset.range (r + 1), ∑ n ∈ Finset.range (r + 1),
              C m n * SmoothPeriodicModulated.ckSeminorm hγ.out n f :=
            Finset.sum_le_sum fun m _ ↦ Finset.sum_le_sum fun n _ ↦ hC_le m n f
        _ ≤ ∑ m ∈ Finset.range (r + 1), ∑ n ∈ Finset.range (r + 1),
              C m n * SmoothPeriodicModulated.ckSeminorm hγ.out r f :=
            Finset.sum_le_sum fun m _ ↦ Finset.sum_le_sum fun n hn ↦
              mul_le_mul_of_nonneg_left
                (by
                  rw [SmoothPeriodicModulated.ckSeminorm_apply,
                    SmoothPeriodicModulated.ckSeminorm_apply]
                  have hsub := Finset.range_mono
                    (Nat.succ_le_succ (Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)))
                  exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ apply_nonneg _ _)
                (hC_nn m n)
        _ = Ctot * SmoothPeriodicModulated.ckSeminorm hγ.out r f := by
            simp_rw [← Finset.sum_mul]; rfl }

omit [SecondCountableTopology G] in
/-- `periodizeRightInverseCLM` is a continuous linear right inverse of `periodizeCLM`:
`periodizeCLM M (periodizeRightInverseCLM M f) = f`. -/
theorem periodizeCLM_rightInverse (M : ModulatedLCA G) {γ : G} [hγ : Fact (M.logNorm γ ≠ 0)]
    (f : SmoothPeriodicModulated M γ) :
    periodizeCLM M (periodizeRightInverseCLM M f) = f := by
  refine DFunLike.ext _ _ fun g ↦ ?_
  rw [periodizeCLM_apply]
  set L : ℝ := |M.logNorm γ|
  have hL : 0 < L := abs_pos.mpr hγ.out
  set ψ := (ExpSchwartzReal.exists_smooth_compactSupport_partition hL).choose
  have hψ_supp := (ExpSchwartzReal.exists_smooth_compactSupport_partition hL).choose_spec.2.1
  have hψ_part := (ExpSchwartzReal.exists_smooth_compactSupport_partition hL).choose_spec.2.2
  have hterm : ∀ n : ℤ, (periodizeRightInverseCLM M f) (γ ^ n * g) =
      (ψ (M.logNorm g + (n : ℝ) * M.logNorm γ) : ℂ) * f g := fun n ↦ by
    change (ψ (M.logNorm (γ ^ n * g)) : ℂ) * f (γ ^ n * g) = _
    rw [M.logNorm_mul, M.logNorm_zpow, f.periodic_zpow n g, add_comm]
  simp_rw [hterm, tsum_mul_right]
  have hsum_ψ_real : Summable (fun n : ℤ ↦ ψ (M.logNorm g + (n : ℝ) * M.logNorm γ)) := by
    obtain ⟨R, hR⟩ := hψ_supp.isBounded.subset_closedBall (0 : ℝ)
    set N : ℤ := ⌈(|M.logNorm g| + |R| + 1) / L⌉ + 1
    refine summable_of_ne_finset_zero (s := Finset.Icc (-N) N) fun n hn ↦ ?_
    by_contra hne
    have hmem : M.logNorm g + (n : ℝ) * M.logNorm γ ∈ Metric.closedBall (0 : ℝ) R :=
      hR (subset_tsupport _ hne)
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hmem
    have htri := abs_sub_abs_le_abs_sub ((n : ℝ) * M.logNorm γ) (-M.logNorm g)
    rw [sub_neg_eq_add, add_comm, abs_mul, abs_neg] at htri
    have h1 : |(n : ℝ)| * L ≤ |M.logNorm g| + |R| := by linarith [le_abs_self R]
    have hN_gt : (|M.logNorm g| + |R| + 1) / L < (N : ℝ) := by
      have hceil := Int.le_ceil ((|M.logNorm g| + |R| + 1) / L)
      have hN_cast : (N : ℝ) = (⌈(|M.logNorm g| + |R| + 1) / L⌉ : ℝ) + 1 := by
        dsimp only [N]; push_cast; ring
      linarith
    have h2 : |(n : ℝ)| < (N : ℝ) := by
      have hNL : |M.logNorm g| + |R| + 1 < (N : ℝ) * L := (div_lt_iff₀ hL).mp hN_gt
      have hmul_lt : |(n : ℝ)| * L < (N : ℝ) * L := by linarith
      exact (mul_lt_mul_iff_left₀ hL).mp hmul_lt
    have habs := abs_lt.mp h2
    exact hn (Finset.mem_Icc.mpr ⟨by exact_mod_cast habs.1.le, by exact_mod_cast habs.2.le⟩)
  have hcast :
      (∑' n : ℤ, (ψ (M.logNorm g + (n : ℝ) * M.logNorm γ) : ℂ)) =
        ((∑' n : ℤ, ψ (M.logNorm g + (n : ℝ) * M.logNorm γ) : ℝ) : ℂ) :=
    (Complex.ofRealCLM.map_tsum hsum_ψ_real).symm
  rw [hcast]
  have hsum_one : ∑' n : ℤ, ψ (M.logNorm g + (n : ℝ) * M.logNorm γ) = 1 := by
    rcases lt_or_gt_of_ne hγ.out with hneg | hpos
    · have hL_eq : L = -M.logNorm γ := abs_of_neg hneg
      have heq : (fun n : ℤ ↦ ψ (M.logNorm g + (n : ℝ) * M.logNorm γ)) =
          fun n : ℤ ↦ ψ (M.logNorm g + ((Equiv.neg ℤ n : ℤ) : ℝ) * L) := by
        ext n; change _ = ψ (M.logNorm g + ((-n : ℤ) : ℝ) * L)
        rw [hL_eq]; push_cast; congr 2; ring
      rw [heq, (Equiv.neg ℤ).tsum_eq (fun m : ℤ ↦ ψ (M.logNorm g + (m : ℝ) * L))]
      exact hψ_part (M.logNorm g)
    · have hL_eq : L = M.logNorm γ := abs_of_pos hpos
      have heq : (fun n : ℤ ↦ ψ (M.logNorm g + (n : ℝ) * M.logNorm γ)) =
          fun n : ℤ ↦ ψ (M.logNorm g + (n : ℝ) * L) := by
        ext n; rw [hL_eq]
      rw [heq]
      exact hψ_part (M.logNorm g)
  rw [hsum_one, Complex.ofReal_one, one_mul]

omit [SecondCountableTopology G] in
/-- **Surjectivity** of $\Phi_\gamma : \mathcal{S}_E(G) \to \mathcal{S}(G/\gamma^{\mathbb{Z}})$. -/
theorem periodizeCLM_surjective (M : ModulatedLCA G) {γ : G} [Fact (M.logNorm γ ≠ 0)] :
    Function.Surjective (periodizeCLM M (γ := γ)) :=
  fun f ↦ ⟨periodizeRightInverseCLM M f, periodizeCLM_rightInverse M f⟩

omit [SecondCountableTopology G] in
/-- **Openness** of $\Phi_\gamma : \mathcal{S}_E(G) \to \mathcal{S}(G/\gamma^{\mathbb{Z}})$. -/
theorem periodizeCLM_isOpenMap (M : ModulatedLCA G) {γ : G} [hγ : Fact (M.logNorm γ ≠ 0)] :
    IsOpenMap (periodizeCLM M (γ := γ)) := by
  intro U hU
  rw [isOpen_iff_mem_nhds]
  intro y hy
  obtain ⟨x, hxU, rfl⟩ := hy
  have hU0 : (fun z ↦ z + x) ⁻¹' U ∈ 𝓝 (0 : ExpSchwartzModulated M) :=
    (continuous_id.add continuous_const).continuousAt.preimage_mem_nhds
      (by simpa using hU.mem_nhds hxU)
  set V : Set (SmoothPeriodicModulated M γ) :=
    (periodizeRightInverseCLM M (γ := γ)) ⁻¹' ((fun z ↦ z + x) ⁻¹' U)
  have hV0 : V ∈ 𝓝 (0 : SmoothPeriodicModulated M γ) :=
    (periodizeRightInverseCLM M (γ := γ)).continuous.continuousAt.preimage_mem_nhds
      (by simpa [map_zero] using hU0)
  have hVy :
      (fun w ↦ w - periodizeCLM M x) ⁻¹' V ∈ 𝓝 (periodizeCLM M (γ := γ) x) :=
    (continuous_id.sub continuous_const).continuousAt.preimage_mem_nhds (by simpa using hV0)
  refine Filter.mem_of_superset hVy fun w hw ↦ ?_
  refine ⟨periodizeRightInverseCLM M (w - periodizeCLM M x) + x, hw, ?_⟩
  rw [map_add, periodizeCLM_rightInverse, sub_add_cancel]

end ExpSchwartzModulated

end GroupPeriodizationSection

end PeriodicSchauder.Monogenic
