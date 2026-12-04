/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.AvellanedaLin.PeriodicLift

import Mathlib.Analysis.InnerProductSpace.LaxMilgram
import PaperLib.Analysis.Fourier.PeriodicSobolev.Operators
import TauCeti.Analysis.Fourier.Torus.Decay

/-!
# Periodic Cell Problem and Homogenized Matrix

This module establishes the divergence-free periodization identity, periodic cell correctors, and
homogenized coefficient matrix for periodic divergence-form elliptic homogenization in
$\mathbb{R}^d$, building on `PaperLib.Analysis.PDE.AvellanedaLin.PeriodicLift`:

1. **Divergence-free periodization identity**
   (`integral_pullback_inner_gradient_eq_zero_of_divFree`):
   every weakly divergence-free periodic field $F \in L^2(\mathbb{T}^d; \mathbb{R}^d)$ pulls back to
   a weakly divergence-free field $x \mapsto F(\pi(\varepsilon^{-1} x + z))$ on any bounded open
   $\Omega \subseteq \mathbb{R}^d$.
2. **Periodic cell correctors and homogenized matrix** (`cellCorrector`, `cellFluxL2`,
   `homogenizedMatrix`, `homogenizedMatrix_isSymm`, `homogenizedMatrix_elliptic`): Lax–Milgram
   existence of $\chi_j \in H^1_{\mathrm{per},0}(\mathbb{T}^d)$ solving
   $-\mathrm{div}_y(A(y)(e_j + \nabla_y \chi_j)) = 0$, together with symmetry and uniform
   ellipticity of $A_{\mathrm{hom}}$ with the same constants $\lambda, \Lambda$.

## Main definitions

* `PaperLib.AvellanedaLin.cellCorrector`: Lax–Milgram periodic cell corrector $\chi_j$.
* `PaperLib.AvellanedaLin.cellFluxL2`: corrector flux $F_j = A(e_j + \nabla_{\mathrm{per}} \chi_j)$.
* `PaperLib.AvellanedaLin.homogenizedMatrix`: homogenized coefficient matrix $A_{\mathrm{hom}}$.

## Main results

* `PaperLib.AvellanedaLin.integral_pullback_inner_gradient_eq_zero_of_divFree`: divergence-free
  periodization identity.
* `PaperLib.AvellanedaLin.cellCorrector_integral_eq_zero`,
  `PaperLib.AvellanedaLin.cellFluxL2_divFree`,
  `PaperLib.AvellanedaLin.integral_cellFluxL2_eq_homogenizedMatrix`: cell-problem weak identity and
  flux average.
* `PaperLib.AvellanedaLin.homogenizedMatrix_isSymm`,
  `PaperLib.AvellanedaLin.homogenizedMatrix_elliptic`,
  `PaperLib.AvellanedaLin.homogenizedMatrix_uniformlyEllipticOn`: symmetry and uniform ellipticity
  of $A_{\mathrm{hom}}$.

## References

* M. Avellaneda and F.-H. Lin, *Compactness methods in the theory of homogenization*,
  Comm. Pure Appl. Math. **40** (1987), no. 6, 803–847.
* Z. Shen, *Periodic Homogenization of Elliptic Systems*, Operator Theory: Advances and
  Applications **269**, Birkhäuser, 2018.

*
  (`\label{sec:al-cell-problem}`, `\label{subsec:al-periodization}`,
  `\label{subsec:al-cell-correctors}`).
-/

open MeasureTheory Filter Topology Complex TopologicalSpace
open scoped ContDiff InnerProductSpace ENNReal NNReal Real Distributions Gradient Matrix

public section

noncomputable section

namespace PaperLib.AvellanedaLin

open UnitAddTorus
open TauCeti

private abbrev intVec {d : ℕ} (k : Fin d → ℤ) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i ↦ (k i : ℝ)

private abbrev boxMeas (d : ℕ) : Measure (UnitAddTorus (Fin d)) :=
  UnitAddTorus.periodicBoxMeasure d (1 : ℝ)

private abbrev pGrad (d : ℕ) :
    PeriodicSobolev d (1 : ℝ) 1 →L[ℝ] Lp (EuclideanSpace ℝ (Fin d)) 2 (boxMeas d) :=
  UnitAddTorus.periodicGradL2 d (1 : ℝ)

private abbrev ZMSub (d : ℕ) : Type :=
  UnitAddTorus.periodicZeroMeanSubspace d (1 : ℝ) 1

private def unitCube (d : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ i : Fin d, x i ∈ Set.Ioc (0 : ℝ) 1}

private def scaledCube {d : ℕ} (ε : ℝ) (z : EuclideanSpace ℝ (Fin d))
    (k : Fin d → ℤ) : Set (EuclideanSpace ℝ (Fin d)) :=
  (fun y : EuclideanSpace ℝ (Fin d) ↦ ε • (y + intVec k - z)) '' unitCube d

private def affineShiftMap {d : ℕ} (ε : ℝ) (hε : 0 < ε) (z : EuclideanSpace ℝ (Fin d))
    (k : Fin d → ℤ) : EuclideanSpace ℝ (Fin d) ≃ᵐ EuclideanSpace ℝ (Fin d) :=
  (Homeomorph.addRight (intVec k - z)).trans
    (Homeomorph.smul (Units.mk0 ε hε.ne')) |>.toMeasurableEquiv

private lemma affineShiftMap_apply {d : ℕ} (ε : ℝ) (hε : 0 < ε) (z : EuclideanSpace ℝ (Fin d))
    (k : Fin d → ℤ) (y : EuclideanSpace ℝ (Fin d)) :
    affineShiftMap ε hε z k y = ε • (y + intVec k - z) := by
  simp [affineShiftMap, add_sub_assoc]

private lemma measurableSet_unitCube (d : ℕ) : MeasurableSet (unitCube d) := by
  have heq : unitCube d = ⋂ i : Fin d, (fun x : EuclideanSpace ℝ (Fin d) ↦ x i) ⁻¹'
      Set.Ioc (0 : ℝ) 1 := by
    ext x; simp [unitCube]
  rw [heq]
  exact MeasurableSet.iInter fun i ↦ measurableSet_Ioc.preimage
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable

private lemma scaledCube_eq_preimage {d : ℕ} (ε : ℝ) (hε : 0 < ε)
    (z : EuclideanSpace ℝ (Fin d)) (k : Fin d → ℤ) :
    scaledCube ε z k = (affineShiftMap ε hε z k).symm ⁻¹' unitCube d := by
  ext x
  simp only [scaledCube, Set.mem_image, Set.mem_preimage]
  constructor
  · rintro ⟨y, hy, rfl⟩
    have h1 : (affineShiftMap ε hε z k).symm (ε • (y + intVec k - z)) = y := by
      rw [← affineShiftMap_apply ε hε z k y]; exact (affineShiftMap ε hε z k).symm_apply_apply y
    rwa [h1]
  · intro hx
    refine ⟨(affineShiftMap ε hε z k).symm x, hx, ?_⟩
    rw [← affineShiftMap_apply ε hε z k]; exact (affineShiftMap ε hε z k).apply_symm_apply x

private lemma measurableSet_scaledCube {d : ℕ} (ε : ℝ) (hε : 0 < ε)
    (z : EuclideanSpace ℝ (Fin d)) (k : Fin d → ℤ) :
    MeasurableSet (scaledCube ε z k) := by
  rw [scaledCube_eq_preimage ε hε z k]
  exact (measurableSet_unitCube d).preimage (affineShiftMap ε hε z k).symm.measurable

private lemma scaledCube_pairwiseDisjoint {d : ℕ} (ε : ℝ) (hε : 0 < ε)
    (z : EuclideanSpace ℝ (Fin d)) :
    Pairwise (fun k₁ k₂ : Fin d → ℤ ↦ Disjoint (scaledCube ε z k₁) (scaledCube ε z k₂)) := by
  intro k₁ k₂ hne
  rw [Set.disjoint_left]
  rintro x ⟨y₁, hy₁, rfl⟩ ⟨y₂, hy₂, hEq⟩
  have hε0 : ε ≠ 0 := hε.ne'
  have hsum : y₂ + intVec k₂ - z = y₁ + intVec k₁ - z := smul_right_injective _ hε0 hEq
  have hadd : y₂ + intVec k₂ = y₁ + intVec k₁ := sub_left_injective hsum
  apply hne
  funext i
  have hi : y₂ i + (k₂ i : ℝ) = y₁ i + (k₁ i : ℝ) := by
    have := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v i) hadd
    simpa [intVec] using this
  have hdiff : ((k₁ i - k₂ i : ℤ) : ℝ) = y₂ i - y₁ i := by push_cast; linarith
  have hlt1 : ((k₁ i - k₂ i : ℤ) : ℝ) < 1 := by linarith [(hy₁ i).1, (hy₂ i).2]
  have hgt : (-1 : ℝ) < ((k₁ i - k₂ i : ℤ) : ℝ) := by linarith [(hy₁ i).2, (hy₂ i).1]
  have hlt1' : k₁ i - k₂ i < 1 := by exact_mod_cast hlt1
  have hgt' : (-1 : ℤ) < k₁ i - k₂ i := by exact_mod_cast hgt
  omega

private lemma mem_scaledCube_ceil {d : ℕ} (ε : ℝ) (hε : 0 < ε)
    (z : EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d)) :
    x ∈ scaledCube ε z (fun i ↦ ⌈ε⁻¹ * x i + z i⌉ - 1) := by
  let k : Fin d → ℤ := fun i ↦ ⌈ε⁻¹ * x i + z i⌉ - 1
  let y : EuclideanSpace ℝ (Fin d) := ε⁻¹ • x + z - intVec k
  refine ⟨y, fun i ↦ ?_, ?_⟩
  · have hyi : y i = (ε⁻¹ * x i + z i) - ((⌈ε⁻¹ * x i + z i⌉ : ℝ) - 1) := by
      simp [y, k, intVec]
    rw [hyi, Set.mem_Ioc]
    constructor
    · linarith [Int.ceil_lt_add_one (ε⁻¹ * x i + z i)]
    · linarith [Int.le_ceil (ε⁻¹ * x i + z i)]
  · ext i
    have hki : (intVec k) i = (k i : ℝ) := rfl
    have hyi : y i = ε⁻¹ * x i + z i - (k i : ℝ) := by
      simp [y, intVec]
    change ε * (y i + (k i : ℝ) - z i) = x i
    rw [hyi]
    field_simp [hε.ne']
    ring

private lemma map_affineShiftMap_volume {d : ℕ} (ε : ℝ) (hε : 0 < ε)
    (z : EuclideanSpace ℝ (Fin d)) (k : Fin d → ℤ) :
    Measure.map (affineShiftMap ε hε z k) (volume : Measure (EuclideanSpace ℝ (Fin d))) =
      ENNReal.ofReal (ε ^ d)⁻¹ • (volume : Measure (EuclideanSpace ℝ (Fin d))) := by
  have hcomp : (affineShiftMap ε hε z k : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) =
      (fun w ↦ ε • w) ∘ (fun y ↦ y + (intVec k - z)) := by
    ext y; simp [affineShiftMap_apply, add_sub_assoc]
  rw [hcomp, ← Measure.map_map (continuous_const_smul ε).measurable
      (measurable_add_const (intVec k - z)),
    (MeasureTheory.measurePreserving_add_right volume (intVec k - z)).map_eq,
    Measure.map_addHaar_smul volume hε.ne', finrank_euclideanSpace_fin,
    abs_of_pos (inv_pos.mpr (pow_pos hε d))]

private lemma integral_periodicBoxMeasure_one_eq_unitCube {d : ℕ}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : UnitAddTorus (Fin d) → E) :
    ∫ y : UnitAddTorus (Fin d), f y ∂(boxMeas d) =
      ∫ x in unitCube d, f (torusProj x) := by
  have h := UnitAddTorus.integral_periodicBoxMeasure_eq_setIntegral_cube (d := d) (L := 1)
    zero_lt_one f
  refine h.trans ?_
  refine setIntegral_congr_fun (measurableSet_unitCube d) fun x _ ↦ ?_
  congr 1; funext i; simp [torusProj_apply]

private lemma memLp_of_continuous_compact {α F : Type*} [TopologicalSpace α] [MeasurableSpace α]
    [OpensMeasurableSpace α] [NormedAddCommGroup F]
    [SecondCountableTopologyEither α F]
    {μ : Measure α} [IsFiniteMeasure μ] {f : α → F} (hf : Continuous f)
    {K : Set α} (hK : IsCompact K) (hμ : ∀ᵐ x ∂μ, x ∈ K) :
    MemLp f 2 μ := by
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hf.continuousOn
  exact MemLp.of_bound hf.aestronglyMeasurable C (hμ.mono fun x hx ↦ hC x hx)

private lemma memLp_integrable_inner {α F : Type*} [MeasurableSpace α]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {μ : Measure α} {f g : α → F} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Integrable (fun x ↦ ⟪f x, g x⟫_ℝ) μ := by
  have hint := L2.integrable_inner (𝕜 := ℝ) (hf.toLp f) (hg.toLp g)
  refine hint.congr ?_
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x hx hy
  rw [hx, hy, real_inner_comm]

private lemma memLp_pullback_restrict {d : ℕ}
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (ε : ℝ) (hε : 0 < ε) (z : EuclideanSpace ℝ (Fin d))
    (f : Lp F 2 (boxMeas d)) :
    MemLp (fun x ↦ f (torusProj (ε⁻¹ • x + z))) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
  (Lp.memLp (pullbackL2 Ω hΩ ε hε z f)).ae_eq (pullbackL2_apply_ae Ω hΩ ε hε z f)

/-! ### 1. Divergence-Free Periodization Identity -/

section Periodization

private lemma torusCoeff_partialDeriv_of_contDiff_periodic {d : ℕ}
    {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg_per : ∀ (x : EuclideanSpace ℝ (Fin d)) (k : Fin d → ℤ), g (x + intVec k) = g x)
    (hg_cd : ContDiff ℝ 1 g) (j : Fin d) (n : Fin d → ℤ) :
    torusCosCoeff (descendPeriodic (fun x ↦ (∇ g x) j)) n =
      -(2 * Real.pi * (n j : ℝ) * torusSinCoeff (descendPeriodic g) n) ∧
    torusSinCoeff (descendPeriodic (fun x ↦ (∇ g x) j)) n =
      2 * Real.pi * (n j : ℝ) * torusCosCoeff (descendPeriodic g) n := by
  have hgrad_per : ∀ (x : EuclideanSpace ℝ (Fin d)) (k : Fin d → ℤ),
      (∇ g (x + intVec k)) j = (∇ g x) j := by
    intro x k
    have hfd : HasFDerivAt (fun y ↦ g (y + intVec k)) (fderiv ℝ g (x + intVec k)) x := by
      have h1 := (hg_cd.differentiable one_ne_zero (x + intVec k)).hasFDerivAt.comp x
        ((hasFDerivAt_id x).add_const (intVec k))
      simpa [Function.comp_def] using h1
    have hfd2 : fderiv ℝ g (x + intVec k) = fderiv ℝ g x := by
      have heq : (fun y ↦ g (y + intVec k)) = g := funext fun y ↦ hg_per y k
      rw [heq] at hfd
      exact hfd.fderiv.symm
    simp only [gradient, hfd2]
  have hg_cont : Continuous (descendPeriodic g) :=
    continuous_descendPeriodic hg_per hg_cd.continuous
  have hdg_cont : Continuous (descendPeriodic (fun x ↦ (∇ g x) j)) := by
    refine continuous_descendPeriodic hgrad_per ?_
    exact (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp
      ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.continuous.comp
        (hg_cd.continuous_fderiv one_ne_zero))
  let f : UnitAddTorus (Fin d) → ℂ := fun y ↦ (descendPeriodic (β := ℝ) g y : ℂ)
  let f' : UnitAddTorus (Fin d) → ℂ := fun y ↦
    (descendPeriodic (β := ℝ) (fun x ↦ (∇ g x) j) y : ℂ)
  let w : Fin d → ℝ := Pi.single j 1
  have hderiv : ∀ y : UnitAddTorus (Fin d),
      HasDerivAt (fun t : ℝ ↦ f (y + fun i ↦ ((t * w i : ℝ) : UnitAddCircle))) (f' y) 0 := by
    intro y
    let x₀ : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 fun i ↦ Quotient.out (y i)
    have hx₀_proj : torusProj x₀ = y := by
      funext i; simp [torusProj_apply, x₀]
    have hcurve : (fun t : ℝ ↦ f (y + fun i ↦ ((t * w i : ℝ) : UnitAddCircle))) =
        fun t : ℝ ↦ (g (x₀ + t • EuclideanSpace.single j (1 : ℝ)) : ℂ) := by
      funext t
      have harg : y + (fun i ↦ ((t * w i : ℝ) : UnitAddCircle)) =
          torusProj (x₀ + t • EuclideanSpace.single j (1 : ℝ)) := by
        rw [← hx₀_proj]
        funext i
        simp only [Pi.add_apply, torusProj_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, w,
          Pi.single_apply]
        rw [← QuotientAddGroup.mk_add]
        congr 1
        by_cases hij : i = j <;> simp [EuclideanSpace.single, hij]
      simp only [f, harg, descendPeriodic_torusProj hg_per]
    rw [hcurve]
    have hline : HasDerivAt (fun t : ℝ ↦ x₀ + t • EuclideanSpace.single j (1 : ℝ))
        (EuclideanSpace.single j (1 : ℝ)) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const
        (EuclideanSpace.single j (1 : ℝ))).const_add x₀
    have hg_d : HasDerivAt (fun t : ℝ ↦ g (x₀ + t • EuclideanSpace.single j (1 : ℝ)))
        (fderiv ℝ g x₀ (EuclideanSpace.single j (1 : ℝ))) 0 := by
      have hdg : HasFDerivAt g (fderiv ℝ g x₀)
          (x₀ + (0 : ℝ) • EuclideanSpace.single j (1 : ℝ)) := by
        simpa using (hg_cd.differentiable one_ne_zero x₀).hasFDerivAt
      exact hdg.comp_hasDerivAt 0 hline
    have hval : fderiv ℝ g x₀ (EuclideanSpace.single j (1 : ℝ)) = (∇ g x₀) j := by
      have h1 : fderiv ℝ g x₀ (EuclideanSpace.single j (1 : ℝ)) =
          ⟪∇ g x₀, EuclideanSpace.single j (1 : ℝ)⟫_ℝ := inner_gradient_left.symm
      rw [h1, PiLp.inner_apply]
      simp [EuclideanSpace.single]
    rw [hval] at hg_d
    have hgrad_per' : ∀ (x : EuclideanSpace ℝ (Fin d)) (k : Fin d → ℤ),
        (∇ g (x + WithLp.toLp 2 fun i ↦ (k i : ℝ))) j = (∇ g x) j := hgrad_per
    have hf'y : f' y = (((∇ g x₀) j : ℝ) : ℂ) := by
      simp only [f', ← hx₀_proj,
        descendPeriodic_torusProj (f := fun x ↦ (∇ g x) j) hgrad_per']
    rw [hf'y]
    exact Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 hg_d
  have hcf := TauCeti.UnitAddTorus.mFourierCoeff_eq_smul_of_hasDerivAt
    (Complex.continuous_ofReal.comp hg_cont) (Complex.continuous_ofReal.comp hdg_cont) hderiv n
  have hsum_w : (∑ i : Fin d, (n i : ℂ) * (w i : ℂ)) = (n j : ℂ) := by
    rw [Finset.sum_eq_single j]
    · simp [w]
    · intro i _ hij; simp [w, hij]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  rw [hsum_w, TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume,
    TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume] at hcf
  simp only [smul_eq_mul, Function.comp_apply] at hcf
  have hre_eq : ∀ (h : UnitAddTorus (Fin d) → ℝ), Continuous h →
      torusCosCoeff h n = (∫ y : UnitAddTorus (Fin d), mFourier (-n) y * (h y : ℂ)).re ∧
      torusSinCoeff h n = (∫ y : UnitAddTorus (Fin d), mFourier (-n) y * (h y : ℂ)).im := by
    intro h hh_cont
    have hh : Integrable (fun y : UnitAddTorus (Fin d) ↦ mFourier (-n) y * (h y : ℂ)) :=
      ((mFourier (-n)).continuous.mul
        (Complex.continuous_ofReal.comp hh_cont)).integrable_of_hasCompactSupport
        (.of_compactSpace _)
    constructor
    · rw [torusCosCoeff_def, show (∫ y, mFourier (-n) y * (h y : ℂ)).re =
          Complex.reCLM (∫ y, mFourier (-n) y * (h y : ℂ)) from rfl,
        ← Complex.reCLM.integral_comp_comm hh]
      exact integral_congr_ae (Eventually.of_forall fun y ↦ by simp [Complex.mul_re])
    · rw [torusSinCoeff_def, show (∫ y, mFourier (-n) y * (h y : ℂ)).im =
          Complex.imCLM (∫ y, mFourier (-n) y * (h y : ℂ)) from rfl,
        ← Complex.imCLM.integral_comp_comm hh]
      exact integral_congr_ae (Eventually.of_forall fun y ↦ by simp [Complex.mul_im])
  obtain ⟨hc1, hs1⟩ := hre_eq _ hdg_cont
  obtain ⟨hc0, hs0⟩ := hre_eq _ hg_cont
  rw [hc1, hs1, hc0, hs0, hcf]
  constructor
  · simp [Complex.mul_re, Complex.mul_im]
  · simp [Complex.mul_re, Complex.mul_im]

private lemma exists_periodicSobolev_of_contDiff_periodic {d : ℕ}
    {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg_per : ∀ (x : EuclideanSpace ℝ (Fin d)) (k : Fin d → ℤ), g (x + intVec k) = g x)
    (hg_cd : ContDiff ℝ 1 g) :
    ∃ ψ : PeriodicSobolev d (1 : ℝ) 1,
      (pGrad d ψ : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d)) =ᵐ[boxMeas d]
        descendPeriodic (∇ g) := by
  have hgrad_per : ∀ (x : EuclideanSpace ℝ (Fin d)) (k : Fin d → ℤ),
      ∇ g (x + intVec k) = ∇ g x := by
    intro x k
    have hfd : HasFDerivAt (fun y ↦ g (y + intVec k)) (fderiv ℝ g (x + intVec k)) x := by
      have h1 := (hg_cd.differentiable one_ne_zero (x + intVec k)).hasFDerivAt.comp x
        ((hasFDerivAt_id x).add_const (intVec k))
      simpa [Function.comp_def] using h1
    have heq : (fun y ↦ g (y + intVec k)) = g := funext fun y ↦ hg_per y k
    rw [heq] at hfd
    simp only [gradient, hfd.fderiv.symm]
  have hbox_eq : boxMeas d = (volume : Measure (UnitAddTorus (Fin d))) := by
    rw [boxMeas, UnitAddTorus.periodicBoxMeasure_def]
    simp
  have hg_cont : Continuous (descendPeriodic g) :=
    continuous_descendPeriodic hg_per hg_cd.continuous
  have hg_mem : MemLp (descendPeriodic g) 2 (boxMeas d) :=
    memLp_of_continuous_compact hg_cont isCompact_univ (Eventually.of_forall fun _ ↦ trivial)
  let u : Lp ℝ 2 (boxMeas d) := hg_mem.toLp (descendPeriodic g)
  have hdj_mem : ∀ j : Fin d, MemLp (descendPeriodic (fun x ↦ (∇ g x) j)) 2 (boxMeas d) := fun j ↦
    memLp_of_continuous_compact
      (continuous_descendPeriodic (fun x k ↦ by rw [hgrad_per]) <|
        (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp
          ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.continuous.comp
            (hg_cd.continuous_fderiv one_ne_zero)))
      isCompact_univ (Eventually.of_forall fun _ ↦ trivial)
  have hcoeff_j : ∀ (j : Fin d) (k : Fin d → ℤ),
      torusCosCoeff ((hdj_mem j).toLp _) k = -(2 * Real.pi * (k j : ℝ) * torusSinCoeff u k) ∧
      torusSinCoeff ((hdj_mem j).toLp _) k = 2 * Real.pi * (k j : ℝ) * torusCosCoeff u k := by
    intro j k
    have h1 : ((hdj_mem j).toLp _ : UnitAddTorus (Fin d) → ℝ) =ᵐ[volume]
        descendPeriodic (fun x ↦ (∇ g x) j) := hbox_eq ▸ (hdj_mem j).coeFn_toLp
    have h2 : (u : UnitAddTorus (Fin d) → ℝ) =ᵐ[volume] descendPeriodic g :=
      hbox_eq ▸ hg_mem.coeFn_toLp
    rw [torusCosCoeff_congr_ae h1, torusSinCoeff_congr_ae h1,
      torusCosCoeff_congr_ae h2, torusSinCoeff_congr_ae h2]
    exact torusCoeff_partialDeriv_of_contDiff_periodic hg_per hg_cd j k
  have hsumm_u : Summable (fun k : Fin d → ℤ ↦ torusCosCoeff u k ^ 2 + torusSinCoeff u k ^ 2) := by
    simpa using (hasSum_norm_sq_periodicBoxMeasure (d := d) (L := 1) zero_lt_one u).summable
  have hsumm_j : ∀ j : Fin d,
      Summable (fun k : Fin d → ℤ ↦
        (2 * Real.pi * (k j : ℝ)) ^ 2 * (torusCosCoeff u k ^ 2 + torusSinCoeff u k ^ 2)) := by
    intro j
    have h0 := (hasSum_norm_sq_periodicBoxMeasure (d := d) (L := 1) zero_lt_one
      ((hdj_mem j).toLp _)).summable
    refine h0.congr fun k ↦ ?_
    obtain ⟨hc, hs⟩ := hcoeff_j j k
    rw [hc, hs]; simp; ring
  have hmem_sobolev : MemPeriodicSobolev (1 : ℝ) 1 u := by
    rw [memPeriodicSobolev_iff]
    have hsum_all := hsumm_u.add (summable_sum fun j (_ : j ∈ Finset.univ) ↦ hsumm_j j)
    refine hsum_all.congr fun k ↦ ?_
    simp only [pow_one, UnitAddTorus.periodicFreqSq_def, div_one]
    rw [← Finset.sum_mul]
    ring
  let ψ : PeriodicSobolev d (1 : ℝ) 1 := ⟨u, hmem_sobolev⟩
  refine ⟨ψ, ?_⟩
  have hcoord : ∀ j : Fin d,
      (periodicPartialDerivL2 d (1 : ℝ) j ψ : UnitAddTorus (Fin d) → ℝ) =ᵐ[boxMeas d]
        descendPeriodic (fun x ↦ (∇ g x) j) := by
    intro j
    have hEq : periodicPartialDerivL2 d (1 : ℝ) j ψ = (hdj_mem j).toLp _ := by
      refine eq_of_torusCoeff_eq_periodic zero_lt_one (fun k ↦ ?_) (fun k ↦ ?_)
      · rw [torusCosCoeff_periodicPartialDerivL2, (hcoeff_j j k).1]; simp [ψ]
      · rw [torusSinCoeff_periodicPartialDerivL2, (hcoeff_j j k).2]; simp [ψ]
    rw [hEq]; exact (hdj_mem j).coeFn_toLp
  have hall : ∀ᵐ y ∂(boxMeas d), ∀ j : Fin d,
      periodicPartialDerivL2 d (1 : ℝ) j ψ y = descendPeriodic (fun x ↦ (∇ g x) j) y :=
    ae_all_iff.mpr hcoord
  filter_upwards [periodicGradL2_apply_ae ψ, hall] with y h1 h2
  ext j
  rw [h1 j, h2 j, descendPeriodic_apply, descendPeriodic_apply]

private lemma periodize_contDiff_and_gradient {d : ℕ} {Φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hΦ_cd : ContDiff ℝ ∞ Φ) {R : ℝ} (_hR : 0 ≤ R)
    (hsupp_R : tsupport Φ ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R) :
    let Sball : ℝ → Finset (Fin d → ℤ) := fun M ↦
      Fintype.piFinset fun _ : Fin d ↦ Finset.Icc (-⌈M + R⌉ - 1) (⌈M + R⌉ + 1)
    let g : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ ∑' k : Fin d → ℤ, Φ (y + intVec k)
    (∀ (y : EuclideanSpace ℝ (Fin d)) (m : Fin d → ℤ), g (y + intVec m) = g y) ∧
    ContDiff ℝ 1 g ∧
    (∀ (M : ℝ) (y : EuclideanSpace ℝ (Fin d)), ‖y‖ < M →
      ∇ g y = ∑ k ∈ Sball M, ∇ Φ (y + intVec k)) := by
  intro Sball g
  have hvanish : ∀ (M : ℝ) (y : EuclideanSpace ℝ (Fin d)), ‖y‖ ≤ M →
      ∀ k : Fin d → ℤ, k ∉ Sball M → Φ (y + intVec k) = 0 := by
    intro M y hy k hk
    by_contra hne
    apply hk
    have hmem : y + intVec k ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R :=
      hsupp_R (subset_tsupport Φ hne)
    have hnorm : ‖y + intVec k‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using hmem
    have hk_norm : ‖intVec k‖ ≤ M + R := by
      have hsub := norm_sub_le (y + intVec k) y
      rw [add_sub_cancel_left] at hsub
      linarith
    change k ∈ Fintype.piFinset fun _ : Fin d ↦ Finset.Icc (-⌈M + R⌉ - 1) (⌈M + R⌉ + 1)
    rw [Fintype.mem_piFinset]
    intro i
    rw [Finset.mem_Icc]
    have hki : |(k i : ℝ)| ≤ M + R :=
      (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (intVec k) i).trans hk_norm
    have h1 : (k i : ℝ) ≤ (⌈M + R⌉ : ℝ) := (le_of_abs_le hki).trans (Int.le_ceil _)
    have h2 : -(⌈M + R⌉ : ℝ) ≤ (k i : ℝ) :=
      (neg_le_neg (Int.le_ceil _)).trans (neg_le_of_abs_le hki)
    have h1' : k i ≤ ⌈M + R⌉ := by exact_mod_cast h1
    have h2' : -⌈M + R⌉ ≤ k i := by exact_mod_cast h2
    omega
  have hg_eq_sum : ∀ (M : ℝ) (y : EuclideanSpace ℝ (Fin d)), ‖y‖ ≤ M →
      g y = ∑ k ∈ Sball M, Φ (y + intVec k) := fun M y hy ↦
    tsum_eq_sum fun k hk ↦ hvanish M y hy k hk
  have hg_per : ∀ (y : EuclideanSpace ℝ (Fin d)) (m : Fin d → ℤ), g (y + intVec m) = g y := by
    intro y m
    have heq : (fun k : Fin d → ℤ ↦ Φ (y + intVec m + intVec k)) =
        fun k ↦ Φ (y + intVec (m + k)) := by
      funext k; congr 1; ext i; simp [intVec, add_assoc]
    change ∑' k, Φ (y + intVec m + intVec k) = ∑' k, Φ (y + intVec k)
    rw [heq]
    exact (Equiv.addLeft m).tsum_eq (fun k ↦ Φ (y + intVec k))
  have hg_cd : ContDiff ℝ 1 g := by
    rw [contDiff_iff_contDiffAt]
    intro y
    let M := ‖y‖ + 1
    have hloc : g =ᶠ[𝓝 y] fun w ↦ ∑ k ∈ Sball M, Φ (w + intVec k) := by
      filter_upwards [Metric.ball_mem_nhds y zero_lt_one] with w hw
      have hwM : ‖w‖ ≤ M := by
        have htri : ‖w‖ ≤ ‖w - y‖ + ‖y‖ := by
          simpa using norm_add_le (w - y) y
        rw [← dist_eq_norm] at htri
        linarith [Metric.mem_ball.mp hw]
      exact hg_eq_sum M w hwM
    refine (ContDiff.contDiffAt (n := 1) ?_).congr_of_eventuallyEq hloc
    exact ContDiff.sum fun k _ ↦
      (hΦ_cd.of_le (WithTop.coe_le_coe.mpr le_top)).comp (contDiff_id.add contDiff_const)
  have hgrad_g_eq : ∀ (M : ℝ) (y : EuclideanSpace ℝ (Fin d)), ‖y‖ < M →
      ∇ g y = ∑ k ∈ Sball M, ∇ Φ (y + intVec k) := by
    intro M y hy
    have hloc : g =ᶠ[𝓝 y] fun w ↦ ∑ k ∈ Sball M, Φ (w + intVec k) := by
      have hopen : Metric.ball (0 : EuclideanSpace ℝ (Fin d)) M ∈ 𝓝 y :=
        Metric.isOpen_ball.mem_nhds (Metric.mem_ball.mpr (by simpa [dist_zero_right] using hy))
      filter_upwards [hopen] with w hw
      exact hg_eq_sum M w (by simpa [dist_zero_right] using (Metric.mem_ball.mp hw).le)
    have hterm : ∀ k ∈ Sball M,
        HasFDerivAt (fun w ↦ Φ (w + intVec k)) (fderiv ℝ Φ (y + intVec k)) y := fun k _ ↦ by
      have h1 := (hΦ_cd.differentiable (by simp) (y + intVec k)).hasFDerivAt.comp y
        ((hasFDerivAt_id y).add_const (intVec k))
      simpa [Function.comp_def] using h1
    have hfd : HasFDerivAt g (∑ k ∈ Sball M, fderiv ℝ Φ (y + intVec k)) y :=
      (HasFDerivAt.fun_sum hterm).congr_of_eventuallyEq hloc
    rw [gradient, hfd.fderiv, map_sum]
    rfl
  exact ⟨hg_per, hg_cd, hgrad_g_eq⟩

/-- **Divergence-Free Periodization Identity**: if `F ∈ L²(𝕋^d; ℝ^d)` is weakly divergence-free on
`𝕋^d` (orthogonal to all periodic gradients `∇_per ψ`), then for any bounded open `Ω ⊆ ℝ^d`, scale
`ε > 0`, shift `z ∈ ℝ^d`, and test function `φ ∈ 𝓓(Ω, ℝ)`,
`∫_Ω ⟪F(π(ε⁻¹ x + z)), ∇φ(x)⟫ dx = 0`. -/
theorem integral_pullback_inner_gradient_eq_zero_of_divFree {d : ℕ}
    (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (_hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (ε : ℝ) (hε : 0 < ε) (z : EuclideanSpace ℝ (Fin d))
    (F : Lp (EuclideanSpace ℝ (Fin d)) 2 (UnitAddTorus.periodicBoxMeasure d (1 : ℝ)))
    (hF : ∀ ψ : PeriodicSobolev d (1 : ℝ) 1,
      ∫ y, ⟪F y, UnitAddTorus.periodicGradL2 d (1 : ℝ) ψ y⟫_ℝ
        ∂(UnitAddTorus.periodicBoxMeasure d (1 : ℝ)) = 0)
    (φ : 𝓓(Ω, ℝ)) :
    ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
      ⟪F (torusProj (ε⁻¹ • x + z)), ∇ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x⟫_ℝ = 0 := by
  let Φ : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ (φ : EuclideanSpace ℝ (Fin d) → ℝ) (ε • (y - z))
  have hΦ_cd : ContDiff ℝ ∞ Φ :=
    φ.contDiff.comp (((contDiff_id.sub contDiff_const).const_smul ε))
  have hΦ_cpt : HasCompactSupport Φ := by
    let e : EuclideanSpace ℝ (Fin d) ≃ₜ EuclideanSpace ℝ (Fin d) :=
      (Homeomorph.subRight z).trans (Homeomorph.smul (Units.mk0 ε hε.ne'))
    have hcomp : Φ = (φ : EuclideanSpace ℝ (Fin d) → ℝ) ∘ e := rfl
    rw [hcomp]
    exact φ.hasCompactSupport.comp_homeomorph e
  have hΦ_grad : ∀ y, ∇ Φ y = ε • ∇ (φ : EuclideanSpace ℝ (Fin d) → ℝ) (ε • (y - z)) := fun y ↦ by
    have h1 : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin d) ↦ ε • (w - z))
        (ε • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))) y :=
      ((hasFDerivAt_id (𝕜 := ℝ) y).sub_const z).const_smul ε
    have h2 : HasFDerivAt Φ
        ((fderiv ℝ (φ : EuclideanSpace ℝ (Fin d) → ℝ) (ε • (y - z))).comp
          (ε • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)))) y :=
      (φ.contDiff.differentiable (by simp) (ε • (y - z))).hasFDerivAt.comp y h1
    rw [gradient, h2.fderiv]
    apply (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).injective
    ext v
    simp only [LinearIsometryEquiv.apply_symm_apply, ContinuousLinearMap.comp_apply,
      smul_apply, ContinuousLinearMap.id_apply, map_smul,
      InnerProductSpace.toDual_apply_apply, inner_gradient_left]
  obtain ⟨R₀, hR₀⟩ := hΦ_cpt.isBounded.subset_ball (0 : EuclideanSpace ℝ (Fin d))
  let R := max R₀ 0 + 1
  have hR : 0 ≤ R := by positivity
  have hsupp_R : tsupport Φ ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R :=
    hR₀.trans (Metric.ball_subset_ball (by linarith [le_max_left R₀ 0]))
  let Sball : ℝ → Finset (Fin d → ℤ) := fun M ↦
    Fintype.piFinset fun _ : Fin d ↦ Finset.Icc (-⌈M + R⌉ - 1) (⌈M + R⌉ + 1)
  let g : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ ∑' k : Fin d → ℤ, Φ (y + intVec k)
  obtain ⟨hg_per, hg_cd, hgrad_g_eq⟩ := periodize_contDiff_and_gradient hΦ_cd hR hsupp_R
  obtain ⟨ψ, hψ_grad⟩ := exists_periodicSobolev_of_contDiff_periodic hg_per hg_cd
  have hzero : ∫ y, ⟪F y, descendPeriodic (∇ g) y⟫_ℝ ∂(boxMeas d) = 0 := by
    rw [← hF ψ]
    refine integral_congr_ae ?_
    filter_upwards [hψ_grad] with y hy
    rw [hy]
  let M₀ : ℝ := Real.sqrt (d : ℝ) + 1
  have hcube_lt : ∀ y ∈ unitCube d, ‖y‖ < M₀ := fun y hy ↦ by
    have hsq : ‖y‖ ^ 2 ≤ (d : ℝ) := by
      rw [EuclideanSpace.norm_sq_eq]
      calc ∑ i : Fin d, ‖y i‖ ^ 2
          ≤ ∑ _i : Fin d, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ by
            rw [Real.norm_eq_abs, abs_of_pos (hy i).1]
            nlinarith [(hy i).1, (hy i).2]
        _ = (d : ℝ) := by simp
    have hle : ‖y‖ ≤ Real.sqrt (d : ℝ) := by
      rw [← Real.sqrt_sq (norm_nonneg y)]
      exact Real.sqrt_le_sqrt hsq
    linarith
  have hgrad_per : ∀ (y : EuclideanSpace ℝ (Fin d)) (m : Fin d → ℤ),
      ∇ g (y + intVec m) = ∇ g y := by
    intro y m
    have hfd : HasFDerivAt (fun w ↦ g (w + intVec m)) (fderiv ℝ g (y + intVec m)) y := by
      have h1 := (hg_cd.differentiable one_ne_zero (y + intVec m)).hasFDerivAt.comp y
        ((hasFDerivAt_id y).add_const (intVec m))
      simpa [Function.comp_def] using h1
    rw [show (fun w ↦ g (w + intVec m)) = g from funext fun w ↦ hg_per w m] at hfd
    simp only [gradient, hfd.fderiv.symm]
  rw [integral_periodicBoxMeasure_one_eq_unitCube] at hzero
  simp_rw [descendPeriodic_torusProj hgrad_per] at hzero
  have hzero2 : ∫ y in unitCube d, ∑ k ∈ Sball M₀, ⟪F (torusProj y), ∇ Φ (y + intVec k)⟫_ℝ = 0 := by
    rw [← hzero]
    refine setIntegral_congr_fun (measurableSet_unitCube d) fun y hy ↦ ?_
    rw [hgrad_g_eq M₀ y (hcube_lt y hy), inner_sum]
  have hF_mem : ∀ k ∈ Sball M₀,
      IntegrableOn (fun y ↦ ⟪F (torusProj y), ∇ Φ (y + intVec k)⟫_ℝ) (unitCube d) := by
    intro k _
    let U : Opens (EuclideanSpace ℝ (Fin d)) := ⟨Metric.ball 0 M₀, Metric.isOpen_ball⟩
    have hU : (unitCube d) ⊆ (U : Set (EuclideanSpace ℝ (Fin d))) := fun y hy ↦
      Metric.mem_ball.mpr (by simpa [dist_zero_right] using hcube_lt y hy)
    have hF_pull : MemLp (fun y ↦ F (torusProj y)) 2 (volume.restrict (unitCube d)) := by
      have hm := memLp_pullback_restrict U Metric.isBounded_ball 1 zero_lt_one 0 F
      simpa using hm.mono_measure (Measure.restrict_mono hU le_rfl)
    have hΦ_cont : Continuous (fun y ↦ ∇ Φ (y + intVec k)) :=
      ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.continuous.comp
        ((hΦ_cd.continuous_fderiv (by simp)).comp (continuous_id.add continuous_const)))
    let : IsFiniteMeasure (volume.restrict (unitCube d)) :=
      isFiniteMeasure_restrict.mpr ((Metric.isBounded_ball.subset hU).measure_lt_top.ne)
    have hΦ_mem : MemLp (fun y ↦ ∇ Φ (y + intVec k)) 2 (volume.restrict (unitCube d)) :=
      memLp_of_continuous_compact hΦ_cont (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) M₀)
        ((ae_restrict_mem (measurableSet_unitCube d)).mono fun y hy ↦
          Metric.ball_subset_closedBall (hU hy))
    exact memLp_integrable_inner hF_pull hΦ_mem
  rw [integral_finsetSum _ hF_mem] at hzero2
  have hshift_k : ∀ k ∈ Sball M₀,
      ∫ y in unitCube d, ⟪F (torusProj y), ∇ Φ (y + intVec k)⟫_ℝ =
        ∫ w in scaledCube 1 0 k, ⟪F (torusProj w), ∇ Φ w⟫_ℝ := by
    intro k _
    rw [scaledCube_eq_preimage 1 zero_lt_one 0 k]
    have hmp : MeasurePreserving (affineShiftMap 1 zero_lt_one 0 k) volume volume := by
      have := map_affineShiftMap_volume (d := d) 1 zero_lt_one 0 k
      simp only [one_pow, inv_one, ENNReal.ofReal_one, one_smul] at this
      exact ⟨(affineShiftMap 1 zero_lt_one 0 k).measurable, this⟩
    have hpre : affineShiftMap 1 zero_lt_one 0 k ⁻¹'
        ((affineShiftMap 1 zero_lt_one 0 k).symm ⁻¹' unitCube d) = unitCube d := by
      ext y; simp
    rw [← hmp.setIntegral_preimage_emb (affineShiftMap 1 zero_lt_one 0 k).measurableEmbedding
      (fun w ↦ ⟪F (torusProj w), ∇ Φ w⟫_ℝ) _, hpre]
    refine setIntegral_congr_fun (measurableSet_unitCube d) fun y _ ↦ ?_
    have harg : affineShiftMap 1 zero_lt_one 0 k y = y + intVec k := by
      simp [affineShiftMap_apply]
    rw [harg, torusProj_add_intVec]
  rw [Finset.sum_congr rfl hshift_k] at hzero2
  have hint_sc : ∀ k ∈ Sball M₀,
      IntegrableOn (fun w ↦ ⟪F (torusProj w), ∇ Φ w⟫_ℝ) (scaledCube 1 0 k) := by
    intro k _
    have hcont_Φ : Continuous (∇ Φ) :=
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.continuous.comp
        (hΦ_cd.continuous_fderiv (by simp))
    have hsc_sub : scaledCube 1 0 k ⊆
        Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (M₀ + ‖intVec k‖) := by
      rintro w ⟨y, hy, rfl⟩
      simp only [one_smul, sub_zero, Metric.mem_ball, dist_zero_right]
      exact (norm_add_le y (intVec k)).trans_lt (by linarith [hcube_lt y hy])
    let U : Opens (EuclideanSpace ℝ (Fin d)) :=
      ⟨Metric.ball 0 (M₀ + ‖intVec k‖), Metric.isOpen_ball⟩
    have hF_mem' : MemLp (fun w ↦ F (torusProj w)) 2
        (volume.restrict (scaledCube 1 0 k)) := by
      have hm := memLp_pullback_restrict U Metric.isBounded_ball 1 zero_lt_one 0 F
      simpa using hm.mono_measure (Measure.restrict_mono hsc_sub le_rfl)
    let : IsFiniteMeasure (volume.restrict (scaledCube 1 0 k)) :=
      isFiniteMeasure_restrict.mpr ((Metric.isBounded_ball.subset hsc_sub).measure_lt_top.ne)
    have hΦ_mem' : MemLp (∇ Φ) 2 (volume.restrict (scaledCube 1 0 k)) :=
      memLp_of_continuous_compact hcont_Φ
        (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) (M₀ + ‖intVec k‖))
        ((ae_restrict_mem (measurableSet_scaledCube 1 zero_lt_one 0 k)).mono fun w hw ↦
          Metric.ball_subset_closedBall (hsc_sub hw))
    exact memLp_integrable_inner hF_mem' hΦ_mem'
  rw [← integral_biUnion_finset (Sball M₀)
    (fun k _ ↦ measurableSet_scaledCube 1 zero_lt_one 0 k)
    (fun k₁ _ k₂ _ hne ↦ scaledCube_pairwiseDisjoint 1 zero_lt_one 0 hne) hint_sc] at hzero2
  have hcov : tsupport Φ ⊆ ⋃ k ∈ Sball M₀, scaledCube 1 0 k := by
    intro w hw
    have hwR : ‖w‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using hsupp_R hw
    let k : Fin d → ℤ := fun i ↦ ⌈w i⌉ - 1
    have hmem : w ∈ scaledCube 1 0 k := by
      simpa [k] using mem_scaledCube_ceil 1 zero_lt_one 0 w
    refine Set.mem_iUnion₂.mpr ⟨k, ?_, hmem⟩
    dsimp only [Sball]
    rw [Fintype.mem_piFinset]
    intro i
    rw [Finset.mem_Icc]
    have hwi : |w i| ≤ R := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le w i).trans hwR.le
    have h1 : (k i : ℝ) < R := by
      simp only [k, Int.cast_sub, Int.cast_one]
      linarith [Int.ceil_lt_add_one (w i), le_of_abs_le hwi]
    have h2 : -R - 1 ≤ (k i : ℝ) := by
      simp only [k, Int.cast_sub, Int.cast_one]
      linarith [neg_le_of_abs_le hwi, Int.le_ceil (w i)]
    have hM₀_ge : (1 : ℝ) ≤ M₀ := by linarith [Real.sqrt_nonneg (d : ℝ)]
    have h1' : k i ≤ ⌈M₀ + R⌉ + 1 := by
      have : (k i : ℝ) ≤ (⌈M₀ + R⌉ : ℝ) + 1 :=
        h1.le.trans ((by linarith : R ≤ M₀ + R).trans ((Int.le_ceil _).trans (by linarith)))
      exact_mod_cast this
    have h2' : -⌈M₀ + R⌉ - 1 ≤ k i := by
      have : -(⌈M₀ + R⌉ : ℝ) - 1 ≤ (k i : ℝ) := by
        linarith [Int.le_ceil (M₀ + R)]
      exact_mod_cast this
    exact ⟨h2', h1'⟩
  let Ucov : Set (EuclideanSpace ℝ (Fin d)) := ⋃ k ∈ Sball M₀, scaledCube 1 0 k
  have hUcov_meas : MeasurableSet Ucov :=
    Finset.measurableSet_biUnion _ fun k _ ↦ measurableSet_scaledCube 1 zero_lt_one 0 k
  have hzero_all : ∫ w, ⟪F (torusProj w), ∇ Φ w⟫_ℝ = 0 := by
    rw [← integral_indicator hUcov_meas] at hzero2
    rw [← setIntegral_univ, ← integral_indicator MeasurableSet.univ, ← hzero2]
    refine integral_congr_ae (Eventually.of_forall fun w ↦ ?_)
    by_cases hw : w ∈ Ucov
    · simp [hw]
    · simp only [Set.indicator_of_mem (Set.mem_univ w), Set.indicator_of_notMem hw]
      have hnot : w ∉ tsupport Φ := fun h ↦ hw (hcov h)
      have h0 : Φ =ᶠ[𝓝 w] 0 := notMem_tsupport_iff_eventuallyEq.mp hnot
      have hg0 : ∇ Φ w = 0 := by
        simp [gradient, h0.fderiv_eq]
      rw [hg0, inner_zero_right]
  let e := affineShiftMap ε hε z 0
  have he_apply : ∀ w, e w = ε • (w - z) := fun w ↦ by
    simp only [e, affineShiftMap_apply, intVec]
    congr 1; ext i; simp
  have hcov_int :
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
          ⟪F (torusProj (ε⁻¹ • x + z)), ∇ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x⟫_ℝ =
        ∫ x, ⟪F (torusProj (ε⁻¹ • x + z)), ∇ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x⟫_ℝ := by
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_
    have hnot : x ∉ tsupport (φ : EuclideanSpace ℝ (Fin d) → ℝ) := fun h ↦ hx (φ.tsupport_subset h)
    have h0 : (φ : EuclideanSpace ℝ (Fin d) → ℝ) =ᶠ[𝓝 x] 0 :=
      notMem_tsupport_iff_eventuallyEq.mp hnot
    have hg0 : ∇ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x = 0 := by
      simp [gradient, h0.fderiv_eq]
    rw [hg0, inner_zero_right]
  rw [hcov_int]
  have hmap := e.measurableEmbedding.integral_map
    (μ := (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (g := fun x ↦ ⟪F (torusProj (ε⁻¹ • x + z)), ∇ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x⟫_ℝ)
  rw [map_affineShiftMap_volume ε hε z 0, integral_smul_measure,
    ENNReal.toReal_ofReal (inv_nonneg.mpr (pow_nonneg hε.le d))] at hmap
  have hfun : (fun w ↦ ⟪F (torusProj (ε⁻¹ • e w + z)),
        ∇ (φ : EuclideanSpace ℝ (Fin d) → ℝ) (e w)⟫_ℝ) =
      fun w ↦ ε⁻¹ * ⟪F (torusProj w), ∇ Φ w⟫_ℝ := by
    funext w
    rw [he_apply, smul_smul, inv_mul_cancel₀ hε.ne', one_smul, sub_add_cancel, hΦ_grad w,
      real_inner_smul_right, ← mul_assoc, inv_mul_cancel₀ hε.ne', one_mul]
  rw [hfun, integral_const_mul, hzero_all, mul_zero] at hmap
  have hne : (ε ^ d)⁻¹ ≠ 0 := inv_ne_zero (pow_pos hε d).ne'
  exact (smul_eq_zero.mp hmap).resolve_left hne

end Periodization

/-! ### 2. Periodic Cell Correctors and Homogenized Matrix -/

section CellCorrector

private lemma inner_toEuclideanLin_eq_dot {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ)
    (ξ η : EuclideanSpace ℝ (Fin d)) :
    ⟪Matrix.toEuclideanLin M ξ, η⟫_ℝ = η.ofLp ⬝ᵥ (M *ᵥ ξ.ofLp) := by
  rw [PiLp.inner_apply, dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change η.ofLp i * (M *ᵥ ξ.ofLp) i = _
  rfl

private lemma matrixBilinearForm_eq_inner {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ)
    (η ξ : EuclideanSpace ℝ (Fin d)) :
    TauCeti.PDE.matrixBilinearForm M η ξ = ⟪Matrix.toEuclideanLin M ξ, η⟫_ℝ := by
  rw [TauCeti.PDE.matrixBilinearForm_apply, inner_toEuclideanLin_eq_dot]

private lemma integral_norm_sq_torus {d : ℕ}
    (F : Lp (EuclideanSpace ℝ (Fin d)) 2 (boxMeas d)) :
    (∫ y, ‖F y‖ ^ 2 ∂(boxMeas d)) = ‖F‖ ^ 2 := by
  have h := L2.inner_def (𝕜 := ℝ) F F
  rw [real_inner_self_eq_norm_sq] at h
  exact (integral_congr_ae (Eventually.of_forall fun _ ↦ by simp)).trans h.symm

private lemma integrable_torus_flux {d : ℕ}
    {A : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hA_per : ∀ (x : EuclideanSpace ℝ (Fin d)) (k : Fin d → ℤ), A (x + intVec k) = A x)
    (hA_cont : Continuous A) {lam Lam : ℝ}
    (hEll : TauCeti.PDE.UniformlyEllipticOn Set.univ A lam Lam)
    {f g : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hf : MemLp f 2 (boxMeas d)) (hg : MemLp g 2 (boxMeas d)) :
    Integrable (fun y ↦ ⟪Matrix.toEuclideanLin (descendPeriodic A y) (f y), g y⟫_ℝ)
      (boxMeas d) := by
  have hAc : Continuous (descendPeriodic A) := continuous_descendPeriodic hA_per hA_cont
  have haesm : AEStronglyMeasurable
      (fun y ↦ ⟪Matrix.toEuclideanLin (descendPeriodic A y) (f y), g y⟫_ℝ) (boxMeas d) := by
    have hfun : (fun y ↦ ⟪Matrix.toEuclideanLin (descendPeriodic A y) (f y), g y⟫_ℝ) =
        fun y ↦ ∑ i : Fin d, ∑ j : Fin d, descendPeriodic A y i j * f y j * g y i := by
      funext y
      rw [inner_toEuclideanLin_eq_dot, dotProduct]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hfun]
    refine Finset.aestronglyMeasurable_fun_sum _ fun i _ ↦
      Finset.aestronglyMeasurable_fun_sum _ fun j _ ↦ ?_
    have hAij : Continuous fun y ↦ descendPeriodic A y i j :=
      ((continuous_apply j).comp ((continuous_apply i).comp hAc))
    exact (hAij.aestronglyMeasurable.mul
      ((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp_aestronglyMeasurable
        hf.aestronglyMeasurable)).mul
      ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_aestronglyMeasurable
        hg.aestronglyMeasurable)
  refine ((hf.norm.integrable_sq.add hg.norm.integrable_sq).const_mul (Lam / 2)).mono' haesm
    (Eventually.of_forall fun y ↦ ?_)
  rw [Real.norm_eq_abs, inner_toEuclideanLin_eq_dot, descendPeriodic_apply]
  have hub := hEll.upper_bound (Set.mem_univ (WithLp.toLp 2 fun i ↦ Quotient.out (y i))) (g y) (f y)
  have hLam : 0 ≤ Lam := hEll.upper_nonneg
  calc |(g y).ofLp ⬝ᵥ (A (WithLp.toLp 2 fun i ↦ Quotient.out (y i)) *ᵥ (f y).ofLp)|
      ≤ Lam * ‖g y‖ * ‖f y‖ := hub
    _ = (Lam / 2) * (2 * ‖f y‖ * ‖g y‖) := by ring
    _ ≤ (Lam / 2) * (‖f y‖ ^ 2 + ‖g y‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (two_mul_le_add_sq ‖f y‖ ‖g y‖) (div_nonneg hLam zero_le_two)

private lemma abs_integral_torus_flux_le {d : ℕ}
    {A : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hA_per : ∀ (x : EuclideanSpace ℝ (Fin d)) (k : Fin d → ℤ), A (x + intVec k) = A x)
    (hA_cont : Continuous A) {lam Lam : ℝ}
    (hEll : TauCeti.PDE.UniformlyEllipticOn Set.univ A lam Lam)
    (F G : Lp (EuclideanSpace ℝ (Fin d)) 2 (boxMeas d)) :
    |∫ y, ⟪Matrix.toEuclideanLin (descendPeriodic A y) (F y), G y⟫_ℝ ∂(boxMeas d)| ≤
      Lam * ‖F‖ * ‖G‖ := by
  have hint := integrable_torus_flux hA_per hA_cont hEll (Lp.memLp F) (Lp.memLp G)
  have h1 : |∫ y, ⟪Matrix.toEuclideanLin (descendPeriodic A y) (F y), G y⟫_ℝ ∂(boxMeas d)| ≤
      ∫ y, Lam * (‖F y‖ * ‖G y‖) ∂(boxMeas d) := by
    refine abs_integral_le_integral_abs.trans (integral_mono hint.abs
      (((Lp.memLp F).norm.integrable_mul (Lp.memLp G).norm).const_mul Lam) fun y ↦ ?_)
    rw [inner_toEuclideanLin_eq_dot, descendPeriodic_apply]
    have hub := hEll.upper_bound (Set.mem_univ (WithLp.toLp 2 fun i ↦ Quotient.out (y i)))
      (G y) (F y)
    calc |(G y).ofLp ⬝ᵥ (A (WithLp.toLp 2 fun i ↦ Quotient.out (y i)) *ᵥ (F y).ofLp)|
        ≤ Lam * ‖G y‖ * ‖F y‖ := hub
      _ = Lam * (‖F y‖ * ‖G y‖) := by ring
  rw [integral_const_mul] at h1
  have hcs : ∫ y, ‖F y‖ * ‖G y‖ ∂(boxMeas d) ≤ ‖F‖ * ‖G‖ := by
    have hinner : ⟪(Lp.memLp F).norm.toLp (fun y ↦ ‖F y‖),
        (Lp.memLp G).norm.toLp (fun y ↦ ‖G y‖)⟫_ℝ = ∫ y, ‖F y‖ * ‖G y‖ ∂(boxMeas d) := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [(Lp.memLp F).norm.coeFn_toLp, (Lp.memLp G).norm.coeFn_toLp] with y hF hG
      rw [hF, hG]; simp [RCLike.inner_apply, mul_comm]
    rw [← hinner]
    calc ⟪(Lp.memLp F).norm.toLp _, (Lp.memLp G).norm.toLp _⟫_ℝ
        ≤ |⟪(Lp.memLp F).norm.toLp _, (Lp.memLp G).norm.toLp _⟫_ℝ| := le_abs_self _
      _ ≤ ‖(Lp.memLp F).norm.toLp (fun y ↦ ‖F y‖)‖ * ‖(Lp.memLp G).norm.toLp (fun y ↦ ‖G y‖)‖ :=
          abs_real_inner_le_norm _ _
      _ = ‖F‖ * ‖G‖ := by
          have hnorm : ∀ H : Lp (EuclideanSpace ℝ (Fin d)) 2 (boxMeas d),
              ‖(Lp.memLp H).norm.toLp (fun y ↦ ‖H y‖)‖ = ‖H‖ := fun H ↦ by
            have hsq : ‖(Lp.memLp H).norm.toLp (fun y ↦ ‖H y‖)‖ ^ 2 = ‖H‖ ^ 2 := by
              rw [← real_inner_self_eq_norm_sq, L2.inner_def,
                ← real_inner_self_eq_norm_sq, L2.inner_def]
              exact integral_congr_ae ((Lp.memLp H).norm.coeFn_toLp.mono fun y hy ↦ by
                dsimp only
                rw [hy, RCLike.inner_apply, conj_trivial, ← sq, real_inner_self_eq_norm_sq])
            exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
          rw [hnorm F, hnorm G]
  exact h1.trans
    ((mul_le_mul_of_nonneg_left hcs hEll.upper_nonneg).trans_eq (mul_assoc _ _ _).symm)

private def cellBilin {d : ℕ}
    {A : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hA_per : ∀ (x : EuclideanSpace ℝ (Fin d)) (k : Fin d → ℤ), A (x + intVec k) = A x)
    (hA_cont : Continuous A) {lam Lam : ℝ}
    (hEll : TauCeti.PDE.UniformlyEllipticOn Set.univ A lam Lam) :
    ZMSub d →L[ℝ] ZMSub d →L[ℝ] ℝ :=
  LinearMap.mkContinuous₂
    { toFun := fun u ↦
        { toFun := fun v ↦
            ∫ y, ⟪Matrix.toEuclideanLin (descendPeriodic A y) (pGrad d u.1 y),
              pGrad d v.1 y⟫_ℝ ∂(boxMeas d)
          map_add' := fun v₁ v₂ ↦ by
            have hadd := Lp.coeFn_add (pGrad d v₁.1) (pGrad d v₂.1)
            rw [show pGrad d (v₁ + v₂).1 = pGrad d v₁.1 + pGrad d v₂.1 from
              map_add (pGrad d) v₁.1 v₂.1]
            exact (integral_congr_ae (hadd.mono fun y hy ↦ by
              rw [hy, Pi.add_apply, inner_add_right])).trans
              (integral_add (integrable_torus_flux hA_per hA_cont hEll (Lp.memLp _) (Lp.memLp _))
                (integrable_torus_flux hA_per hA_cont hEll (Lp.memLp _) (Lp.memLp _)))
          map_smul' := fun c v ↦ by
            rw [RingHom.id_apply, smul_eq_mul,
              show pGrad d (c • v).1 = c • pGrad d v.1 from map_smul (pGrad d) c v.1]
            exact (integral_congr_ae ((Lp.coeFn_smul c (pGrad d v.1)).mono fun y hy ↦ by
              rw [hy, Pi.smul_apply, real_inner_smul_right])).trans (integral_const_mul c _) }
      map_add' := fun u₁ u₂ ↦ LinearMap.ext fun v ↦ by
        change ∫ y, ⟪Matrix.toEuclideanLin (descendPeriodic A y) (pGrad d (u₁ + u₂).1 y),
            pGrad d v.1 y⟫_ℝ ∂(boxMeas d) = _
        rw [show pGrad d (u₁ + u₂).1 = pGrad d u₁.1 + pGrad d u₂.1 from
          map_add (pGrad d) u₁.1 u₂.1]
        exact (integral_congr_ae ((Lp.coeFn_add (pGrad d u₁.1) (pGrad d u₂.1)).mono fun y hy ↦ by
          rw [hy, Pi.add_apply, map_add, inner_add_left])).trans
          (integral_add (integrable_torus_flux hA_per hA_cont hEll (Lp.memLp _) (Lp.memLp _))
            (integrable_torus_flux hA_per hA_cont hEll (Lp.memLp _) (Lp.memLp _)))
      map_smul' := fun c u ↦ LinearMap.ext fun v ↦ by
        change ∫ y, ⟪Matrix.toEuclideanLin (descendPeriodic A y) (pGrad d (c • u).1 y),
            pGrad d v.1 y⟫_ℝ ∂(boxMeas d) =
          c * ∫ y, ⟪Matrix.toEuclideanLin (descendPeriodic A y) (pGrad d u.1 y),
            pGrad d v.1 y⟫_ℝ ∂(boxMeas d)
        rw [show pGrad d (c • u).1 = c • pGrad d u.1 from map_smul (pGrad d) c u.1]
        exact (integral_congr_ae ((Lp.coeFn_smul c (pGrad d u.1)).mono fun y hy ↦ by
          rw [hy, Pi.smul_apply, map_smul, real_inner_smul_left])).trans (integral_const_mul c _) }
    Lam fun u v ↦ by
      rw [Real.norm_eq_abs]
      exact (abs_integral_torus_flux_le hA_per hA_cont hEll (pGrad d u.1) (pGrad d v.1)).trans
        (mul_le_mul (mul_le_mul_of_nonneg_left (norm_periodicGradL2_le u.1) hEll.upper_nonneg)
          (norm_periodicGradL2_le v.1) (norm_nonneg _)
          (mul_nonneg hEll.upper_nonneg (norm_nonneg _)))

private lemma isCoercive_cellBilin {d : ℕ}
    {A : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hA_per : ∀ (x : EuclideanSpace ℝ (Fin d)) (k : Fin d → ℤ), A (x + intVec k) = A x)
    (hA_cont : Continuous A) {lam Lam : ℝ}
    (hEll : TauCeti.PDE.UniformlyEllipticOn Set.univ A lam Lam) :
    IsCoercive (cellBilin hA_per hA_cont hEll) := by
  have hpi_pos : 0 < (2 * Real.pi) ^ 2 :=
    sq_pos_of_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero)
  refine ⟨lam / (1 + 1 / (2 * Real.pi) ^ 2), div_pos hEll.pos (by positivity), fun u ↦ ?_⟩
  have hpoinc := UnitAddTorus.periodicPoincare_zeroMeanSubspace (d := d) (L := 1) u
  rw [div_one, ← Submodule.norm_coe, UnitAddTorus.coe_periodicZeroMeanToL2] at hpoinc
  have hL2_le : ‖PeriodicSobolev.toL2 u.1‖ ^ 2 ≤ (1 / (2 * Real.pi) ^ 2) * ‖pGrad d u.1‖ ^ 2 := by
    rwa [one_div, le_inv_mul_iff₀ hpi_pos]
  have hu_norm : ‖u‖ ^ 2 ≤ (1 + 1 / (2 * Real.pi) ^ 2) * ‖pGrad d u.1‖ ^ 2 := by
    change ‖u.1‖ ^ 2 ≤ _
    rw [norm_sq_one_eq_L2_add_norm_sq_periodicGradL2]
    linarith
  have hgrad_le : lam * ‖pGrad d u.1‖ ^ 2 ≤ cellBilin hA_per hA_cont hEll u u := by
    change lam * ‖pGrad d u.1‖ ^ 2 ≤ ∫ y, ⟪Matrix.toEuclideanLin (descendPeriodic A y)
      (pGrad d u.1 y), pGrad d u.1 y⟫_ℝ ∂(boxMeas d)
    rw [← integral_norm_sq_torus (pGrad d u.1), ← integral_const_mul]
    refine integral_mono (((Lp.memLp (pGrad d u.1)).norm.integrable_sq).const_mul lam)
      (integrable_torus_flux hA_per hA_cont hEll (Lp.memLp _) (Lp.memLp _)) fun y ↦ ?_
    rw [inner_toEuclideanLin_eq_dot, descendPeriodic_apply, ← Matrix.toQuadraticForm'_apply]
    exact hEll.lower_bound (Set.mem_univ _) (pGrad d u.1 y)
  rw [show lam / (1 + 1 / (2 * Real.pi) ^ 2) * ‖u‖ * ‖u‖ =
      (lam * ‖u‖ ^ 2) / (1 + 1 / (2 * Real.pi) ^ 2) by ring, div_le_iff₀ (by positivity)]
  calc lam * ‖u‖ ^ 2
      ≤ lam * ((1 + 1 / (2 * Real.pi) ^ 2) * ‖pGrad d u.1‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hu_norm hEll.pos.le
    _ = (lam * ‖pGrad d u.1‖ ^ 2) * (1 + 1 / (2 * Real.pi) ^ 2) := by ring
    _ ≤ cellBilin hA_per hA_cont hEll u u * (1 + 1 / (2 * Real.pi) ^ 2) :=
        mul_le_mul_of_nonneg_right hgrad_le (by positivity)

private def cellForcing {d : ℕ}
    {A : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hA_per : ∀ (x : EuclideanSpace ℝ (Fin d)) (k : Fin d → ℤ), A (x + intVec k) = A x)
    (hA_cont : Continuous A) {lam Lam : ℝ}
    (hEll : TauCeti.PDE.UniformlyEllipticOn Set.univ A lam Lam)
    (ξ : EuclideanSpace ℝ (Fin d)) : StrongDual ℝ (ZMSub d) :=
  LinearMap.mkContinuous
    { toFun := fun v ↦
        -∫ y, ⟪Matrix.toEuclideanLin (descendPeriodic A y) ξ, pGrad d v.1 y⟫_ℝ ∂(boxMeas d)
      map_add' := fun v₁ v₂ ↦ by
        rw [show pGrad d (v₁ + v₂).1 = pGrad d v₁.1 + pGrad d v₂.1 from
          map_add (pGrad d) v₁.1 v₂.1]
        have h : ∫ y, ⟪Matrix.toEuclideanLin (descendPeriodic A y) ξ,
              (pGrad d v₁.1 + pGrad d v₂.1) y⟫_ℝ ∂(boxMeas d) =
            ∫ y, ⟪Matrix.toEuclideanLin (descendPeriodic A y) ξ, pGrad d v₁.1 y⟫_ℝ ∂(boxMeas d) +
            ∫ y, ⟪Matrix.toEuclideanLin (descendPeriodic A y) ξ, pGrad d v₂.1 y⟫_ℝ ∂(boxMeas d) :=
          (integral_congr_ae ((Lp.coeFn_add (pGrad d v₁.1) (pGrad d v₂.1)).mono
            fun y hy ↦ by rw [hy, Pi.add_apply, inner_add_right])).trans
            (integral_add (integrable_torus_flux hA_per hA_cont hEll (memLp_const ξ) (Lp.memLp _))
              (integrable_torus_flux hA_per hA_cont hEll (memLp_const ξ) (Lp.memLp _)))
        rw [h]; ring
      map_smul' := fun c v ↦ by
        rw [RingHom.id_apply, smul_eq_mul,
          show pGrad d (c • v).1 = c • pGrad d v.1 from map_smul (pGrad d) c v.1]
        have h : ∫ y, ⟪Matrix.toEuclideanLin (descendPeriodic A y) ξ,
              (c • pGrad d v.1) y⟫_ℝ ∂(boxMeas d) =
            c * ∫ y, ⟪Matrix.toEuclideanLin (descendPeriodic A y) ξ,
              pGrad d v.1 y⟫_ℝ ∂(boxMeas d) :=
          (integral_congr_ae ((Lp.coeFn_smul c (pGrad d v.1)).mono fun y hy ↦ by
            rw [hy, Pi.smul_apply, real_inner_smul_right])).trans
            (integral_const_mul c _)
        rw [h]; ring }
    (Lam * ‖ξ‖) fun v ↦ by
      change ‖-∫ y, ⟪Matrix.toEuclideanLin (descendPeriodic A y) ξ,
          pGrad d v.1 y⟫_ℝ ∂(boxMeas d)‖ ≤ Lam * ‖ξ‖ * ‖v‖
      rw [Real.norm_eq_abs, abs_neg]
      let cLp : Lp (EuclideanSpace ℝ (Fin d)) 2 (boxMeas d) :=
        (memLp_const (p := 2) (μ := boxMeas d) ξ).toLp (fun _ ↦ ξ)
      have hcLp_norm : ‖cLp‖ = ‖ξ‖ := by
        have hsq : ‖cLp‖ ^ 2 = ‖ξ‖ ^ 2 := by
          have h1 : ∫ y, ‖cLp y‖ ^ 2 ∂(boxMeas d) = ∫ _y, ‖ξ‖ ^ 2 ∂(boxMeas d) :=
            integral_congr_ae ((memLp_const (p := 2) (μ := boxMeas d) ξ).coeFn_toLp.mono
              fun _ hy ↦ by dsimp only; rw [hy])
          rw [← integral_norm_sq_torus cLp, h1, integral_const,
            periodicBoxMeasure_real_univ d zero_le_one, one_pow, one_smul]
        exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
      have heq : ∫ y, ⟪Matrix.toEuclideanLin (descendPeriodic A y) ξ,
            pGrad d v.1 y⟫_ℝ ∂(boxMeas d) =
          ∫ y, ⟪Matrix.toEuclideanLin (descendPeriodic A y) (cLp y),
            pGrad d v.1 y⟫_ℝ ∂(boxMeas d) :=
        integral_congr_ae ((memLp_const (p := 2) (μ := boxMeas d) ξ).coeFn_toLp.mono fun y hy ↦ by
          dsimp only; rw [hy])
      rw [heq]
      calc |∫ y, ⟪Matrix.toEuclideanLin (descendPeriodic A y) (cLp y),
              pGrad d v.1 y⟫_ℝ ∂(boxMeas d)|
          ≤ Lam * ‖cLp‖ * ‖pGrad d v.1‖ :=
            abs_integral_torus_flux_le hA_per hA_cont hEll cLp (pGrad d v.1)
        _ ≤ Lam * ‖ξ‖ * ‖v‖ := by
            rw [hcLp_norm]
            exact mul_le_mul_of_nonneg_left (norm_periodicGradL2_le v.1)
              (mul_nonneg hEll.upper_nonneg (norm_nonneg ξ))

/-- The `j`-th periodic cell corrector `χ_j ∈ H¹_per,0(𝕋^d)` solving
`-div_y (A(y) (e_j + ∇_y χ_j)) = 0` on `𝕋^d`. -/
def cellCorrector {d : ℕ}
    {A : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hA_per : ∀ (x : EuclideanSpace ℝ (Fin d)) (k : Fin d → ℤ),
      A (x + WithLp.toLp 2 fun i ↦ (k i : ℝ)) = A x)
    (hA_cont : Continuous A) {lam Lam : ℝ}
    (hEll : TauCeti.PDE.UniformlyEllipticOn Set.univ A lam Lam)
    (j : Fin d) : UnitAddTorus.periodicZeroMeanSubspace d (1 : ℝ) 1 :=
  (isCoercive_cellBilin hA_per hA_cont hEll).solutionOfFunctional
    (cellForcing hA_per hA_cont hEll (EuclideanSpace.single j 1))

/-- The periodic cell corrector flux `F_j = A (e_j + ∇_per χ_j)` is weakly divergence-free against
EVERY `ψ ∈ PeriodicSobolev d 1 1` (not just zero-mean `ψ`). -/
theorem cellCorrector_integral_eq_zero {d : ℕ}
    {A : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hA_per : ∀ (x : EuclideanSpace ℝ (Fin d)) (k : Fin d → ℤ),
      A (x + WithLp.toLp 2 fun i ↦ (k i : ℝ)) = A x)
    (hA_cont : Continuous A) {lam Lam : ℝ}
    (hEll : TauCeti.PDE.UniformlyEllipticOn Set.univ A lam Lam)
    (j : Fin d) (ψ : PeriodicSobolev d (1 : ℝ) 1) :
    ∫ y, ⟪Matrix.toEuclideanLin (descendPeriodic A y)
        (EuclideanSpace.single j (1 : ℝ) +
          UnitAddTorus.periodicGradL2 d (1 : ℝ) (cellCorrector hA_per hA_cont hEll j).1 y),
      UnitAddTorus.periodicGradL2 d (1 : ℝ) ψ y⟫_ℝ
      ∂(UnitAddTorus.periodicBoxMeasure d (1 : ℝ)) = 0 := by
  let ψ₀ : ZMSub d := ⟨periodicFluctProj d (1 : ℝ) 1 ψ,
    (mem_periodicZeroMeanSubspace_iff _).mpr (isPeriodicZeroMean_periodicFluctProj ψ)⟩
  have hgrad_eq : pGrad d ψ₀.1 = pGrad d ψ := by
    have hcoord : ∀ i : Fin d,
        periodicPartialDerivL2 d (1 : ℝ) i ψ₀.1 = periodicPartialDerivL2 d (1 : ℝ) i ψ := fun i ↦ by
      refine eq_of_torusCoeff_eq_periodic zero_lt_one (fun k ↦ ?_) (fun k ↦ ?_)
      · rw [torusCosCoeff_periodicPartialDerivL2, torusCosCoeff_periodicPartialDerivL2,
          torusSinCoeff_periodicFluctProj]
        by_cases hk : k = 0 <;> simp [hk]
      · rw [torusSinCoeff_periodicPartialDerivL2, torusSinCoeff_periodicPartialDerivL2,
          torusCosCoeff_periodicFluctProj]
        by_cases hk : k = 0 <;> simp [hk]
    apply Lp.ext
    filter_upwards [periodicGradL2_apply_ae ψ₀.1, periodicGradL2_apply_ae ψ] with y h1 h2
    ext i; rw [h1 i, h2 i, hcoord i]
  rw [← hgrad_eq]
  have hsol := (isCoercive_cellBilin hA_per hA_cont hEll).apply_solutionOfFunctional_eq
    (cellForcing hA_per hA_cont hEll (EuclideanSpace.single j 1)) ψ₀
  change ∫ y, ⟪Matrix.toEuclideanLin (descendPeriodic A y)
      (pGrad d (cellCorrector hA_per hA_cont hEll j).1 y), pGrad d ψ₀.1 y⟫_ℝ ∂(boxMeas d) =
    -∫ y, ⟪Matrix.toEuclideanLin (descendPeriodic A y) (EuclideanSpace.single j 1),
      pGrad d ψ₀.1 y⟫_ℝ ∂(boxMeas d) at hsol
  have hsplit : (fun y ↦ ⟪Matrix.toEuclideanLin (descendPeriodic A y)
        (EuclideanSpace.single j (1 : ℝ) + pGrad d (cellCorrector hA_per hA_cont hEll j).1 y),
      pGrad d ψ₀.1 y⟫_ℝ) =
      fun y ↦ ⟪Matrix.toEuclideanLin (descendPeriodic A y) (EuclideanSpace.single j 1),
          pGrad d ψ₀.1 y⟫_ℝ +
        ⟪Matrix.toEuclideanLin (descendPeriodic A y)
          (pGrad d (cellCorrector hA_per hA_cont hEll j).1 y), pGrad d ψ₀.1 y⟫_ℝ := by
    funext y; rw [map_add, inner_add_left]
  rw [hsplit, integral_add (integrable_torus_flux hA_per hA_cont hEll (memLp_const _) (Lp.memLp _))
    (integrable_torus_flux hA_per hA_cont hEll (Lp.memLp _) (Lp.memLp _))]
  linarith

/-- The `j`-th periodic corrector flux `F_j = A(y) (e_j + ∇_per χ_j(y))` in `L²(𝕋^d; ℝ^d)`. -/
def cellFluxL2 {d : ℕ}
    {A : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hA_per : ∀ (x : EuclideanSpace ℝ (Fin d)) (k : Fin d → ℤ),
      A (x + WithLp.toLp 2 fun i ↦ (k i : ℝ)) = A x)
    (hA_cont : Continuous A) {lam Lam : ℝ}
    (hEll : TauCeti.PDE.UniformlyEllipticOn Set.univ A lam Lam)
    (j : Fin d) :
    Lp (EuclideanSpace ℝ (Fin d)) 2 (UnitAddTorus.periodicBoxMeasure d (1 : ℝ)) := by
  have hAc : Continuous (descendPeriodic A) := continuous_descendPeriodic hA_per hA_cont
  let f : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) := fun y ↦
    Matrix.toEuclideanLin (descendPeriodic A y)
      (EuclideanSpace.single j (1 : ℝ) + pGrad d (cellCorrector hA_per hA_cont hEll j).1 y)
  have hf_mem : MemLp f 2 (boxMeas d) := by
    have harg : MemLp (fun y ↦ EuclideanSpace.single j (1 : ℝ) +
        pGrad d (cellCorrector hA_per hA_cont hEll j).1 y) 2 (boxMeas d) :=
      (memLp_const _).add (Lp.memLp _)
    have haesm : AEStronglyMeasurable f (boxMeas d) := by
      have hf_eq : f = fun y ↦ ∑ i : Fin d, (∑ k : Fin d,
          descendPeriodic A y i k *
            (EuclideanSpace.single j (1 : ℝ) +
              pGrad d (cellCorrector hA_per hA_cont hEll j).1 y) k) •
          EuclideanSpace.single i (1 : ℝ) := by
        funext y; ext i
        simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, PiLp.ofLp_single,
          Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply,
          mul_ite, mul_one, mul_zero]
        change ((descendPeriodic A y) *ᵥ _) i = _
        simp [Matrix.mulVec, dotProduct]
      rw [hf_eq]
      refine Finset.aestronglyMeasurable_fun_sum _ fun i _ ↦ ?_
      refine (Finset.aestronglyMeasurable_fun_sum _ fun k _ ↦ ?_).smul_const _
      have hAik : Continuous fun y ↦ descendPeriodic A y i k :=
        (continuous_apply k).comp ((continuous_apply i).comp hAc)
      exact hAik.aestronglyMeasurable.mul
        ((EuclideanSpace.proj (𝕜 := ℝ) k).continuous.comp_aestronglyMeasurable
          harg.aestronglyMeasurable)
    refine harg.of_le_mul (c := Lam) haesm (Eventually.of_forall fun y ↦ ?_)
    have hnorm : ‖f y‖ ≤ Lam * ‖EuclideanSpace.single j (1 : ℝ) +
        pGrad d (cellCorrector hA_per hA_cont hEll j).1 y‖ := by
      by_cases h0 : f y = 0
      · rw [h0, norm_zero]; exact mul_nonneg hEll.upper_nonneg (norm_nonneg _)
      · have hpos : 0 < ‖f y‖ := norm_pos_iff.mpr h0
        have hub := hEll.upper_bound (Set.mem_univ (WithLp.toLp 2 fun i ↦ Quotient.out (y i)))
          (f y) (EuclideanSpace.single j 1 + pGrad d (cellCorrector hA_per hA_cont hEll j).1 y)
        rw [← descendPeriodic_apply A y, ← inner_toEuclideanLin_eq_dot,
          real_inner_self_eq_norm_sq, abs_of_nonneg (sq_nonneg _)] at hub
        nlinarith
    exact hnorm
  exact hf_mem.toLp f

/-- Almost-everywhere formula for `cellFluxL2`. -/
theorem cellFluxL2_apply_ae {d : ℕ}
    {A : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hA_per : ∀ (x : EuclideanSpace ℝ (Fin d)) (k : Fin d → ℤ),
      A (x + WithLp.toLp 2 fun i ↦ (k i : ℝ)) = A x)
    (hA_cont : Continuous A) {lam Lam : ℝ}
    (hEll : TauCeti.PDE.UniformlyEllipticOn Set.univ A lam Lam)
    (j : Fin d) :
    (cellFluxL2 hA_per hA_cont hEll j : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d))
      =ᵐ[UnitAddTorus.periodicBoxMeasure d (1 : ℝ)]
      fun y ↦ Matrix.toEuclideanLin (descendPeriodic A y)
        (EuclideanSpace.single j (1 : ℝ) +
          UnitAddTorus.periodicGradL2 d (1 : ℝ) (cellCorrector hA_per hA_cont hEll j).1 y) := by
  unfold cellFluxL2
  exact MemLp.coeFn_toLp _

/-- Each periodic corrector flux `cellFluxL2 j` is weakly divergence-free on `𝕋^d`. -/
@[simp]
theorem cellFluxL2_divFree {d : ℕ}
    {A : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hA_per : ∀ (x : EuclideanSpace ℝ (Fin d)) (k : Fin d → ℤ),
      A (x + WithLp.toLp 2 fun i ↦ (k i : ℝ)) = A x)
    (hA_cont : Continuous A) {lam Lam : ℝ}
    (hEll : TauCeti.PDE.UniformlyEllipticOn Set.univ A lam Lam)
    (j : Fin d) (ψ : PeriodicSobolev d (1 : ℝ) 1) :
    ∫ y, ⟪cellFluxL2 hA_per hA_cont hEll j y,
        UnitAddTorus.periodicGradL2 d (1 : ℝ) ψ y⟫_ℝ
      ∂(UnitAddTorus.periodicBoxMeasure d (1 : ℝ)) = 0 := by
  rw [← cellCorrector_integral_eq_zero hA_per hA_cont hEll j ψ]
  refine integral_congr_ae ?_
  filter_upwards [cellFluxL2_apply_ae hA_per hA_cont hEll j] with y hy
  rw [hy]

/-- The homogenized matrix `A_hom` with entries
`(A_hom)_{ij} = ∫_{𝕋^d} ⟪A(y) (e_j + ∇_per χ_j(y)), e_i⟫ dy`. -/
def homogenizedMatrix {d : ℕ}
    {A : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hA_per : ∀ (x : EuclideanSpace ℝ (Fin d)) (k : Fin d → ℤ),
      A (x + WithLp.toLp 2 fun i ↦ (k i : ℝ)) = A x)
    (hA_cont : Continuous A) {lam Lam : ℝ}
    (hEll : TauCeti.PDE.UniformlyEllipticOn Set.univ A lam Lam) :
    Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j ↦
    ∫ y, ⟪cellFluxL2 hA_per hA_cont hEll j y, EuclideanSpace.single i (1 : ℝ)⟫_ℝ ∂(boxMeas d)

/-- The torus average of the `j`-th corrector flux equals `A_hom e_j`. -/
theorem integral_cellFluxL2_eq_homogenizedMatrix {d : ℕ}
    {A : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hA_per : ∀ (x : EuclideanSpace ℝ (Fin d)) (k : Fin d → ℤ),
      A (x + WithLp.toLp 2 fun i ↦ (k i : ℝ)) = A x)
    (hA_cont : Continuous A) {lam Lam : ℝ}
    (hEll : TauCeti.PDE.UniformlyEllipticOn Set.univ A lam Lam)
    (j : Fin d) :
    (∫ y, cellFluxL2 hA_per hA_cont hEll j y ∂(UnitAddTorus.periodicBoxMeasure d (1 : ℝ))) =
      Matrix.toEuclideanLin (homogenizedMatrix hA_per hA_cont hEll)
        (EuclideanSpace.single j (1 : ℝ)) := by
  ext i
  have h1 : (∫ y, cellFluxL2 hA_per hA_cont hEll j y ∂(boxMeas d)) i =
      (EuclideanSpace.proj (𝕜 := ℝ) i)
        (∫ y, cellFluxL2 hA_per hA_cont hEll j y ∂(boxMeas d)) := rfl
  rw [h1, ← ContinuousLinearMap.integral_comp_comm _ ((Lp.memLp _).integrable one_le_two)]
  have hrhs : (Matrix.toEuclideanLin (homogenizedMatrix hA_per hA_cont hEll)
      (EuclideanSpace.single j (1 : ℝ))) i = homogenizedMatrix hA_per hA_cont hEll i j := by
    change (homogenizedMatrix hA_per hA_cont hEll *ᵥ (EuclideanSpace.single j (1 : ℝ)).ofLp) i = _
    simp [Matrix.mulVec, dotProduct, EuclideanSpace.single]
  rw [hrhs, homogenizedMatrix, Matrix.of_apply]
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  dsimp only
  rw [PiLp.inner_apply]
  simp [EuclideanSpace.single]

/-- Symmetry of the homogenized matrix `A_hom` when `A` is pointwise symmetric. -/
theorem homogenizedMatrix_isSymm {d : ℕ}
    {A : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hA_per : ∀ (x : EuclideanSpace ℝ (Fin d)) (k : Fin d → ℤ),
      A (x + WithLp.toLp 2 fun i ↦ (k i : ℝ)) = A x)
    (hA_cont : Continuous A) (hA_symm : ∀ x, (A x).IsSymm) {lam Lam : ℝ}
    (hEll : TauCeti.PDE.UniformlyEllipticOn Set.univ A lam Lam) :
    (homogenizedMatrix hA_per hA_cont hEll).IsSymm := by
  ext i j
  rw [Matrix.transpose_apply, homogenizedMatrix, Matrix.of_apply, Matrix.of_apply]
  have hsymm_desc : ∀ y (ξ η : EuclideanSpace ℝ (Fin d)),
      ⟪Matrix.toEuclideanLin (descendPeriodic A y) ξ, η⟫_ℝ =
        ⟪Matrix.toEuclideanLin (descendPeriodic A y) η, ξ⟫_ℝ := fun y ξ η ↦ by
    rw [inner_toEuclideanLin_eq_dot, inner_toEuclideanLin_eq_dot, descendPeriodic_apply,
      Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
      (hA_symm _).eq, dotProduct_comm]
  have hrew : ∀ a b : Fin d,
      ∫ y, ⟪cellFluxL2 hA_per hA_cont hEll b y, EuclideanSpace.single a (1 : ℝ)⟫_ℝ ∂(boxMeas d) =
        ∫ y, ⟪Matrix.toEuclideanLin (descendPeriodic A y)
            (EuclideanSpace.single b 1 + pGrad d (cellCorrector hA_per hA_cont hEll b).1 y),
          EuclideanSpace.single a 1 + pGrad d (cellCorrector hA_per hA_cont hEll a).1 y⟫_ℝ
          ∂(boxMeas d) := fun a b ↦ by
    have h0 := cellCorrector_integral_eq_zero hA_per hA_cont hEll b
      (cellCorrector hA_per hA_cont hEll a).1
    have h1 : ∫ y, ⟪cellFluxL2 hA_per hA_cont hEll b y,
        EuclideanSpace.single a (1 : ℝ)⟫_ℝ ∂(boxMeas d) =
        ∫ y, ⟪Matrix.toEuclideanLin (descendPeriodic A y)
          (EuclideanSpace.single b 1 + pGrad d (cellCorrector hA_per hA_cont hEll b).1 y),
          EuclideanSpace.single a 1⟫_ℝ ∂(boxMeas d) :=
      integral_congr_ae ((cellFluxL2_apply_ae hA_per hA_cont hEll b).mono fun y hy ↦ by
        dsimp only; rw [hy])
    rw [h1]
    have hsplit : (fun y ↦ ⟪Matrix.toEuclideanLin (descendPeriodic A y)
          (EuclideanSpace.single b 1 + pGrad d (cellCorrector hA_per hA_cont hEll b).1 y),
        EuclideanSpace.single a 1 + pGrad d (cellCorrector hA_per hA_cont hEll a).1 y⟫_ℝ) =
        fun y ↦ ⟪Matrix.toEuclideanLin (descendPeriodic A y)
            (EuclideanSpace.single b 1 + pGrad d (cellCorrector hA_per hA_cont hEll b).1 y),
          EuclideanSpace.single a 1⟫_ℝ +
        ⟪Matrix.toEuclideanLin (descendPeriodic A y)
            (EuclideanSpace.single b 1 + pGrad d (cellCorrector hA_per hA_cont hEll b).1 y),
          pGrad d (cellCorrector hA_per hA_cont hEll a).1 y⟫_ℝ := by
      funext y; rw [inner_add_right]
    have hmem_b : MemLp (fun y ↦ EuclideanSpace.single b (1 : ℝ) +
        pGrad d (cellCorrector hA_per hA_cont hEll b).1 y) 2 (boxMeas d) :=
      (memLp_const _).add (Lp.memLp _)
    have hint1 : Integrable (fun y ↦ ⟪Matrix.toEuclideanLin (descendPeriodic A y)
        (EuclideanSpace.single b 1 + pGrad d (cellCorrector hA_per hA_cont hEll b).1 y),
        EuclideanSpace.single a 1⟫_ℝ) (boxMeas d) :=
      integrable_torus_flux hA_per hA_cont hEll hmem_b (memLp_const _)
    have hint2 : Integrable (fun y ↦ ⟪Matrix.toEuclideanLin (descendPeriodic A y)
        (EuclideanSpace.single b 1 + pGrad d (cellCorrector hA_per hA_cont hEll b).1 y),
        pGrad d (cellCorrector hA_per hA_cont hEll a).1 y⟫_ℝ) (boxMeas d) :=
      integrable_torus_flux hA_per hA_cont hEll hmem_b (Lp.memLp _)
    rw [hsplit, integral_add hint1 hint2, h0, add_zero]
  rw [hrew j i, hrew i j]
  exact integral_congr_ae (Eventually.of_forall fun y ↦ hsymm_desc y _ _)

/-- Uniform ellipticity of `A_hom` with the same constants `lam, Lam` as `A`. -/
theorem homogenizedMatrix_elliptic {d : ℕ}
    {A : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hA_per : ∀ (x : EuclideanSpace ℝ (Fin d)) (k : Fin d → ℤ),
      A (x + WithLp.toLp 2 fun i ↦ (k i : ℝ)) = A x)
    (hA_cont : Continuous A) (hA_symm : ∀ x, (A x).IsSymm) {lam Lam : ℝ}
    (hEll : TauCeti.PDE.UniformlyEllipticOn Set.univ A lam Lam) :
    (∀ ξ : EuclideanSpace ℝ (Fin d),
      lam * ‖ξ‖ ^ 2 ≤ (homogenizedMatrix hA_per hA_cont hEll).toQuadraticForm' ξ) ∧
    (∀ ξ : EuclideanSpace ℝ (Fin d),
      (homogenizedMatrix hA_per hA_cont hEll).toQuadraticForm' ξ ≤ Lam * ‖ξ‖ ^ 2) := by
  have hsymm_desc : ∀ y (ξ η : EuclideanSpace ℝ (Fin d)),
      ⟪Matrix.toEuclideanLin (descendPeriodic A y) ξ, η⟫_ℝ =
        ⟪Matrix.toEuclideanLin (descendPeriodic A y) η, ξ⟫_ℝ := fun y ξ η ↦ by
    rw [inner_toEuclideanLin_eq_dot, inner_toEuclideanLin_eq_dot, descendPeriodic_apply,
      Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, (hA_symm _).eq, dotProduct_comm]
  have hgrad_sum : ∀ ξ : EuclideanSpace ℝ (Fin d),
      (pGrad d (∑ j : Fin d, ξ j • (cellCorrector hA_per hA_cont hEll j).1) :
        UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d)) =ᵐ[boxMeas d]
        fun y ↦ ∑ j : Fin d, ξ j • pGrad d (cellCorrector hA_per hA_cont hEll j).1 y := by
    intro ξ; rw [map_sum]
    have h1 : ∀ (S : Finset (Fin d)),
        ((∑ j ∈ S, pGrad d (ξ j • (cellCorrector hA_per hA_cont hEll j).1) :
          Lp (EuclideanSpace ℝ (Fin d)) 2 (boxMeas d)) :
          UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d)) =ᵐ[boxMeas d]
        fun y ↦ ∑ j ∈ S, ξ j • pGrad d (cellCorrector hA_per hA_cont hEll j).1 y := by
      intro S
      induction S using Finset.induction_on with
      | empty =>
        filter_upwards [Lp.coeFn_zero (EuclideanSpace ℝ (Fin d)) 2 (boxMeas d)] with y hy
        simpa using hy
      | insert a s ha ih =>
        rw [Finset.sum_insert ha]
        filter_upwards [Lp.coeFn_add (pGrad d (ξ a • (cellCorrector hA_per hA_cont hEll a).1))
            (∑ j ∈ s, pGrad d (ξ j • (cellCorrector hA_per hA_cont hEll j).1)),
          ih, map_smul (pGrad d) (ξ a) (cellCorrector hA_per hA_cont hEll a).1 ▸
            Lp.coeFn_smul (ξ a) (pGrad d (cellCorrector hA_per hA_cont hEll a).1)]
          with y h1 h2 h3
        rw [h1, Pi.add_apply, h2, h3, Pi.smul_apply, Finset.sum_insert ha]
    exact h1 Finset.univ
  have hξ_decomp : ∀ ξ : EuclideanSpace ℝ (Fin d),
      ξ = ∑ j : Fin d, ξ j • EuclideanSpace.single j (1 : ℝ) := fun ξ ↦ by
    ext i; simp [EuclideanSpace.single, Pi.single_apply]
  have hzero_all : ∀ ξ : EuclideanSpace ℝ (Fin d),
      ∫ y, ⟪Matrix.toEuclideanLin (descendPeriodic A y)
          (ξ + pGrad d (∑ j : Fin d, ξ j • (cellCorrector hA_per hA_cont hEll j).1) y),
        pGrad d (∑ j : Fin d, ξ j • (cellCorrector hA_per hA_cont hEll j).1) y⟫_ℝ
        ∂(boxMeas d) = 0 := by
    intro ξ
    let χξ : PeriodicSobolev d (1 : ℝ) 1 :=
      ∑ j : Fin d, ξ j • (cellCorrector hA_per hA_cont hEll j).1
    have hξ_sum := hξ_decomp ξ
    have hae : (fun y ↦ ⟪Matrix.toEuclideanLin (descendPeriodic A y) (ξ + pGrad d χξ y),
          pGrad d χξ y⟫_ℝ) =ᵐ[boxMeas d]
        fun y ↦ ∑ j : Fin d, ξ j * ⟪Matrix.toEuclideanLin (descendPeriodic A y)
          (EuclideanSpace.single j 1 + pGrad d (cellCorrector hA_per hA_cont hEll j).1 y),
          pGrad d χξ y⟫_ℝ := by
      filter_upwards [hgrad_sum ξ] with y hy
      rw [hy]
      have hcomb : ξ + ∑ j : Fin d, ξ j • pGrad d (cellCorrector hA_per hA_cont hEll j).1 y =
          ∑ j : Fin d, ξ j • (EuclideanSpace.single j 1 +
            pGrad d (cellCorrector hA_per hA_cont hEll j).1 y) := by
        conv_lhs => arg 1; rw [hξ_sum]
        rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun j _ ↦ by rw [smul_add]
      rw [hcomb, map_sum, sum_inner]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [map_smul, real_inner_smul_left]
    have hint_j : ∀ j ∈ (Finset.univ : Finset (Fin d)),
        Integrable (fun y ↦ ξ j * ⟪Matrix.toEuclideanLin (descendPeriodic A y)
          (EuclideanSpace.single j 1 + pGrad d (cellCorrector hA_per hA_cont hEll j).1 y),
          pGrad d χξ y⟫_ℝ) (boxMeas d) := fun j _ ↦
      (integrable_torus_flux hA_per hA_cont hEll
        ((memLp_const (EuclideanSpace.single j (1 : ℝ))).add (Lp.memLp _))
        (Lp.memLp _)).const_mul (ξ j)
    rw [integral_congr_ae hae, integral_finsetSum Finset.univ hint_j]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [integral_const_mul, cellCorrector_integral_eq_zero hA_per hA_cont hEll j χξ, mul_zero]
  have hquad_eq : ∀ ξ : EuclideanSpace ℝ (Fin d),
      (homogenizedMatrix hA_per hA_cont hEll).toQuadraticForm' ξ =
        ∫ y, ⟪Matrix.toEuclideanLin (descendPeriodic A y)
            (ξ + pGrad d (∑ j : Fin d, ξ j • (cellCorrector hA_per hA_cont hEll j).1) y),
          ξ + pGrad d (∑ j : Fin d, ξ j • (cellCorrector hA_per hA_cont hEll j).1) y⟫_ℝ
          ∂(boxMeas d) := by
    intro ξ
    let χξ : PeriodicSobolev d (1 : ℝ) 1 :=
      ∑ j : Fin d, ξ j • (cellCorrector hA_per hA_cont hEll j).1
    have hξ_sum := hξ_decomp ξ
    have hq1 : (homogenizedMatrix hA_per hA_cont hEll).toQuadraticForm' ξ =
        ∫ y, ⟪Matrix.toEuclideanLin (descendPeriodic A y) (ξ + pGrad d χξ y), ξ⟫_ℝ
          ∂(boxMeas d) := by
      rw [Matrix.toQuadraticForm'_apply, ← inner_toEuclideanLin_eq_dot]
      have hlin_sum : Matrix.toEuclideanLin (homogenizedMatrix hA_per hA_cont hEll) ξ =
          ∑ j : Fin d, Matrix.toEuclideanLin (homogenizedMatrix hA_per hA_cont hEll)
            (ξ j • EuclideanSpace.single j (1 : ℝ)) := by
        conv_lhs => rw [hξ_sum]
        rw [map_sum]
      rw [hlin_sum, sum_inner]
      have h1 : ∀ j : Fin d,
          ⟪Matrix.toEuclideanLin (homogenizedMatrix hA_per hA_cont hEll)
              (ξ j • EuclideanSpace.single j 1), ξ⟫_ℝ =
            ξ j * ∫ y, ⟪Matrix.toEuclideanLin (descendPeriodic A y)
              (EuclideanSpace.single j 1 + pGrad d (cellCorrector hA_per hA_cont hEll j).1 y),
              ξ⟫_ℝ ∂(boxMeas d) := fun j ↦ by
        rw [map_smul, real_inner_smul_left, ← integral_cellFluxL2_eq_homogenizedMatrix]; congr 1
        rw [real_inner_comm, ← innerSL_apply_apply (𝕜 := ℝ) ξ,
          ← ContinuousLinearMap.integral_comp_comm (innerSL ℝ ξ)
            ((Lp.memLp _).integrable one_le_two)]
        refine integral_congr_ae ((cellFluxL2_apply_ae hA_per hA_cont hEll j).mono fun y hy ↦ ?_)
        dsimp only; rw [innerSL_apply_apply, real_inner_comm, hy]
      simp_rw [h1, ← integral_const_mul]
      have hint_j : ∀ j ∈ (Finset.univ : Finset (Fin d)),
          Integrable (fun y ↦ ξ j * ⟪Matrix.toEuclideanLin (descendPeriodic A y)
            (EuclideanSpace.single j 1 + pGrad d (cellCorrector hA_per hA_cont hEll j).1 y),
            ξ⟫_ℝ) (boxMeas d) := fun j _ ↦
        (integrable_torus_flux hA_per hA_cont hEll
          ((memLp_const (EuclideanSpace.single j (1 : ℝ))).add (Lp.memLp _))
          (memLp_const ξ)).const_mul (ξ j)
      rw [← integral_finsetSum Finset.univ hint_j]; refine integral_congr_ae ?_
      filter_upwards [hgrad_sum ξ] with y hy
      rw [hy]
      have hcomb : ξ + ∑ j : Fin d, ξ j • pGrad d (cellCorrector hA_per hA_cont hEll j).1 y =
          ∑ j : Fin d, ξ j • (EuclideanSpace.single j 1 +
            pGrad d (cellCorrector hA_per hA_cont hEll j).1 y) := by
        conv_lhs => arg 1; rw [hξ_sum]
        rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun j _ ↦ by rw [smul_add]
      rw [hcomb, map_sum, sum_inner]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [map_smul, real_inner_smul_left]
    rw [hq1]
    have hsplit : (fun y ↦ ⟪Matrix.toEuclideanLin (descendPeriodic A y) (ξ + pGrad d χξ y),
          ξ + pGrad d χξ y⟫_ℝ) =
        fun y ↦ ⟪Matrix.toEuclideanLin (descendPeriodic A y) (ξ + pGrad d χξ y), ξ⟫_ℝ +
          ⟪Matrix.toEuclideanLin (descendPeriodic A y) (ξ + pGrad d χξ y), pGrad d χξ y⟫_ℝ := by
      funext y; rw [inner_add_right]
    have hmem_ξ : MemLp (fun y ↦ ξ + pGrad d χξ y) 2 (boxMeas d) := (memLp_const _).add (Lp.memLp _)
    have hint1 : Integrable (fun y ↦ ⟪Matrix.toEuclideanLin (descendPeriodic A y)
        (ξ + pGrad d χξ y), ξ⟫_ℝ) (boxMeas d) :=
      integrable_torus_flux hA_per hA_cont hEll hmem_ξ (memLp_const _)
    have hint2 : Integrable (fun y ↦ ⟪Matrix.toEuclideanLin (descendPeriodic A y)
        (ξ + pGrad d χξ y), pGrad d χξ y⟫_ℝ) (boxMeas d) :=
      integrable_torus_flux hA_per hA_cont hEll hmem_ξ (Lp.memLp _)
    rw [hsplit, integral_add hint1 hint2, hzero_all ξ, add_zero]
  constructor
  · intro ξ
    let χξ : PeriodicSobolev d (1 : ℝ) 1 :=
      ∑ j : Fin d, ξ j • (cellCorrector hA_per hA_cont hEll j).1
    rw [hquad_eq ξ]
    have horth : ∫ y, ⟪pGrad d χξ y, ξ⟫_ℝ ∂(boxMeas d) = 0 := by
      have hae : (fun y ↦ ⟪pGrad d χξ y, ξ⟫_ℝ) =ᵐ[boxMeas d]
          fun y ↦ ∑ j : Fin d, ξ j * periodicPartialDerivL2 d (1 : ℝ) j χξ y := by
        filter_upwards [periodicGradL2_apply_ae χξ] with y hy
        rw [PiLp.inner_apply]
        exact Finset.sum_congr rfl fun j _ ↦ by rw [hy j]; simp [RCLike.inner_apply]
      rw [integral_congr_ae hae, integral_finsetSum _ fun j _ ↦
        ((Lp.memLp _).integrable one_le_two).const_mul _]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hzm : IsPeriodicZeroMean (periodicPartialDerivL2 d (1 : ℝ) j χξ) := by
        rw [periodicPartialDerivL2_apply]
        exact isPeriodicZeroMean_periodicPartialDeriv (L := 1) (m := 0) j χξ
      have hm := periodicMean_eq_inv_mul_integral zero_lt_one
        (periodicPartialDerivL2 d (1 : ℝ) j χξ)
      rw [periodicMean_def, (isPeriodicZeroMean_iff _).mp hzm, one_pow, inv_one, one_mul] at hm
      rw [integral_const_mul, ← hm, mul_zero]
    have hpyth : ‖ξ‖ ^ 2 ≤ ∫ y, ‖ξ + pGrad d χξ y‖ ^ 2 ∂(boxMeas d) := by
      have hexp : (fun y ↦ ‖ξ + pGrad d χξ y‖ ^ 2) =
          fun y ↦ ‖ξ‖ ^ 2 + 2 * ⟪pGrad d χξ y, ξ⟫_ℝ + ‖pGrad d χξ y‖ ^ 2 := by
        funext y; rw [norm_add_sq_real, real_inner_comm]
      have hint_a : Integrable (fun _ : UnitAddTorus (Fin d) ↦ ‖ξ‖ ^ 2) (boxMeas d) :=
        integrable_const _
      have hint_b : Integrable (fun y ↦ 2 * ⟪pGrad d χξ y, ξ⟫_ℝ) (boxMeas d) :=
        (memLp_integrable_inner (Lp.memLp (pGrad d χξ)) (memLp_const ξ)).const_mul 2
      have hint_ab : Integrable (fun y ↦ ‖ξ‖ ^ 2 + 2 * ⟪pGrad d χξ y, ξ⟫_ℝ) (boxMeas d) :=
        hint_a.add hint_b
      have hint_c : Integrable (fun y ↦ ‖pGrad d χξ y‖ ^ 2) (boxMeas d) :=
        (Lp.memLp (pGrad d χξ)).norm.integrable_sq
      rw [hexp, integral_add hint_ab hint_c, integral_add hint_a hint_b,
        integral_const, periodicBoxMeasure_real_univ d zero_le_one, one_pow, one_smul,
        integral_const_mul, horth, mul_zero, add_zero, integral_norm_sq_torus]
      linarith [sq_nonneg ‖pGrad d χξ‖]
    calc lam * ‖ξ‖ ^ 2 ≤ lam * ∫ y, ‖ξ + pGrad d χξ y‖ ^ 2 ∂(boxMeas d) :=
          mul_le_mul_of_nonneg_left hpyth hEll.pos.le
      _ = ∫ y, lam * ‖ξ + pGrad d χξ y‖ ^ 2 ∂(boxMeas d) := (integral_const_mul _ _).symm
      _ ≤ ∫ y, ⟪Matrix.toEuclideanLin (descendPeriodic A y) (ξ + pGrad d χξ y),
            ξ + pGrad d χξ y⟫_ℝ ∂(boxMeas d) := by
          refine integral_mono
            ((((memLp_const ξ).add (Lp.memLp (pGrad d χξ))).norm.integrable_sq).const_mul lam)
            (integrable_torus_flux hA_per hA_cont hEll ((memLp_const _).add (Lp.memLp _))
              ((memLp_const _).add (Lp.memLp _))) fun y ↦ ?_
          rw [inner_toEuclideanLin_eq_dot, descendPeriodic_apply, ← Matrix.toQuadraticForm'_apply]
          exact hEll.lower_bound (Set.mem_univ _) _
  · intro ξ
    let χξ : PeriodicSobolev d (1 : ℝ) 1 :=
      ∑ j : Fin d, ξ j • (cellCorrector hA_per hA_cont hEll j).1
    rw [hquad_eq ξ]
    have hdiff : 0 ≤ ∫ y, ⟪Matrix.toEuclideanLin (descendPeriodic A y) (pGrad d χξ y),
        pGrad d χξ y⟫_ℝ ∂(boxMeas d) :=
      integral_nonneg fun y ↦ by
        rw [inner_toEuclideanLin_eq_dot, descendPeriodic_apply, ← Matrix.toQuadraticForm'_apply]
        exact (mul_nonneg hEll.pos.le (sq_nonneg _)).trans (hEll.lower_bound (Set.mem_univ _) _)
    have hvoigt : ∫ y, ⟪Matrix.toEuclideanLin (descendPeriodic A y) (ξ + pGrad d χξ y),
          ξ + pGrad d χξ y⟫_ℝ ∂(boxMeas d) +
        ∫ y, ⟪Matrix.toEuclideanLin (descendPeriodic A y) (pGrad d χξ y),
          pGrad d χξ y⟫_ℝ ∂(boxMeas d) =
        ∫ y, ⟪Matrix.toEuclideanLin (descendPeriodic A y) ξ, ξ⟫_ℝ ∂(boxMeas d) := by
      have hid : ∀ y, ⟪Matrix.toEuclideanLin (descendPeriodic A y) ξ, ξ⟫_ℝ =
            ⟪Matrix.toEuclideanLin (descendPeriodic A y) (ξ + pGrad d χξ y), ξ + pGrad d χξ y⟫_ℝ +
            ⟪Matrix.toEuclideanLin (descendPeriodic A y) (pGrad d χξ y), pGrad d χξ y⟫_ℝ -
            2 * ⟪Matrix.toEuclideanLin (descendPeriodic A y) (ξ + pGrad d χξ y),
              pGrad d χξ y⟫_ℝ := fun y ↦ by
        have h1 : ⟪Matrix.toEuclideanLin (descendPeriodic A y) (ξ + pGrad d χξ y),
            ξ + pGrad d χξ y⟫_ℝ =
            ⟪Matrix.toEuclideanLin (descendPeriodic A y) ξ, ξ⟫_ℝ +
            2 * ⟪Matrix.toEuclideanLin (descendPeriodic A y) ξ, pGrad d χξ y⟫_ℝ +
            ⟪Matrix.toEuclideanLin (descendPeriodic A y) (pGrad d χξ y), pGrad d χξ y⟫_ℝ := by
          rw [map_add, inner_add_left, inner_add_right, inner_add_right,
            hsymm_desc y (pGrad d χξ y) ξ]; ring
        have h2 : ⟪Matrix.toEuclideanLin (descendPeriodic A y) (ξ + pGrad d χξ y), pGrad d χξ y⟫_ℝ =
            ⟪Matrix.toEuclideanLin (descendPeriodic A y) ξ, pGrad d χξ y⟫_ℝ +
            ⟪Matrix.toEuclideanLin (descendPeriodic A y) (pGrad d χξ y), pGrad d χξ y⟫_ℝ := by
          rw [map_add, inner_add_left]
        linarith
      have hmem_ξ : MemLp (fun y ↦ ξ + pGrad d χξ y) 2 (boxMeas d) :=
        (memLp_const _).add (Lp.memLp _)
      have hi1 : Integrable (fun y ↦ ⟪Matrix.toEuclideanLin (descendPeriodic A y)
          (ξ + pGrad d χξ y), ξ + pGrad d χξ y⟫_ℝ) (boxMeas d) :=
        integrable_torus_flux hA_per hA_cont hEll hmem_ξ hmem_ξ
      have hi2 : Integrable (fun y ↦ ⟪Matrix.toEuclideanLin (descendPeriodic A y)
          (pGrad d χξ y), pGrad d χξ y⟫_ℝ) (boxMeas d) :=
        integrable_torus_flux hA_per hA_cont hEll (Lp.memLp _) (Lp.memLp _)
      have hi12 : Integrable (fun y ↦ ⟪Matrix.toEuclideanLin (descendPeriodic A y)
          (ξ + pGrad d χξ y), ξ + pGrad d χξ y⟫_ℝ + ⟪Matrix.toEuclideanLin (descendPeriodic A y)
            (pGrad d χξ y), pGrad d χξ y⟫_ℝ) (boxMeas d) := hi1.add hi2
      have hi3 : Integrable (fun y ↦ 2 * ⟪Matrix.toEuclideanLin (descendPeriodic A y)
          (ξ + pGrad d χξ y), pGrad d χξ y⟫_ℝ) (boxMeas d) :=
        (integrable_torus_flux hA_per hA_cont hEll hmem_ξ (Lp.memLp _)).const_mul 2
      rw [integral_congr_ae (Eventually.of_forall hid), integral_sub hi12 hi3, integral_add hi1 hi2,
        integral_const_mul, hzero_all ξ, mul_zero, sub_zero]
    have hub : ∫ y, ⟪Matrix.toEuclideanLin (descendPeriodic A y) ξ, ξ⟫_ℝ ∂(boxMeas d) ≤
        Lam * ‖ξ‖ ^ 2 := by
      calc ∫ y, ⟪Matrix.toEuclideanLin (descendPeriodic A y) ξ, ξ⟫_ℝ ∂(boxMeas d)
          ≤ ∫ _y, Lam * ‖ξ‖ ^ 2 ∂(boxMeas d) := by
            refine integral_mono
              (integrable_torus_flux hA_per hA_cont hEll (memLp_const ξ) (memLp_const ξ))
              (integrable_const _) fun y ↦ ?_
            rw [inner_toEuclideanLin_eq_dot, descendPeriodic_apply]
            have h := hEll.upper_bound (Set.mem_univ (WithLp.toLp 2 fun i ↦ Quotient.out (y i))) ξ ξ
            calc ξ.ofLp ⬝ᵥ (A (WithLp.toLp 2 fun i ↦ Quotient.out (y i)) *ᵥ ξ.ofLp)
                ≤ |ξ.ofLp ⬝ᵥ (A (WithLp.toLp 2 fun i ↦ Quotient.out (y i)) *ᵥ ξ.ofLp)| :=
                  le_abs_self _
              _ ≤ Lam * ‖ξ‖ * ‖ξ‖ := h
              _ = Lam * ‖ξ‖ ^ 2 := by ring
        _ = Lam * ‖ξ‖ ^ 2 := by
            rw [integral_const, periodicBoxMeasure_real_univ d zero_le_one, one_pow, one_smul]
    linarith

/-- Uniform ellipticity of `fun _ ↦ A_hom` on `Set.univ` with constants `lam, Lam`. -/
theorem homogenizedMatrix_uniformlyEllipticOn {d : ℕ}
    {A : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hA_per : ∀ (x : EuclideanSpace ℝ (Fin d)) (k : Fin d → ℤ),
      A (x + WithLp.toLp 2 fun i ↦ (k i : ℝ)) = A x)
    (hA_cont : Continuous A) (hA_symm : ∀ x, (A x).IsSymm) {lam Lam : ℝ}
    (hEll : TauCeti.PDE.UniformlyEllipticOn Set.univ A lam Lam) :
    TauCeti.PDE.UniformlyEllipticOn (Set.univ : Set (EuclideanSpace ℝ (Fin d)))
      (fun _ ↦ homogenizedMatrix hA_per hA_cont hEll) lam Lam := by
  let M := homogenizedMatrix hA_per hA_cont hEll
  have hsymm : M.IsSymm := homogenizedMatrix_isSymm hA_per hA_cont hA_symm hEll
  obtain ⟨hL, hU⟩ := homogenizedMatrix_elliptic hA_per hA_cont hA_symm hEll
  refine PDE.UniformlyEllipticOn.of_bounds hEll.pos hEll.le (fun _ _ ↦ hL) fun _ _ η ξ ↦ ?_
  by_cases h0 : ‖η‖ * ‖ξ‖ = 0; · rcases mul_eq_zero.mp h0 with h | h <;> simp [norm_eq_zero.mp h]
  have hN : ∀ u, 0 ≤ PDE.matrixBilinearForm M u u := fun u ↦ (mul_nonneg hEll.pos.le (sq_nonneg _))
    |>.trans (by simpa [PDE.matrixBilinearForm_apply, Matrix.toQuadraticForm'_apply] using hL u)
  have hP : 0 < 4 * (‖η‖ * ‖ξ‖) := mul_pos four_pos (lt_of_le_of_ne (by positivity) (Ne.symm h0))
  have h1 := hN (‖ξ‖ • η + ‖η‖ • ξ); have h2 := hN (‖ξ‖ • η - ‖η‖ • ξ)
  have hS : PDE.matrixBilinearForm M ξ η = PDE.matrixBilinearForm M η ξ := by
    rw [PDE.matrixBilinearForm_apply, PDE.matrixBilinearForm_apply, Matrix.dotProduct_mulVec,
      ← Matrix.mulVec_transpose, hsymm.eq, dotProduct_comm]
  have hU1 := hU η; have hU2 := hU ξ
  simp only [Matrix.toQuadraticForm'_apply, ← PDE.matrixBilinearForm_apply] at hU1 hU2
  simp only [map_add, map_sub, map_smul, add_apply, sub_apply, smul_apply, smul_eq_mul, hS] at h1 h2
  rw [← PDE.matrixBilinearForm_apply]
  refine abs_le.mpr ⟨le_of_mul_le_mul_left ?_ hP, le_of_mul_le_mul_left ?_ hP⟩ <;> nlinarith

end CellCorrector

end PaperLib.AvellanedaLin
