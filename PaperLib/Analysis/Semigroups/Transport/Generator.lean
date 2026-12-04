module

public import PaperLib.Analysis.Semigroups.CommutingPerturbation
public import PaperLib.Analysis.Semigroups.Transport.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.MeasureTheory.Measure.OpenPos
import TauCeti.Analysis.Semigroups.Generator.OrbitDerivative

/-!
# Generators of the Truncated Transport Semigroups on $L^2(0, 1)$

Exact infinitesimal generator characterization for `leftTranslationSemigroup`
($A = -\partial_\theta$, $D(A) = \{ f \in H^1(0, 1) \mid f(0) = 0 \}$) and
`rightTranslationSemigroup` ($A^* = \partial_\theta$,
$D(A^*) = \{ f \in H^1(0, 1) \mid f(1) = 0 \}$) on `UnitIntervalL2`, via Hilbert-space adjoint
identification, left/right Volterra primitive operators and their nilpotent orbit-integral
representations, boundary-condition sharpness witnesses (`idL2`, `oneSubIdL2`), and interior
$H^1(\varepsilon, 1 - \varepsilon)$ linear-ramp extension into $D(A) \cap D(A^*)$.

## Main declarations

* `leftTranslationSemigroup_hilbertAdjoint`, `rightTranslationSemigroup_hilbertAdjoint`,
  `contraction_leftTranslationSemigroup_hilbertAdjoint`,
  `contraction_rightTranslationSemigroup_hilbertAdjoint`
* `leftPrimitive`, `leftPrimitiveL2`, `leftPrimitiveL2_eq_integral_orbit`,
  `rightPrimitive`, `rightPrimitiveL2`, `rightPrimitiveL2_eq_neg_integral_orbit`
* `mem_leftTranslation_domain_iff_exists_leftPrimitiveL2`, `mem_leftTranslation_domain_iff`,
  `leftTranslation_generator_leftPrimitiveL2`, `leftTranslation_generator_eq_neg_deriv`,
  `mem_rightTranslation_domain_iff_exists_rightPrimitiveL2`, `mem_rightTranslation_domain_iff`,
  `rightTranslation_generator_rightPrimitiveL2`, `rightTranslation_generator_eq_deriv`
* `idL2`, `idL2_mem_leftTranslation_domain`, `idL2_notMem_rightTranslation_domain`,
  `oneSubIdL2`, `oneSubIdL2_mem_rightTranslation_domain`, `oneSubIdL2_notMem_leftTranslation_domain`
* `exists_mem_domains_subintervalRestrict_eq`,
  `exists_mem_leftTranslation_domain_subintervalRestrict_eq`

## References

* H. Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential Equations*,
  Springer, 2010, `doi:10.1007/978-0-387-70914-7`.
* K.-J. Engel and R. Nagel, *One-Parameter Semigroups for Linear Evolution Equations*,
  Springer, 2000, `doi:10.1007/b97696`.
* A. Pazy, *Semigroups of Linear Operators and Applications to Partial Differential Equations*,
  Springer, 1983, `doi:10.1007/978-1-4612-5561-1`.
* G. Lumer and R. S. Phillips, "Dissipative operators in a Banach space",
  *Pacific J. Math.* 11(2) (1961), 679–698, `doi:10.2140/pjm.1961.11.679`.
-/

public section

noncomputable section

open MeasureTheory Filter TauCeti.Semigroups
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace PaperLib.Semigroups

/-! ### 1. Hilbert-space adjoint semigroup identification -/

/-- The Hilbert-space adjoint of `leftTranslationSemigroup` is `rightTranslationSemigroup`. -/
@[simp]
theorem leftTranslationSemigroup_hilbertAdjoint :
    leftTranslationSemigroup.toStronglyContinuousSemigroup.hilbertAdjoint =
      rightTranslationSemigroup.toStronglyContinuousSemigroup := by
  ext t x
  rw [StronglyContinuousSemigroup.hilbertAdjoint_apply,
    ContractionSemigroup.toStronglyContinuousSemigroup_apply,
    ContractionSemigroup.toStronglyContinuousSemigroup_apply, adjoint_leftTranslation]

/-- The Hilbert-space adjoint of `rightTranslationSemigroup` is `leftTranslationSemigroup`. -/
@[simp]
theorem rightTranslationSemigroup_hilbertAdjoint :
    rightTranslationSemigroup.toStronglyContinuousSemigroup.hilbertAdjoint =
      leftTranslationSemigroup.toStronglyContinuousSemigroup := by
  rw [← leftTranslationSemigroup_hilbertAdjoint,
    StronglyContinuousSemigroup.hilbertAdjoint_hilbertAdjoint]

/-- Contraction-semigroup Hilbert adjoint of `leftTranslationSemigroup`. -/
@[simp]
theorem contraction_leftTranslationSemigroup_hilbertAdjoint :
    leftTranslationSemigroup.hilbertAdjoint = rightTranslationSemigroup := by
  ext t; rw [ContractionSemigroup.hilbertAdjoint_apply, adjoint_leftTranslation]

/-- Contraction-semigroup Hilbert adjoint of `rightTranslationSemigroup`. -/
@[simp]
theorem contraction_rightTranslationSemigroup_hilbertAdjoint :
    rightTranslationSemigroup.hilbertAdjoint = leftTranslationSemigroup := by
  ext t; rw [ContractionSemigroup.hilbertAdjoint_apply, adjoint_rightTranslation]

/-! ### 2. Volterra primitive operators and nilpotent orbit integrals -/

private lemma restrict_Ioc_le_local {a b c d : ℝ} (hac : a ≤ c) (hdb : d ≤ b) :
    (volume.restrict (Set.Ioc c d) : Measure ℝ) ≤ volume.restrict (Set.Ioc a b) :=
  Measure.restrict_mono (Set.Ioc_subset_Ioc hac hdb) le_rfl

private lemma restrict_Ioc_inter_local {a b c d : ℝ} (hac : a ≤ c) (hdb : d ≤ b) :
    (volume.restrict (Set.Ioc a b)).restrict (Set.Ioc c d) = volume.restrict (Set.Ioc c d) := by
  rw [Measure.restrict_restrict measurableSet_Ioc,
    Set.inter_eq_self_of_subset_left (Set.Ioc_subset_Ioc hac hdb)]

private lemma setIntegral_const_Ioc_local {a b c : ℝ} (hab : a ≤ b) :
    ∫ _ in Set.Ioc a b, c = (b - a) * c := by
  rw [setIntegral_const, Measure.real_def, Real.volume_Ioc,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hab), smul_eq_mul]

private lemma intervalIntegrable_unitIntervalL2 (g : UnitIntervalL2) :
    IntervalIntegrable (g : ℝ → ℝ) volume 0 1 :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr
    ((Lp.memLp g).integrable one_le_two)

private lemma intervalIntegral_congr_ae_of_Ioc {a b : ℝ} (hab : a ≤ b) {f g : ℝ → ℝ}
    (h : f =ᵐ[volume.restrict (Set.Ioc a b)] g) : ∫ u in a..b, f u = ∫ u in a..b, g u := by
  rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab]
  exact integral_congr_ae h

private lemma eqOn_Icc_of_ae_eq_Ioc {a b : ℝ} (hab : a < b) {f g : ℝ → ℝ}
    (hfg : f =ᵐ[volume.restrict (Set.Ioc a b)] g)
    (hf : ContinuousOn f (Set.Icc a b)) (hg : ContinuousOn g (Set.Icc a b)) :
    Set.EqOn f g (Set.Icc a b) :=
  volume.eqOn_Icc_of_ae_eq hab.ne (by rwa [Measure.restrict_congr_set Ioc_ae_eq_Icc.symm]) hf hg

private lemma measurePreserving_one_sub_Ioc_local :
    MeasurePreserving (fun θ : ℝ ↦ 1 - θ)
      (volume.restrict (Set.Ioc (0 : ℝ) 1)) (volume.restrict (Set.Ioc (0 : ℝ) 1)) := by
  have hpre : (fun θ : ℝ ↦ 1 - θ) ⁻¹' Set.Ioc (0 : ℝ) 1 = Set.Ico 0 1 := by
    ext θ; simp only [Set.mem_preimage, Set.mem_Ioc, Set.mem_Ico]
    constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
  have hres := (volume.measurePreserving_sub_left (1 : ℝ)).restrict_preimage_emb
    (MeasurableEquiv.subLeft (1 : ℝ)).measurableEmbedding (Set.Ioc (0 : ℝ) 1)
  rwa [hpre, Measure.restrict_congr_set Ico_ae_eq_Ioc] at hres

private lemma ae_shift_sub_congr {s : ℝ} (hs0 : 0 ≤ s) {f₁ f₂ : ℝ → ℝ}
    (h : f₁ =ᵐ[volume.restrict (Set.Ioc 0 1)] f₂) :
    (fun θ ↦ if s ≤ θ then f₁ (θ - s) else 0) =ᵐ[volume.restrict (Set.Ioc 0 1)]
      (fun θ ↦ if s ≤ θ then f₂ (θ - s) else 0) := by
  have hpre : (fun θ : ℝ ↦ θ - s) ⁻¹' Set.Ioc (0 : ℝ) (1 - s) = Set.Ioc s 1 := by
    ext θ; simp only [Set.mem_preimage, Set.mem_Ioc]; constructor <;> intro ⟨h1, h2⟩ <;>
      constructor <;> linarith
  have hmp : MeasurePreserving (fun θ : ℝ ↦ θ - s)
      (volume.restrict (Set.Ioc s 1)) (volume.restrict (Set.Ioc 0 (1 - s))) := by
    rw [← hpre]; exact (measurePreserving_sub_right volume s).restrict_preimage_emb
      (MeasurableEquiv.subRight s).measurableEmbedding (Set.Ioc 0 (1 - s))
  have hcomp := hmp.quasiMeasurePreserving.ae_eq_comp
    (ae_mono (restrict_Ioc_le_local le_rfl (by linarith)) h)
  have hne : ∀ᵐ θ ∂volume.restrict (Set.Ioc (0 : ℝ) 1), θ ≠ s :=
    ae_restrict_of_ae (compl_mem_ae_iff.mpr (measure_singleton s))
  filter_upwards [ae_restrict_mem measurableSet_Ioc, hne,
    ae_restrict_of_ae ((ae_restrict_iff' measurableSet_Ioc).mp hcomp)] with θ hθ hneθ hc
  by_cases hle : s ≤ θ
  · simpa [hle] using hc ⟨lt_of_le_of_ne hle hneθ.symm, hθ.2⟩
  · simp [hle]

private lemma rightTranslation_eq_reflect_left (t : ℝ≥0) (x : UnitIntervalL2) :
    rightTranslationSemigroup t x =
      unitIntervalReflect (leftTranslationSemigroup t (unitIntervalReflect x)) := by
  apply Lp.ext
  have hL := (coeFn_leftTranslation t (unitIntervalReflect x)).trans
    (ae_shift_sub_congr t.coe_nonneg (coeFn_unitIntervalReflect x))
  filter_upwards [coeFn_rightTranslation t x,
    coeFn_unitIntervalReflect (leftTranslationSemigroup t (unitIntervalReflect x)),
    measurePreserving_one_sub_Ioc_local.quasiMeasurePreserving.ae_eq_comp hL] with θ h1 h2 h3
  simp only [Function.comp_apply] at h3; rw [h1, h2, h3]
  split_ifs <;> first | exact congrArg (x : ℝ → ℝ) (by ring) | linarith

private lemma sq_integrable_and_integral (z : UnitIntervalL2) :
    Integrable (fun θ ↦ (z θ) ^ 2) (volume.restrict (Set.Ioc (0 : ℝ) 1)) ∧
      ∫ θ in Set.Ioc (0 : ℝ) 1, (z θ) ^ 2 = ‖z‖ ^ 2 := by
  have hae : (fun θ ↦ ⟪z θ, z θ⟫) =ᵐ[volume.restrict (Set.Ioc (0 : ℝ) 1)] fun θ ↦ (z θ) ^ 2 :=
    .of_forall fun _ ↦ by simp only [RCLike.inner_apply, conj_trivial, sq]
  refine ⟨(L2.integrable_inner (𝕜 := ℝ) z z).congr hae, ?_⟩
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]; exact integral_congr_ae hae.symm

private lemma memLp_of_continuousOn_Icc {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc (0 : ℝ) 1)) :
    MemLp f 2 (volume.restrict (Set.Ioc 0 1)) := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  refine MemLp.of_bound ((hf.mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)
    C (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with θ hθ
          exact hC θ (Set.Ioc_subset_Icc_self hθ))

private lemma integrableOn_leftOrbit (g : UnitIntervalL2) :
    IntegrableOn
      (fun s : ℝ ↦ leftTranslationSemigroup.toStronglyContinuousSemigroup.realOperator s g)
      (Set.Ioc (0 : ℝ) 1) volume :=
  ((leftTranslationSemigroup.toStronglyContinuousSemigroup.continuous_realOperator_apply
    g).intervalIntegrable (0 : ℝ) 1).1

/-- Left Volterra primitive `(leftPrimitive g) θ = ∫ u in 0..θ, g u` of `g : UnitIntervalL2`. -/
def leftPrimitive (g : UnitIntervalL2) (θ : ℝ) : ℝ := ∫ u in (0 : ℝ)..θ, g u

theorem leftPrimitive_def (g : UnitIntervalL2) (θ : ℝ) :
    leftPrimitive g θ = ∫ u in (0 : ℝ)..θ, g u := by rw [leftPrimitive]

@[simp] theorem leftPrimitive_zero (g : UnitIntervalL2) : leftPrimitive g 0 = 0 := by
  rw [leftPrimitive_def, intervalIntegral.integral_same]

/-- `leftPrimitive g` is absolutely continuous on `[0, 1]`. -/
theorem absolutelyContinuousOnInterval_leftPrimitive (g : UnitIntervalL2) :
    AbsolutelyContinuousOnInterval (leftPrimitive g) 0 1 :=
  (intervalIntegrable_unitIntervalL2 g).absolutelyContinuousOnInterval_intervalIntegral
    (c := (0 : ℝ)) (by simp)

/-- `leftPrimitive g` is differentiable a.e. on `(0, 1]` with derivative `g`. -/
theorem ae_hasDerivAt_leftPrimitive (g : UnitIntervalL2) :
    ∀ᵐ θ ∂volume.restrict (Set.Ioc 0 1), HasDerivAt (leftPrimitive g) (g θ) θ := by
  rw [ae_restrict_iff' measurableSet_Ioc]
  filter_upwards [(intervalIntegrable_unitIntervalL2 g).ae_hasDerivAt_integral] with θ hθ hmem
  exact hθ (Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ Set.Ioc_subset_Icc_self hmem) 0 (by simp)

/-- Almost-everywhere classical derivative of `leftPrimitive g` equals `g`. -/
theorem deriv_leftPrimitive_ae_eq (g : UnitIntervalL2) :
    deriv (leftPrimitive g) =ᵐ[volume.restrict (Set.Ioc 0 1)] (g : ℝ → ℝ) := by
  filter_upwards [ae_hasDerivAt_leftPrimitive g] with θ hθ; exact hθ.deriv

/-- Bounded linear Volterra left-primitive operator `leftPrimitiveL2 : UnitIntervalL2 →L[ℝ]
UnitIntervalL2`, defined as the nilpotent orbit integral `∫ s in (0, 1], T(s) g` and acting
a.e. by `(leftPrimitiveL2 g) θ = ∫ u in 0..θ, g u`. -/
def leftPrimitiveL2 : UnitIntervalL2 →L[ℝ] UnitIntervalL2 :=
  LinearMap.mkContinuous
    { toFun := fun g ↦
        ∫ s in Set.Ioc (0 : ℝ) 1,
          leftTranslationSemigroup.toStronglyContinuousSemigroup.realOperator s g
      map_add' := fun g₁ g₂ ↦ by
        simp_rw [map_add]
        exact integral_add (integrableOn_leftOrbit g₁) (integrableOn_leftOrbit g₂)
      map_smul' := fun r g ↦ by simp_rw [map_smul, RingHom.id_apply]; exact integral_smul r _ }
    1
    (fun g ↦ by
      rw [one_mul]
      calc ‖∫ s in Set.Ioc (0 : ℝ) 1,
              leftTranslationSemigroup.toStronglyContinuousSemigroup.realOperator s g‖
          ≤ ∫ s in Set.Ioc (0 : ℝ) 1,
              ‖leftTranslationSemigroup.toStronglyContinuousSemigroup.realOperator s g‖ :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ _ in Set.Ioc (0 : ℝ) 1, ‖g‖ :=
            setIntegral_mono_on (integrableOn_leftOrbit g).norm
              (integrableOn_const (hs := measure_Ioc_lt_top.ne)) measurableSet_Ioc fun s _ ↦ by
                rw [StronglyContinuousSemigroup.realOperator_def]
                exact norm_leftTranslation_le s.toNNReal g
        _ = ‖g‖ := by rw [setIntegral_const_Ioc_local zero_le_one]; ring)

/-- **Nilpotent orbit-integral identity for `leftPrimitiveL2`**: for every `g : UnitIntervalL2`,
`leftPrimitiveL2 g = ∫ s in (0, 1], T(s) g` in `UnitIntervalL2`. -/
theorem leftPrimitiveL2_eq_integral_orbit (g : UnitIntervalL2) :
    leftPrimitiveL2 g =
      ∫ s in Set.Ioc (0 : ℝ) 1,
        leftTranslationSemigroup.toStronglyContinuousSemigroup.realOperator s g := by
  rw [leftPrimitiveL2]; rfl

/-- Operator norm bound `‖leftPrimitiveL2‖ ≤ 1`. -/
theorem norm_leftPrimitiveL2_le : ‖leftPrimitiveL2‖ ≤ 1 := by
  rw [leftPrimitiveL2]; exact LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- Pointwise a.e. representation of `leftPrimitiveL2`: `(leftPrimitiveL2 g) θ = ∫ u in 0..θ, g u`.
-/
theorem coeFn_leftPrimitiveL2 (g : UnitIntervalL2) :
    (leftPrimitiveL2 g : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioc 0 1)] leftPrimitive g := by
  have hmem : MemLp (leftPrimitive g) 2 (volume.restrict (Set.Ioc 0 1)) :=
    memLp_of_continuousOn_Icc (Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸
      (absolutelyContinuousOnInterval_leftPrimitive g).continuousOn)
  suffices hEq : leftPrimitiveL2 g = hmem.toLp (leftPrimitive g) by
    rw [hEq]; exact MemLp.coeFn_toLp hmem
  let S := leftTranslationSemigroup.toStronglyContinuousSemigroup
  let μ : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) 1)
  refine ext_inner_right ℝ fun y ↦ ?_
  rw [leftPrimitiveL2_eq_integral_orbit g, show ⟪∫ s in Set.Ioc (0 : ℝ) 1, S.realOperator s g, y⟫ =
      ∫ s in Set.Ioc (0 : ℝ) 1, ⟪S.realOperator s g, y⟫ from by
    simpa only [innerSL_apply_apply, real_inner_comm] using
      (ContinuousLinearMap.integral_comp_comm (innerSL ℝ y) (integrableOn_leftOrbit g)).symm]
  let gm : ℝ → ℝ := (Lp.aestronglyMeasurable g).mk g
  let ym : ℝ → ℝ := (Lp.aestronglyMeasurable y).mk y
  have hgm_ae : (g : ℝ → ℝ) =ᵐ[μ] gm := (Lp.aestronglyMeasurable g).ae_eq_mk
  have hym_ae : (y : ℝ → ℝ) =ᵐ[μ] ym := (Lp.aestronglyMeasurable y).ae_eq_mk
  let A : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 ≤ p.2}
  let F : ℝ → ℝ → ℝ := fun s θ ↦ A.indicator (fun p : ℝ × ℝ ↦ gm (p.2 - p.1) * ym p.2) (s, θ)
  have hF_meas : AEStronglyMeasurable (Function.uncurry F) (μ.prod μ) :=
    (((Lp.aestronglyMeasurable g).stronglyMeasurable_mk.measurable.comp
        (measurable_snd.sub measurable_fst)).mul
      ((Lp.aestronglyMeasurable y).stronglyMeasurable_mk.measurable.comp
        measurable_snd)).stronglyMeasurable.indicator
      (measurableSet_le measurable_fst measurable_snd) |>.aestronglyMeasurable
  have hslice_ae : ∀ s ∈ Set.Ioc (0 : ℝ) 1,
      F s =ᵐ[μ] fun θ ↦ (leftTranslationSemigroup s.toNNReal g : ℝ → ℝ) θ * (y : ℝ → ℝ) θ :=
    fun s hs ↦ by
      have hshift : (fun θ ↦ if s ≤ θ then gm (θ - s) else 0) =ᵐ[μ]
          (leftTranslationSemigroup s.toNNReal g : ℝ → ℝ) :=
        (ae_shift_sub_congr hs.1.le hgm_ae.symm).trans (by
          filter_upwards [coeFn_leftTranslation s.toNNReal g] with θ hθ
          rw [hθ, Real.coe_toNNReal s hs.1.le])
      filter_upwards [hshift, hym_ae] with θ h1 h2
      simp only [F, A, Set.indicator, Set.mem_ofPred_eq]
      split_ifs with hle <;> [rw [← h2, ← h1]; rw [← h1]] <;> simp [hle]
  have hslice_int : ∀ s ∈ Set.Ioc (0 : ℝ) 1, Integrable (F s) μ := fun s hs ↦
    (L2.integrable_inner (𝕜 := ℝ) (leftTranslationSemigroup s.toNNReal g) y).congr (by
      filter_upwards [hslice_ae s hs] with θ hθ
      rw [hθ, RCLike.inner_apply, conj_trivial, mul_comm])
  have hF_prod : Integrable (Function.uncurry F) (μ.prod μ) := by
    rw [integrable_prod_iff hF_meas]
    refine ⟨by filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs using hslice_int s hs,
      (integrable_const (‖g‖ ^ 2 + ‖y‖ ^ 2)).mono' hF_meas.norm.integral_prod_right' ?_⟩
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
    have h1 := sq_integrable_and_integral (leftTranslationSemigroup s.toNNReal g)
    have h2 := sq_integrable_and_integral y
    calc ∫ θ, ‖F s θ‖ ∂μ
        ≤ ∫ θ, (((leftTranslationSemigroup s.toNNReal g : ℝ → ℝ) θ) ^ 2 + ((y : ℝ → ℝ) θ) ^ 2)
            ∂μ := integral_mono_ae (hslice_int s hs).norm (h1.1.add h2.1) (by
          filter_upwards [hslice_ae s hs] with θ hθ
          rw [hθ, Real.norm_eq_abs, abs_mul]
          nlinarith [sq_abs ((leftTranslationSemigroup s.toNNReal g : ℝ → ℝ) θ),
            sq_abs ((y : ℝ → ℝ) θ),
            sq_nonneg (|(leftTranslationSemigroup s.toNNReal g : ℝ → ℝ) θ| - |(y : ℝ → ℝ) θ|)])
      _ = ‖leftTranslationSemigroup s.toNNReal g‖ ^ 2 + ‖y‖ ^ 2 := by
          rw [integral_add h1.1 h2.1, h1.2, h2.2]
      _ ≤ ‖g‖ ^ 2 + ‖y‖ ^ 2 := by gcongr; exact norm_leftTranslation_le _ _
  have hLHS : ∫ s in Set.Ioc (0 : ℝ) 1, ⟪S.realOperator s g, y⟫ = ∫ s, (∫ θ, F s θ ∂μ) ∂μ :=
    setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ by
      rw [S.realOperator_def, L2.inner_def]; refine integral_congr_ae ?_
      filter_upwards [hslice_ae s hs] with θ hθ
      rw [hθ, RCLike.inner_apply, conj_trivial, mul_comm]; rfl
  have hRHS : ∫ θ, (∫ s, F s θ ∂μ) ∂μ = ⟪hmem.toLp (leftPrimitive g), y⟫ := by
    rw [L2.inner_def]; refine integral_congr_ae ?_
    filter_upwards [MemLp.coeFn_toLp hmem, hym_ae, ae_restrict_mem measurableSet_Ioc]
      with θ h1 h2 hθ
    rw [RCLike.inner_apply, conj_trivial, h1, h2, mul_comm]
    have hinner : ∫ s, F s θ ∂μ = (∫ s in (0 : ℝ)..θ, gm (θ - s)) * ym θ := by
      rw [intervalIntegral.integral_of_le hθ.1.le, ← integral_mul_const,
        ← restrict_Ioc_inter_local le_rfl hθ.2]
      conv_rhs => rw [← integral_indicator measurableSet_Ioc]
      refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
      by_cases hle : s ≤ θ
      · simp [F, A, hle, Set.indicator_of_mem (show s ∈ Set.Ioc 0 θ from ⟨hs.1, hle⟩)]
      · simp [F, A, hle]
    rw [hinner, intervalIntegral.integral_comp_sub_left gm θ, sub_self, sub_zero, leftPrimitive_def,
      intervalIntegral_congr_ae_of_Ioc hθ.1.le (ae_mono (restrict_Ioc_le_local le_rfl hθ.2) hgm_ae)]
  exact hLHS.trans ((integral_integral_swap hF_prod).trans hRHS)

/-- Right Volterra primitive `(rightPrimitive g) θ = - ∫ u in θ..1, g u` of `g : UnitIntervalL2`. -/
def rightPrimitive (g : UnitIntervalL2) (θ : ℝ) : ℝ := - ∫ u in θ..(1 : ℝ), g u

theorem rightPrimitive_def (g : UnitIntervalL2) (θ : ℝ) :
    rightPrimitive g θ = - ∫ u in θ..(1 : ℝ), g u := by rw [rightPrimitive]

/-- Rewriting `rightPrimitive g θ` as the interval integral `∫ u in 1..θ, g u`. -/
theorem rightPrimitive_eq_integral_one (g : UnitIntervalL2) (θ : ℝ) :
    rightPrimitive g θ = ∫ u in (1 : ℝ)..θ, g u := by
  rw [rightPrimitive_def, intervalIntegral.integral_symm, neg_neg]

@[simp] theorem rightPrimitive_one (g : UnitIntervalL2) : rightPrimitive g 1 = 0 := by
  rw [rightPrimitive_def, intervalIntegral.integral_same, neg_zero]

/-- `rightPrimitive g` is absolutely continuous on `[0, 1]`. -/
theorem absolutelyContinuousOnInterval_rightPrimitive (g : UnitIntervalL2) :
    AbsolutelyContinuousOnInterval (rightPrimitive g) 0 1 := by
  rw [show rightPrimitive g = fun θ ↦ ∫ u in (1 : ℝ)..θ, g u from
    funext (rightPrimitive_eq_integral_one g)]
  exact (intervalIntegrable_unitIntervalL2 g).absolutelyContinuousOnInterval_intervalIntegral
    (c := (1 : ℝ)) (by simp)

/-- `rightPrimitive g` is differentiable a.e. on `(0, 1]` with derivative `g`. -/
theorem ae_hasDerivAt_rightPrimitive (g : UnitIntervalL2) :
    ∀ᵐ θ ∂volume.restrict (Set.Ioc 0 1), HasDerivAt (rightPrimitive g) (g θ) θ := by
  rw [show rightPrimitive g = fun θ ↦ ∫ u in (1 : ℝ)..θ, g u from
    funext (rightPrimitive_eq_integral_one g), ae_restrict_iff' measurableSet_Ioc]
  filter_upwards [(intervalIntegrable_unitIntervalL2 g).ae_hasDerivAt_integral] with θ hθ hmem
  exact hθ (Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ Set.Ioc_subset_Icc_self hmem) 1 (by simp)

/-- Almost-everywhere classical derivative of `rightPrimitive g` equals `g`. -/
theorem deriv_rightPrimitive_ae_eq (g : UnitIntervalL2) :
    deriv (rightPrimitive g) =ᵐ[volume.restrict (Set.Ioc 0 1)] (g : ℝ → ℝ) := by
  filter_upwards [ae_hasDerivAt_rightPrimitive g] with θ hθ; exact hθ.deriv

/-- Bounded linear Volterra right-primitive operator `rightPrimitiveL2 : UnitIntervalL2 →L[ℝ]
UnitIntervalL2`, defined via reflection duality as `- J ∘ leftPrimitiveL2 ∘ J` and acting a.e.
by `(rightPrimitiveL2 g) θ = - ∫ u in θ..1, g u`. -/
def rightPrimitiveL2 : UnitIntervalL2 →L[ℝ] UnitIntervalL2 :=
  - ((unitIntervalReflect.toLinearIsometry.toContinuousLinearMap.comp leftPrimitiveL2).comp
    unitIntervalReflect.toLinearIsometry.toContinuousLinearMap)

/-- Reflection conjugation identity: `J (leftPrimitiveL2 (J g)) = - rightPrimitiveL2 g`. -/
theorem unitIntervalReflect_leftPrimitiveL2_reflect (g : UnitIntervalL2) :
    unitIntervalReflect (leftPrimitiveL2 (unitIntervalReflect g)) = - rightPrimitiveL2 g := by
  rw [rightPrimitiveL2]; simp

private lemma rightPrimitiveL2_apply_eq (g : UnitIntervalL2) :
    rightPrimitiveL2 g = - unitIntervalReflect (leftPrimitiveL2 (unitIntervalReflect g)) := by
  rw [rightPrimitiveL2]; simp

/-- Pointwise a.e. representation of `rightPrimitiveL2`. -/
theorem coeFn_rightPrimitiveL2 (g : UnitIntervalL2) :
    (rightPrimitiveL2 g : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioc 0 1)] rightPrimitive g := by
  rw [rightPrimitiveL2_apply_eq]
  filter_upwards [Lp.coeFn_neg (unitIntervalReflect (leftPrimitiveL2 (unitIntervalReflect g))),
    coeFn_unitIntervalReflect (leftPrimitiveL2 (unitIntervalReflect g)),
    measurePreserving_one_sub_Ioc_local.quasiMeasurePreserving.ae_eq_comp
      (coeFn_leftPrimitiveL2 (unitIntervalReflect g)),
    ae_restrict_mem measurableSet_Ioc] with θ h1 h2 h3 hθ
  simp only [Pi.neg_apply, Function.comp_apply] at h1 h3
  rw [h1, h2, h3, rightPrimitive_def, leftPrimitive_def, neg_inj,
    intervalIntegral_congr_ae_of_Ioc (sub_nonneg.mpr hθ.2)
      (ae_mono (restrict_Ioc_le_local le_rfl (sub_le_self 1 hθ.1.le))
        (coeFn_unitIntervalReflect g)),
    intervalIntegral.integral_comp_sub_left (g : ℝ → ℝ) (1 : ℝ), sub_sub_cancel, sub_zero]

/-- Operator norm bound `‖rightPrimitiveL2‖ ≤ 1`. -/
theorem norm_rightPrimitiveL2_le : ‖rightPrimitiveL2‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun g ↦ by
    rw [one_mul, rightPrimitiveL2_apply_eq, norm_neg, unitIntervalReflect.norm_map]
    exact (leftPrimitiveL2.le_opNorm _).trans (by
      rw [unitIntervalReflect.norm_map]
      exact (mul_le_mul_of_nonneg_right norm_leftPrimitiveL2_le (norm_nonneg g)).trans_eq
        (one_mul _))

/-- **Nilpotent orbit-integral identity for `rightPrimitiveL2`**: for every `g : UnitIntervalL2`,
`rightPrimitiveL2 g = - ∫ s in (0, 1], T*(s) g` in `UnitIntervalL2`. -/
theorem rightPrimitiveL2_eq_neg_integral_orbit (g : UnitIntervalL2) :
    rightPrimitiveL2 g =
      - ∫ s in Set.Ioc (0 : ℝ) 1,
        rightTranslationSemigroup.toStronglyContinuousSemigroup.realOperator s g := by
  let S := leftTranslationSemigroup.toStronglyContinuousSemigroup
  let R := rightTranslationSemigroup.toStronglyContinuousSemigroup
  rw [rightPrimitiveL2_apply_eq, leftPrimitiveL2_eq_integral_orbit (unitIntervalReflect g)]
  congr 1
  change unitIntervalReflect.toLinearIsometry.toContinuousLinearMap
      (∫ s in Set.Ioc (0 : ℝ) 1, S.realOperator s (unitIntervalReflect g)) = _
  rw [← unitIntervalReflect.toLinearIsometry.toContinuousLinearMap.integral_comp_comm
    (integrableOn_leftOrbit (unitIntervalReflect g))]
  refine setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_
  change unitIntervalReflect (S.realOperator s (unitIntervalReflect g)) = R.realOperator s g
  rw [S.realOperator_def, R.realOperator_def]
  exact (rightTranslation_eq_reflect_left s.toNNReal g).symm

/-! ### 3. Exact generator domain and formula characterizations -/

private lemma nilpotent_generator_integral_orbit {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X] (S : StronglyContinuousSemigroup X) (h1 : S 1 = 0)
    (g : X) :
    S.generator ⟨∫ s in Set.Ioc (0 : ℝ) 1, S.realOperator s g, by
      rw [S.generator_domain]; exact S.integral_orbit_mem_domain g 1⟩ = -g := by
  rw [S.generator_integral_orbit g 1, S.realOperator_def,
    show (1 : ℝ).toNNReal = 1 by ext; simp, h1, zero_apply, zero_sub]

private lemma nilpotent_mem_domain_iff {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] (S : StronglyContinuousSemigroup X) (h1 : S 1 = 0) (x : X) :
    x ∈ S.domain ↔ ∃ g : X, x = ∫ s in Set.Ioc (0 : ℝ) 1, S.realOperator s g := by
  refine ⟨fun hx ↦ ?_, fun ⟨g, hg⟩ ↦ hg ▸ S.integral_orbit_mem_domain g 1⟩
  let z : X := S.generator ⟨x, by rw [S.generator_domain]; exact hx⟩
  have hftc := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le (zero_le_one : (0 : ℝ) ≤ 1)
    ((S.realOperator_continuousOn_Ici x).mono Set.Icc_subset_Ici_self)
    (fun u hu ↦ (S.realOperator_hasDerivWithinAt_map_generator ⟨x, hx⟩ hu.1.le).mono
      Set.Ioi_subset_Ici_self)
    ((S.continuous_realOperator_apply z).intervalIntegrable 0 1)
  rw [intervalIntegral.integral_of_le zero_le_one, S.realOperator_def,
    show (1 : ℝ).toNNReal = 1 by ext; simp, h1, zero_apply, S.realOperator_zero_apply,
    zero_sub] at hftc
  refine ⟨-z, ?_⟩
  have hneg : ∫ s in Set.Ioc (0 : ℝ) 1, S.realOperator s (-z) =
      - ∫ s in Set.Ioc (0 : ℝ) 1, S.realOperator s z := by
    simp_rw [map_neg]; exact integral_neg _
  rw [hneg, hftc, neg_neg]

private lemma eq_leftPrimitiveL2_of_ac {x : UnitIntervalL2} {f : ℝ → ℝ}
    (hf : AbsolutelyContinuousOnInterval f 0 1) (hf0 : f 0 = 0)
    (hxf : ∀ᵐ θ ∂volume.restrict (Set.Ioc 0 1), x θ = f θ)
    (hdf : MemLp (deriv f) 2 (volume.restrict (Set.Ioc 0 1))) :
    x = leftPrimitiveL2 (hdf.toLp (deriv f)) := by
  apply Lp.ext
  filter_upwards [hxf, coeFn_leftPrimitiveL2 (hdf.toLp (deriv f)),
    ae_restrict_mem measurableSet_Ioc] with θ h1 h2 hθ
  rw [h1, h2, leftPrimitive_def,
    intervalIntegral_congr_ae_of_Ioc hθ.1.le
      (ae_mono (restrict_Ioc_le_local le_rfl hθ.2) (MemLp.coeFn_toLp hdf)),
    (hf.mono (Set.uIcc_subset_uIcc Set.left_mem_uIcc
      (Set.Icc_subset_uIcc (Set.Ioc_subset_Icc_self hθ)))).integral_deriv_eq_sub, hf0, sub_zero]

private lemma eq_rightPrimitiveL2_of_ac {x : UnitIntervalL2} {f : ℝ → ℝ}
    (hf : AbsolutelyContinuousOnInterval f 0 1) (hf1 : f 1 = 0)
    (hxf : ∀ᵐ θ ∂volume.restrict (Set.Ioc 0 1), x θ = f θ)
    (hdf : MemLp (deriv f) 2 (volume.restrict (Set.Ioc 0 1))) :
    x = rightPrimitiveL2 (hdf.toLp (deriv f)) := by
  apply Lp.ext
  filter_upwards [hxf, coeFn_rightPrimitiveL2 (hdf.toLp (deriv f)),
    ae_restrict_mem measurableSet_Ioc] with θ h1 h2 hθ
  rw [h1, h2, rightPrimitive_def,
    intervalIntegral_congr_ae_of_Ioc hθ.2
      (ae_mono (restrict_Ioc_le_local hθ.1.le le_rfl) (MemLp.coeFn_toLp hdf)),
    (hf.mono (Set.uIcc_subset_uIcc (Set.Icc_subset_uIcc (Set.Ioc_subset_Icc_self hθ))
      Set.right_mem_uIcc)).integral_deriv_eq_sub, hf1, zero_sub, neg_neg]

/-- Every left Volterra primitive `leftPrimitiveL2 g` belongs to `D(A)`. -/
theorem leftPrimitiveL2_mem_leftTranslation_domain (g : UnitIntervalL2) :
    leftPrimitiveL2 g ∈ leftTranslationSemigroup.toStronglyContinuousSemigroup.domain := by
  rw [leftPrimitiveL2_eq_integral_orbit g]
  exact leftTranslationSemigroup.toStronglyContinuousSemigroup.integral_orbit_mem_domain g 1

/-- Action of the left-translation generator on a Volterra primitive: `A (leftPrimitiveL2 g) = -g`.
-/
theorem leftTranslation_generator_leftPrimitiveL2 (g : UnitIntervalL2) :
    leftTranslationSemigroup.toStronglyContinuousSemigroup.generator
      ⟨leftPrimitiveL2 g,
        leftTranslationSemigroup.toStronglyContinuousSemigroup.generator_domain.symm ▸
        leftPrimitiveL2_mem_leftTranslation_domain g⟩ = -g := by
  let S := leftTranslationSemigroup.toStronglyContinuousSemigroup
  exact (congrArg S.generator (Subtype.ext (leftPrimitiveL2_eq_integral_orbit g))).trans
    (nilpotent_generator_integral_orbit S (leftTranslationSemigroup_eq_zero_of_one_le le_rfl) g)

/-- **Primitive characterization of `D(A)`**: `x ∈ D(A)` iff `x = leftPrimitiveL2 g`. -/
theorem mem_leftTranslation_domain_iff_exists_leftPrimitiveL2 (x : UnitIntervalL2) :
    x ∈ leftTranslationSemigroup.toStronglyContinuousSemigroup.domain ↔
      ∃ g : UnitIntervalL2, x = leftPrimitiveL2 g := by
  rw [nilpotent_mem_domain_iff _ (leftTranslationSemigroup_eq_zero_of_one_le le_rfl)]
  simp_rw [leftPrimitiveL2_eq_integral_orbit]

/-- **Exact Sobolev/AC characterization of `D(A)`**: `x ∈ D(A)` iff `x` has an absolutely
continuous representative `f` on `[0, 1]` with `f 0 = 0` and `deriv f ∈ L²(0, 1)`. -/
theorem mem_leftTranslation_domain_iff (x : UnitIntervalL2) :
    x ∈ leftTranslationSemigroup.toStronglyContinuousSemigroup.domain ↔
      ∃ f : ℝ → ℝ, AbsolutelyContinuousOnInterval f 0 1 ∧ f 0 = 0 ∧
        (∀ᵐ θ ∂volume.restrict (Set.Ioc 0 1), x θ = f θ) ∧
        MemLp (deriv f) 2 (volume.restrict (Set.Ioc 0 1)) := by
  rw [mem_leftTranslation_domain_iff_exists_leftPrimitiveL2]
  exact ⟨fun ⟨g, hg⟩ ↦ hg ▸ ⟨leftPrimitive g, absolutelyContinuousOnInterval_leftPrimitive g,
      leftPrimitive_zero g, coeFn_leftPrimitiveL2 g,
      (Lp.memLp g).ae_eq (deriv_leftPrimitive_ae_eq g).symm⟩,
    fun ⟨f, hf, hf0, hxf, hdf⟩ ↦ ⟨hdf.toLp (deriv f), eq_leftPrimitiveL2_of_ac hf hf0 hxf hdf⟩⟩

/-- **Exact formula for the left-translation generator**: for `x ∈ D(A)` with AC representative `f`
satisfying `f 0 = 0` and `deriv f ∈ L²(0, 1)`, `A x = - (deriv f)` in `UnitIntervalL2`. -/
theorem leftTranslation_generator_eq_neg_deriv {x : UnitIntervalL2} {f : ℝ → ℝ}
    (hf : AbsolutelyContinuousOnInterval f 0 1) (hf0 : f 0 = 0)
    (hxf : ∀ᵐ θ ∂volume.restrict (Set.Ioc 0 1), x θ = f θ)
    (hdf : MemLp (deriv f) 2 (volume.restrict (Set.Ioc 0 1)))
    (hx : x ∈ leftTranslationSemigroup.toStronglyContinuousSemigroup.domain) :
    leftTranslationSemigroup.toStronglyContinuousSemigroup.generator
      ⟨x, leftTranslationSemigroup.toStronglyContinuousSemigroup.generator_domain.symm ▸ hx⟩ =
      -(hdf.toLp (deriv f)) := by
  let S := leftTranslationSemigroup.toStronglyContinuousSemigroup
  have hsub : (⟨x, S.generator_domain.symm ▸ hx⟩ : S.generator.domain) =
      ⟨leftPrimitiveL2 (hdf.toLp (deriv f)),
        S.generator_domain.symm ▸ leftPrimitiveL2_mem_leftTranslation_domain _⟩ :=
    Subtype.ext (eq_leftPrimitiveL2_of_ac hf hf0 hxf hdf)
  exact (congrArg S.generator hsub).trans (leftTranslation_generator_leftPrimitiveL2 _)

/-- Pointwise a.e. formula for the left-translation generator: `(A x) θ = - deriv f θ`. -/
theorem coeFn_leftTranslation_generator_eq_neg_deriv {x : UnitIntervalL2} {f : ℝ → ℝ}
    (hf : AbsolutelyContinuousOnInterval f 0 1) (hf0 : f 0 = 0)
    (hxf : ∀ᵐ θ ∂volume.restrict (Set.Ioc 0 1), x θ = f θ)
    (hdf : MemLp (deriv f) 2 (volume.restrict (Set.Ioc 0 1)))
    (hx : x ∈ leftTranslationSemigroup.toStronglyContinuousSemigroup.domain) :
    (leftTranslationSemigroup.toStronglyContinuousSemigroup.generator
      ⟨x, leftTranslationSemigroup.toStronglyContinuousSemigroup.generator_domain.symm ▸ hx⟩ :
      ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioc 0 1)] fun θ ↦ -deriv f θ := by
  rw [leftTranslation_generator_eq_neg_deriv hf hf0 hxf hdf hx]
  filter_upwards [Lp.coeFn_neg (hdf.toLp (deriv f)), MemLp.coeFn_toLp hdf] with θ h1 h2
  simp only [Pi.neg_apply] at h1; rw [h1, h2]

/-- Every right Volterra primitive `rightPrimitiveL2 g` belongs to `D(A*)`. -/
theorem rightPrimitiveL2_mem_rightTranslation_domain (g : UnitIntervalL2) :
    rightPrimitiveL2 g ∈ rightTranslationSemigroup.toStronglyContinuousSemigroup.domain := by
  rw [rightPrimitiveL2_eq_neg_integral_orbit g]
  exact rightTranslationSemigroup.toStronglyContinuousSemigroup.domain.neg_mem
    (rightTranslationSemigroup.toStronglyContinuousSemigroup.integral_orbit_mem_domain g 1)

/-- Action of the right-translation generator on a Volterra primitive:
`A* (rightPrimitiveL2 g) = g`. -/
theorem rightTranslation_generator_rightPrimitiveL2 (g : UnitIntervalL2) :
    rightTranslationSemigroup.toStronglyContinuousSemigroup.generator
      ⟨rightPrimitiveL2 g,
        rightTranslationSemigroup.toStronglyContinuousSemigroup.generator_domain.symm ▸
        rightPrimitiveL2_mem_rightTranslation_domain g⟩ = g := by
  let R := rightTranslationSemigroup.toStronglyContinuousSemigroup
  have heq : (⟨rightPrimitiveL2 g,
        R.generator_domain.symm ▸ rightPrimitiveL2_mem_rightTranslation_domain g⟩ :
        R.generator.domain) =
      - ⟨∫ s in Set.Ioc (0 : ℝ) 1, R.realOperator s g,
        R.generator_domain.symm ▸ R.integral_orbit_mem_domain g 1⟩ :=
    Subtype.ext (rightPrimitiveL2_eq_neg_integral_orbit g)
  rw [show R.generator ⟨rightPrimitiveL2 g, _⟩ = - R.generator ⟨_, _⟩ from
      (congrArg R.generator heq).trans (LinearPMap.map_neg _ _),
    nilpotent_generator_integral_orbit R (rightTranslationSemigroup_eq_zero_of_one_le le_rfl) g,
    neg_neg]

/-- **Primitive characterization of `D(A*)`**: `x ∈ D(A*)` iff `x = rightPrimitiveL2 g`. -/
theorem mem_rightTranslation_domain_iff_exists_rightPrimitiveL2 (x : UnitIntervalL2) :
    x ∈ rightTranslationSemigroup.toStronglyContinuousSemigroup.domain ↔
      ∃ g : UnitIntervalL2, x = rightPrimitiveL2 g := by
  rw [nilpotent_mem_domain_iff _ (rightTranslationSemigroup_eq_zero_of_one_le le_rfl)]
  refine ⟨fun ⟨g, hg⟩ ↦ ⟨-g, ?_⟩, fun ⟨g, hg⟩ ↦ ⟨-g, ?_⟩⟩
  · rw [rightPrimitiveL2_eq_neg_integral_orbit]; simp_rw [map_neg]; rw [integral_neg, neg_neg, hg]
  · rw [hg, rightPrimitiveL2_eq_neg_integral_orbit]; simp_rw [map_neg]; rw [integral_neg]

/-- **Exact Sobolev/AC characterization of `D(A*)`**: `x ∈ D(A*)` iff `x` has an absolutely
continuous representative `f` on `[0, 1]` with `f 1 = 0` and `deriv f ∈ L²(0, 1)`. -/
theorem mem_rightTranslation_domain_iff (x : UnitIntervalL2) :
    x ∈ rightTranslationSemigroup.toStronglyContinuousSemigroup.domain ↔
      ∃ f : ℝ → ℝ, AbsolutelyContinuousOnInterval f 0 1 ∧ f 1 = 0 ∧
        (∀ᵐ θ ∂volume.restrict (Set.Ioc 0 1), x θ = f θ) ∧
        MemLp (deriv f) 2 (volume.restrict (Set.Ioc 0 1)) := by
  rw [mem_rightTranslation_domain_iff_exists_rightPrimitiveL2]
  exact ⟨fun ⟨g, hg⟩ ↦ hg ▸ ⟨rightPrimitive g, absolutelyContinuousOnInterval_rightPrimitive g,
      rightPrimitive_one g, coeFn_rightPrimitiveL2 g,
      (Lp.memLp g).ae_eq (deriv_rightPrimitive_ae_eq g).symm⟩,
    fun ⟨f, hf, hf1, hxf, hdf⟩ ↦ ⟨hdf.toLp (deriv f), eq_rightPrimitiveL2_of_ac hf hf1 hxf hdf⟩⟩

/-- **Exact formula for the right-translation generator**: for `x ∈ D(A*)` with AC representative
`f` satisfying `f 1 = 0` and `deriv f ∈ L²(0, 1)`, `A* x = deriv f` in `UnitIntervalL2`. -/
theorem rightTranslation_generator_eq_deriv {x : UnitIntervalL2} {f : ℝ → ℝ}
    (hf : AbsolutelyContinuousOnInterval f 0 1) (hf1 : f 1 = 0)
    (hxf : ∀ᵐ θ ∂volume.restrict (Set.Ioc 0 1), x θ = f θ)
    (hdf : MemLp (deriv f) 2 (volume.restrict (Set.Ioc 0 1)))
    (hx : x ∈ rightTranslationSemigroup.toStronglyContinuousSemigroup.domain) :
    rightTranslationSemigroup.toStronglyContinuousSemigroup.generator
      ⟨x, rightTranslationSemigroup.toStronglyContinuousSemigroup.generator_domain.symm ▸ hx⟩ =
      hdf.toLp (deriv f) := by
  let R := rightTranslationSemigroup.toStronglyContinuousSemigroup
  have hsub : (⟨x, R.generator_domain.symm ▸ hx⟩ : R.generator.domain) =
      ⟨rightPrimitiveL2 (hdf.toLp (deriv f)),
        R.generator_domain.symm ▸ rightPrimitiveL2_mem_rightTranslation_domain _⟩ :=
    Subtype.ext (eq_rightPrimitiveL2_of_ac hf hf1 hxf hdf)
  exact (congrArg R.generator hsub).trans (rightTranslation_generator_rightPrimitiveL2 _)

/-- Pointwise a.e. formula for the right-translation generator: `(A* x) θ = deriv f θ`. -/
theorem coeFn_rightTranslation_generator_eq_deriv {x : UnitIntervalL2} {f : ℝ → ℝ}
    (hf : AbsolutelyContinuousOnInterval f 0 1) (hf1 : f 1 = 0)
    (hxf : ∀ᵐ θ ∂volume.restrict (Set.Ioc 0 1), x θ = f θ)
    (hdf : MemLp (deriv f) 2 (volume.restrict (Set.Ioc 0 1)))
    (hx : x ∈ rightTranslationSemigroup.toStronglyContinuousSemigroup.domain) :
    (rightTranslationSemigroup.toStronglyContinuousSemigroup.generator
      ⟨x, rightTranslationSemigroup.toStronglyContinuousSemigroup.generator_domain.symm ▸ hx⟩ :
      ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioc 0 1)] deriv f := by
  rw [rightTranslation_generator_eq_deriv hf hf1 hxf hdf hx]; exact MemLp.coeFn_toLp hdf

/-! ### 4. Boundary-condition sharpness witnesses -/

/-- The linear coordinate function `θ ↦ θ` as an element of `UnitIntervalL2`. -/
def idL2 : UnitIntervalL2 := (memLp_of_continuousOn_Icc continuousOn_id).toLp (fun θ : ℝ ↦ θ)

/-- Pointwise a.e. equality for `idL2`. -/
theorem coeFn_idL2 : (idL2 : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioc 0 1)] fun θ ↦ θ := by
  rw [idL2]; exact MemLp.coeFn_toLp (memLp_of_continuousOn_Icc continuousOn_id)

/-- `idL2` is the left Volterra primitive of `unitIntervalConstOne`. -/
theorem idL2_eq_leftPrimitiveL2_constOne : idL2 = leftPrimitiveL2 unitIntervalConstOne := by
  apply Lp.ext
  filter_upwards [coeFn_idL2, coeFn_leftPrimitiveL2 unitIntervalConstOne,
    ae_restrict_mem measurableSet_Ioc] with θ h1 h2 hθ
  rw [h1, h2, leftPrimitive_def,
    intervalIntegral_congr_ae_of_Ioc hθ.1.le
      (ae_mono (restrict_Ioc_le_local le_rfl hθ.2) coeFn_unitIntervalConstOne),
    intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one]

/-- `idL2` belongs to `D(A)` (since `f(θ) = θ` satisfies `f(0) = 0`). -/
theorem idL2_mem_leftTranslation_domain :
    idL2 ∈ leftTranslationSemigroup.toStronglyContinuousSemigroup.domain :=
  idL2_eq_leftPrimitiveL2_constOne ▸ leftPrimitiveL2_mem_leftTranslation_domain unitIntervalConstOne

/-- Boundary-condition sharpness witness: `idL2 ∉ D(A*)` because `f(θ) = θ` has `f(1) = 1 ≠ 0`. -/
theorem idL2_notMem_rightTranslation_domain :
    idL2 ∉ rightTranslationSemigroup.toStronglyContinuousSemigroup.domain := fun hx ↦ by
  obtain ⟨f, hf, hf1, hxf, -⟩ := (mem_rightTranslation_domain_iff idL2).mp hx
  have h1 := eqOn_Icc_of_ae_eq_Ioc zero_lt_one (coeFn_idL2.symm.trans hxf) continuousOn_id
    (Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ hf.continuousOn)
    (⟨zero_le_one, le_rfl⟩ : (1 : ℝ) ∈ Set.Icc 0 1)
  linarith

/-- The reversed linear function `θ ↦ 1 - θ` as an element of `UnitIntervalL2`. -/
def oneSubIdL2 : UnitIntervalL2 :=
  (memLp_of_continuousOn_Icc (continuous_const.sub continuous_id).continuousOn).toLp
    (fun θ : ℝ ↦ 1 - θ)

/-- Pointwise a.e. equality for `oneSubIdL2`. -/
theorem coeFn_oneSubIdL2 :
    (oneSubIdL2 : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioc 0 1)] fun θ ↦ 1 - θ := by
  rw [oneSubIdL2]
  exact MemLp.coeFn_toLp
    (memLp_of_continuousOn_Icc (continuous_const.sub continuous_id).continuousOn)

/-- `oneSubIdL2` is the unit-interval reflection of `idL2`. -/
theorem oneSubIdL2_eq_unitIntervalReflect_idL2 : oneSubIdL2 = unitIntervalReflect idL2 := by
  apply Lp.ext
  filter_upwards [coeFn_oneSubIdL2, coeFn_unitIntervalReflect idL2,
    measurePreserving_one_sub_Ioc_local.quasiMeasurePreserving.ae_eq_comp coeFn_idL2]
    with θ h1 h2 h3
  simp only [Function.comp_apply] at h3; rw [h1, h2, h3]

/-- `oneSubIdL2` is the right Volterra primitive of `-unitIntervalConstOne`. -/
theorem oneSubIdL2_eq_rightPrimitiveL2_neg_constOne :
    oneSubIdL2 = rightPrimitiveL2 (-unitIntervalConstOne) := by
  have href : unitIntervalReflect unitIntervalConstOne = unitIntervalConstOne := by
    apply Lp.ext
    filter_upwards [coeFn_unitIntervalReflect unitIntervalConstOne, coeFn_unitIntervalConstOne,
      measurePreserving_one_sub_Ioc_local.quasiMeasurePreserving.ae_eq_comp
        coeFn_unitIntervalConstOne] with θ h1 h2 h3
    simp only [Function.comp_apply] at h3; rw [h1, h2, h3]
  rw [oneSubIdL2_eq_unitIntervalReflect_idL2, idL2_eq_leftPrimitiveL2_constOne, map_neg,
    ← href, unitIntervalReflect_leftPrimitiveL2_reflect, href]

/-- `oneSubIdL2` belongs to `D(A*)` (since `f(θ) = 1 - θ` satisfies `f(1) = 0`). -/
theorem oneSubIdL2_mem_rightTranslation_domain :
    oneSubIdL2 ∈ rightTranslationSemigroup.toStronglyContinuousSemigroup.domain :=
  oneSubIdL2_eq_rightPrimitiveL2_neg_constOne ▸
    rightPrimitiveL2_mem_rightTranslation_domain (-unitIntervalConstOne)

/-- Boundary-condition sharpness witness: `oneSubIdL2 ∉ D(A)` because `f(θ) = 1 - θ` has
`f(0) = 1 ≠ 0`. -/
theorem oneSubIdL2_notMem_leftTranslation_domain :
    oneSubIdL2 ∉ leftTranslationSemigroup.toStronglyContinuousSemigroup.domain := fun hx ↦ by
  obtain ⟨f, hf, hf0, hxf, -⟩ := (mem_leftTranslation_domain_iff oneSubIdL2).mp hx
  have h0 := eqOn_Icc_of_ae_eq_Ioc zero_lt_one (coeFn_oneSubIdL2.symm.trans hxf)
    (continuous_const.sub continuous_id).continuousOn
    (Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ hf.continuousOn)
    (⟨le_rfl, zero_le_one⟩ : (0 : ℝ) ∈ Set.Icc 0 1)
  linarith

/-! ### 5. Interior $H^1(\varepsilon, 1 - \varepsilon)$ linear-ramp extension -/

/-- **Interior $H^1(\varepsilon, 1 - \varepsilon)$ linear-ramp extension**: for `0 < ε < 1 / 2` and
any `h : IntervalL2 ε (1 - ε)` admitting an absolutely continuous representative `f` on
`[ε, 1 - ε]` with `deriv f ∈ L²(ε, 1 - ε)`, there exists `x : UnitIntervalL2` lying simultaneously
in `D(A)` and `D(A*)` whose restriction to `(ε, 1 - ε]` equals `h`. -/
theorem exists_mem_domains_subintervalRestrict_eq {ε : ℝ} (hε : 0 < ε) (hε_half : ε < 1 / 2)
    (h : IntervalL2 ε (1 - ε)) {f : ℝ → ℝ} (hf : AbsolutelyContinuousOnInterval f ε (1 - ε))
    (hhf : ∀ᵐ θ ∂volume.restrict (Set.Ioc ε (1 - ε)), h θ = f θ)
    (hdf : MemLp (deriv f) 2 (volume.restrict (Set.Ioc ε (1 - ε)))) :
    ∃ x : UnitIntervalL2,
      x ∈ leftTranslationSemigroup.toStronglyContinuousSemigroup.domain ∧
      x ∈ rightTranslationSemigroup.toStronglyContinuousSemigroup.domain ∧
      subintervalRestrict hε.le (by linarith) x = h := by
  have hε_lt : ε < 1 - ε := by linarith
  have h1m_lt : 1 - ε < 1 := by linarith
  let g : ℝ → ℝ := fun u ↦ (Set.Ioc (0 : ℝ) ε).indicator (fun _ ↦ f ε / ε) u +
    (Set.Ioc ε (1 - ε)).indicator (deriv f) u +
    (Set.Ioc (1 - ε) 1).indicator (fun _ ↦ -(f (1 - ε) / ε)) u
  have hg2_mem : MemLp ((Set.Ioc ε (1 - ε)).indicator (deriv f)) 2
      (volume.restrict (Set.Ioc 0 1)) := by
    rw [memLp_indicator_iff_restrict measurableSet_Ioc.nullMeasurableSet,
      restrict_Ioc_inter_local hε.le (by linarith)]; exact hdf
  have hg_mem : MemLp g 2 (volume.restrict (Set.Ioc 0 1)) :=
    (((memLp_const _).indicator measurableSet_Ioc.nullMeasurableSet).add hg2_mem).add
      ((memLp_const _).indicator measurableSet_Ioc.nullMeasurableSet)
  let gL2 : UnitIntervalL2 := hg_mem.toLp g
  have hI : ∀ {u v : ℝ}, u ∈ Set.Icc (0 : ℝ) 1 → v ∈ Set.Icc (0 : ℝ) 1 →
      IntervalIntegrable g volume u v := fun hu hv ↦
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr
      (hg_mem.integrable one_le_two)).mono_set
        (Set.uIcc_subset_uIcc (Set.Icc_subset_uIcc hu) (Set.Icc_subset_uIcc hv))
  have hint_0_ε : ∫ u in (0 : ℝ)..ε, g u = f ε := by
    rw [intervalIntegral.integral_of_le hε.le,
      setIntegral_congr_fun measurableSet_Ioc (g := fun _ ↦ f ε / ε) fun u hu ↦ by
        simp [g, Set.indicator_of_mem hu,
          Set.indicator_of_notMem (show u ∉ Set.Ioc ε (1 - ε) from fun h' ↦ not_lt_of_ge hu.2 h'.1),
          Set.indicator_of_notMem (show u ∉ Set.Ioc (1 - ε) 1 from
            fun h' ↦ not_lt_of_ge (hu.2.trans hε_lt.le) h'.1)],
      setIntegral_const_Ioc_local hε.le, sub_zero, mul_div_cancel₀ _ hε.ne']
  have hint_0_θ : ∀ θ ∈ Set.Icc ε (1 - ε), ∫ u in (0 : ℝ)..θ, g u = f θ := fun θ hθ ↦ by
    have hεθ : ∫ u in ε..θ, g u = f θ - f ε := by
      rw [intervalIntegral.integral_of_le hθ.1,
        setIntegral_congr_fun measurableSet_Ioc (g := deriv f) fun u hu ↦ by
          simp [g, Set.indicator_of_notMem (show u ∉ Set.Ioc (0 : ℝ) ε from
              fun h' ↦ not_lt_of_ge h'.2 hu.1),
            Set.indicator_of_mem (show u ∈ Set.Ioc ε (1 - ε) from ⟨hu.1, hu.2.trans hθ.2⟩),
            Set.indicator_of_notMem (show u ∉ Set.Ioc (1 - ε) 1 from
              fun h' ↦ not_lt_of_ge (hu.2.trans hθ.2) h'.1)],
        ← intervalIntegral.integral_of_le hθ.1]
      exact (hf.mono (Set.uIcc_subset_uIcc Set.left_mem_uIcc
        (Set.Icc_subset_uIcc hθ))).integral_deriv_eq_sub
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      (hI ⟨le_rfl, zero_le_one⟩ ⟨hε.le, by linarith⟩)
      (hI ⟨hε.le, by linarith⟩ ⟨hε.le.trans hθ.1, hθ.2.trans h1m_lt.le⟩)
    rw [← hadd, hint_0_ε, hεθ]; ring
  have hint_0_1 : ∫ u in (0 : ℝ)..(1 : ℝ), g u = 0 := by
    have h1m : ∫ u in (1 - ε)..(1 : ℝ), g u = - f (1 - ε) := by
      rw [intervalIntegral.integral_of_le h1m_lt.le,
        setIntegral_congr_fun measurableSet_Ioc (g := fun _ ↦ -(f (1 - ε) / ε)) fun u hu ↦ by
          simp [g, Set.indicator_of_notMem (show u ∉ Set.Ioc (0 : ℝ) ε from
              fun h' ↦ not_lt_of_ge (h'.2.trans hε_lt.le) hu.1),
            Set.indicator_of_notMem (show u ∉ Set.Ioc ε (1 - ε) from
              fun h' ↦ not_lt_of_ge h'.2 hu.1),
            Set.indicator_of_mem hu],
        setIntegral_const_Ioc_local h1m_lt.le, show (1 : ℝ) - (1 - ε) = ε by ring,
        mul_neg, mul_div_cancel₀ _ hε.ne']
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      (hI ⟨le_rfl, zero_le_one⟩ ⟨by linarith, h1m_lt.le⟩)
      (hI ⟨by linarith, h1m_lt.le⟩ ⟨zero_le_one, le_rfl⟩)
    rw [← hadd, hint_0_θ (1 - ε) ⟨hε_lt.le, le_rfl⟩, h1m, add_neg_cancel]
  refine ⟨leftPrimitiveL2 gL2, leftPrimitiveL2_mem_leftTranslation_domain gL2, ?_, ?_⟩
  · have hEqR : leftPrimitiveL2 gL2 = rightPrimitiveL2 gL2 := by
      apply Lp.ext
      filter_upwards [coeFn_leftPrimitiveL2 gL2, coeFn_rightPrimitiveL2 gL2,
        ae_restrict_mem measurableSet_Ioc] with θ h1 h2 hθ
      rw [h1, h2, leftPrimitive_def, rightPrimitive_def]
      have htot := intervalIntegral.integral_add_adjacent_intervals
        ((intervalIntegrable_unitIntervalL2 gL2).mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc
          (Set.Icc_subset_uIcc (Set.Ioc_subset_Icc_self hθ))))
        ((intervalIntegrable_unitIntervalL2 gL2).mono_set
          (Set.uIcc_subset_uIcc (Set.Icc_subset_uIcc (Set.Ioc_subset_Icc_self hθ))
            Set.right_mem_uIcc))
      have htot0 : ∫ u in (0 : ℝ)..(1 : ℝ), (gL2 : ℝ → ℝ) u = 0 := by
        rw [intervalIntegral_congr_ae_of_Ioc zero_le_one (MemLp.coeFn_toLp hg_mem), hint_0_1]
      linarith
    rw [hEqR]; exact rightPrimitiveL2_mem_rightTranslation_domain gL2
  · apply Lp.ext
    filter_upwards [coeFn_subintervalRestrict hε.le (by linarith) (leftPrimitiveL2 gL2),
      ae_mono (restrict_Ioc_le_local hε.le (by linarith)) (coeFn_leftPrimitiveL2 gL2),
      hhf, ae_restrict_mem measurableSet_Ioc] with θ h1 h2 h3 hθ
    rw [h1, h2, h3, leftPrimitive_def,
      intervalIntegral_congr_ae_of_Ioc (hε.le.trans hθ.1.le)
        (ae_mono (restrict_Ioc_le_local le_rfl (hθ.2.trans h1m_lt.le)) (MemLp.coeFn_toLp hg_mem)),
      hint_0_θ θ (Set.Ioc_subset_Icc_self hθ)]

/-- Interior $H^1(\varepsilon, 1 - \varepsilon)$ extension into `D(A)` preserving restriction to
`IntervalL2 ε (1 - ε)`. -/
theorem exists_mem_leftTranslation_domain_subintervalRestrict_eq {ε : ℝ} (hε : 0 < ε)
    (hε_half : ε < 1 / 2) (h : IntervalL2 ε (1 - ε)) {f : ℝ → ℝ}
    (hf : AbsolutelyContinuousOnInterval f ε (1 - ε))
    (hhf : ∀ᵐ θ ∂volume.restrict (Set.Ioc ε (1 - ε)), h θ = f θ)
    (hdf : MemLp (deriv f) 2 (volume.restrict (Set.Ioc ε (1 - ε)))) :
    ∃ x : UnitIntervalL2,
      x ∈ leftTranslationSemigroup.toStronglyContinuousSemigroup.domain ∧
      subintervalRestrict hε.le (by linarith) x = h := by
  obtain ⟨x, hxL, -, hres⟩ := exists_mem_domains_subintervalRestrict_eq hε hε_half h hf hhf hdf
  exact ⟨x, hxL, hres⟩

end PaperLib.Semigroups

end
