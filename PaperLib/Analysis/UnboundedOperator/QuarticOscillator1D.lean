/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.MagneticSchrodinger.ComplexSobolev
public import PaperLib.Analysis.MagneticSchrodinger.Diamagnetic
public import PaperLib.Analysis.MagneticSchrodinger.FormOperator

import PaperLib.Analysis.MagneticSchrodinger.HarmonicOscillator
import PaperLib.Analysis.Sobolev.RealLine
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# One-Dimensional Quartic Anharmonic Oscillator Operator

Constructs the quartic Sobolev form domain
`QuarticW12 = W^{1,2}(ℝ; ℂ) ∩ L²(ℝ, x⁴ dx; ℂ)`, establishes its Hilbert-space structure,
continuous embedding into `ConfinedW12 ℝ`, dense compact `L²(ℝ; ℂ)` embedding, and
the coercive Hermitian sesquilinear form
`q_{m,λ}(u, v) = (2 m)⁻¹ ∫ ⟪u', v'⟫ + λ ∫ x⁴ conj(u(x)) v(x) dx`.

Using the Kato first representation theorem (`formOperator`), we construct the
self-adjoint one-dimensional quartic Schrödinger operator
`quarticOscillator1D m lam` with dense domain, explicit positive spectral lower bound
`(1 / 2) * min ((4 * m)⁻¹) lam`, compact resolvent, and classical differential operator
identification `-(2 m)⁻¹ u'' + λ x⁴ u` on compactly supported `C²` functions.

All results are proved under standard Lean axioms.

## Main declarations

- `MagneticSchrodinger.quarticW12Submodule`, `MagneticSchrodinger.QuarticW12`,
  `MagneticSchrodinger.isClosed_quarticW12Submodule`: quartic Sobolev form domain.
- `MagneticSchrodinger.QuarticW12.toComplexW12`, `MagneticSchrodinger.QuarticW12.quarticWeight`,
  `MagneticSchrodinger.QuarticW12.toLp`, `MagneticSchrodinger.QuarticW12.toConfinedW12`,
  `MagneticSchrodinger.QuarticW12.isCompactOperator_toLp`,
  `MagneticSchrodinger.QuarticW12.denseRange_toLp`,
  `MagneticSchrodinger.QuarticW12.ofRealW1p`, `MagneticSchrodinger.QuarticW12.ofTestFunction`:
  canonical projections, embeddings, compactness, and density.
- `MagneticSchrodinger.quarticForm`, `MagneticSchrodinger.quarticForm_herm`,
  `MagneticSchrodinger.quarticForm_re_eq`, `MagneticSchrodinger.quarticForm_re_eq_integral`,
  `MagneticSchrodinger.quarticForm_lower_bound`, `MagneticSchrodinger.isSesqCoercive_quarticForm`:
  quartic energy sesquilinear form, explicit lower bound, and coercivity.
- `MagneticSchrodinger.quarticOscillator1D`,
  `MagneticSchrodinger.isSelfAdjoint_quarticOscillator1D`,
  `MagneticSchrodinger.dense_quarticOscillator1D_domain`,
  `MagneticSchrodinger.hasLowerBound_quarticOscillator1D`,
  `MagneticSchrodinger.hasCompactResolvent_quarticOscillator1D`,
  `MagneticSchrodinger.mem_quarticOscillator1D_domain_of_contDiff_compactSupport`,
  `MagneticSchrodinger.quarticOscillator1D_apply_of_contDiff_compactSupport`:
  self-adjoint 1D quartic oscillator operator, spectral properties, and classical action.
- `MagneticSchrodinger.exists_nonzero_quarticW12`,
  `MagneticSchrodinger.exists_not_mem_quarticW12Submodule`: positive and negative witnesses.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ComplexConjugate Distributions ENNReal InnerProductSpace LinearPMap Topology

namespace MagneticSchrodinger

private theorem ae_of_ae_restrict_top_real {p : ℝ → Prop}
    (h : ∀ᵐ x ∂(volume : Measure ℝ).restrict (⊤ : Opens ℝ), p x) :
    ∀ᵐ x ∂(volume : Measure ℝ), p x := by
  rwa [Opens.coe_top, Measure.restrict_univ] at h

private theorem aeEq_of_aeEq_restrict_top_real {F : Type*} {f g : ℝ → F}
    (h : f =ᵐ[(volume : Measure ℝ).restrict (⊤ : Opens ℝ)] g) :
    f =ᵐ[(volume : Measure ℝ)] g := by
  rwa [Opens.coe_top, Measure.restrict_univ] at h

private theorem memLp_of_restrict_top_real {F : Type*} [NormedAddCommGroup F] {g : ℝ → F}
    (h : MemLp g 2 ((volume : Measure ℝ).restrict (⊤ : Opens ℝ))) :
    MemLp g 2 (volume : Measure ℝ) := by
  rwa [Opens.coe_top, Measure.restrict_univ] at h

private theorem setIntegral_top_real {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ → F} :
    ∫ x in ((⊤ : Opens ℝ) : Set ℝ), f x ∂(volume : Measure ℝ) = ∫ x, f x ∂(volume : Measure ℝ) := by
  rw [Opens.coe_top, setIntegral_univ]

private def lpTopRealₗᵢ :
    Lp ℂ 2 ((volume : Measure ℝ).restrict (⊤ : Opens ℝ)) →ₗᵢ[ℂ]
      Lp ℂ 2 (volume : Measure ℝ) where
  toFun f := (memLp_of_restrict_top_real (Lp.memLp f)).toLp (f : ℝ → ℂ)
  map_add' f g := by
    apply Lp.ext
    filter_upwards [(memLp_of_restrict_top_real (Lp.memLp (f + g))).coeFn_toLp,
      (memLp_of_restrict_top_real (Lp.memLp f)).coeFn_toLp,
      (memLp_of_restrict_top_real (Lp.memLp g)).coeFn_toLp,
      Lp.coeFn_add ((memLp_of_restrict_top_real (Lp.memLp f)).toLp _)
        ((memLp_of_restrict_top_real (Lp.memLp g)).toLp _),
      aeEq_of_aeEq_restrict_top_real (Lp.coeFn_add f g)] with x hfg hf hg ha1 ha2
    rw [hfg, ha1, Pi.add_apply, hf, hg, ha2, Pi.add_apply]
  map_smul' c f := by
    apply Lp.ext
    filter_upwards [(memLp_of_restrict_top_real (Lp.memLp (c • f))).coeFn_toLp,
      (memLp_of_restrict_top_real (Lp.memLp f)).coeFn_toLp,
      Lp.coeFn_smul c ((memLp_of_restrict_top_real (Lp.memLp f)).toLp _),
      aeEq_of_aeEq_restrict_top_real (Lp.coeFn_smul c f)] with x hcf hf hs1 hs2
    rw [RingHom.id_apply, hcf, hs1, Pi.smul_apply, hf, hs2, Pi.smul_apply]
  norm_map' f := by
    change ‖(memLp_of_restrict_top_real (Lp.memLp f)).toLp (f : ℝ → ℂ)‖ = ‖f‖
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← Lp.integral_norm_sq_eq_norm_sq,
      ← Lp.integral_norm_sq_eq_norm_sq, setIntegral_top_real]
    exact integral_congr_ae ((memLp_of_restrict_top_real (Lp.memLp f)).coeFn_toLp.mono
      fun x hx ↦ by dsimp only; rw [hx])

private theorem coeFn_lpTopRealₗᵢ (f : Lp ℂ 2 ((volume : Measure ℝ).restrict (⊤ : Opens ℝ))) :
    (lpTopRealₗᵢ f : ℝ → ℂ) =ᵐ[volume] (f : ℝ → ℂ) :=
  (memLp_of_restrict_top_real (Lp.memLp f)).coeFn_toLp

/-! ### Section 1: Quartic Sobolev Form Domain `QuarticW12` -/

/-- The closed complex subspace of `WithLp 2 (ComplexW12 volume ⊤ × Lp ℂ 2 volume)` consisting of
pairs `(u, w)` with `w(x) = x² · u(x)` almost everywhere on `ℝ`. -/
def quarticW12Submodule :
    Submodule ℂ (WithLp 2 (ComplexW12 (volume : Measure ℝ) ⊤ × Lp ℂ 2 (volume : Measure ℝ))) where
  carrier := { p | ((WithLp.snd p : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) =ᵐ[volume]
    fun x ↦ ((x ^ 2 : ℝ) : ℂ) * ComplexW12.toLp (WithLp.fst p) x }
  zero_mem' := by
    filter_upwards [Lp.coeFn_zero ℂ 2 (volume : Measure ℝ),
      aeEq_of_aeEq_restrict_top_real
        (Lp.coeFn_zero ℂ 2 ((volume : Measure ℝ).restrict (⊤ : Opens ℝ)))] with x h1 h2
    change (0 : Lp ℂ 2 (volume : Measure ℝ)) x =
      ((x ^ 2 : ℝ) : ℂ) * ComplexW12.toLp (0 : ComplexW12 (volume : Measure ℝ) ⊤) x
    rw [map_zero, h1, h2]
    simp only [Pi.zero_apply, mul_zero]
  add_mem' {p q} hp hq := by
    filter_upwards [hp, hq, Lp.coeFn_add (WithLp.snd p) (WithLp.snd q),
      aeEq_of_aeEq_restrict_top_real
        (Lp.coeFn_add (ComplexW12.toLp (WithLp.fst p)) (ComplexW12.toLp (WithLp.fst q)))]
      with x hpx hqx ha1 ha2
    change (WithLp.snd p + WithLp.snd q : Lp ℂ 2 (volume : Measure ℝ)) x =
      ((x ^ 2 : ℝ) : ℂ) * ComplexW12.toLp (WithLp.fst p + WithLp.fst q) x
    rw [map_add, ha1, ha2, Pi.add_apply, Pi.add_apply, hpx, hqx, mul_add]
  smul_mem' c {p} hp := by
    filter_upwards [hp, Lp.coeFn_smul c (WithLp.snd p),
      aeEq_of_aeEq_restrict_top_real (Lp.coeFn_smul c (ComplexW12.toLp (WithLp.fst p)))]
      with x hpx hs1 hs2
    change (c • WithLp.snd p : Lp ℂ 2 (volume : Measure ℝ)) x =
      ((x ^ 2 : ℝ) : ℂ) * ComplexW12.toLp (c • WithLp.fst p) x
    rw [map_smul, hs1, hs2, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, hpx]; ring

/-- The quartic-confined 1D complex Sobolev space `W^{1,2}(ℝ; ℂ) ∩ L²(ℝ, x⁴ dx; ℂ)`. -/
abbrev QuarticW12 := quarticW12Submodule

@[simp]
theorem mem_quarticW12Submodule_iff
    {p : WithLp 2 (ComplexW12 (volume : Measure ℝ) ⊤ × Lp ℂ 2 (volume : Measure ℝ))} :
    p ∈ quarticW12Submodule ↔
      ((WithLp.snd p : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) =ᵐ[volume]
        fun x ↦ ((x ^ 2 : ℝ) : ℂ) * ComplexW12.toLp (WithLp.fst p) x := Iff.rfl

/-- `quarticW12Submodule` is closed in `WithLp 2 (ComplexW12 volume ⊤ × Lp ℂ 2 volume)`. -/
theorem isClosed_quarticW12Submodule :
    IsClosed (quarticW12Submodule :
      Set (WithLp 2 (ComplexW12 (volume : Measure ℝ) ⊤ × Lp ℂ 2 (volume : Measure ℝ)))) := by
  rw [← isSeqClosed_iff_isClosed]; intro pn p hmem hlim
  rw [SetLike.mem_coe, mem_quarticW12Submodule_iff]
  have h1 : Tendsto (fun n ↦ ComplexW12.toLp (WithLp.fst (pn n))) atTop
      (𝓝 (ComplexW12.toLp (WithLp.fst p))) :=
    (ComplexW12.toLp.continuous.comp
      (WithLp.prodContinuousLinearEquiv 2 ℂ _ _).continuous.fst).continuousAt.tendsto.comp hlim
  have h2 : Tendsto (fun n ↦ WithLp.snd (pn n)) atTop (𝓝 (WithLp.snd p)) :=
    (WithLp.prodContinuousLinearEquiv 2 ℂ _ _).continuous.snd.continuousAt.tendsto.comp hlim
  obtain ⟨ns, hns, hns1⟩ := (tendstoInMeasure_of_tendsto_Lp h1).exists_seq_tendsto_ae
  obtain ⟨ms, hms, hms2⟩ :=
    (tendstoInMeasure_of_tendsto_Lp (h2.comp hns.tendsto_atTop)).exists_seq_tendsto_ae
  have hall : ∀ᵐ x ∂(volume : Measure ℝ), ∀ k,
      WithLp.snd (pn (ns (ms k))) x =
        ((x ^ 2 : ℝ) : ℂ) * ComplexW12.toLp (WithLp.fst (pn (ns (ms k)))) x :=
    ae_all_iff.2 fun k ↦ mem_quarticW12Submodule_iff.1 (hmem (ns (ms k)))
  filter_upwards [(ae_of_ae_restrict_top_real hns1).mono fun x hx ↦ hx.comp hms.tendsto_atTop,
    hms2, hall] with x hx1 hx2 hxk
  exact tendsto_nhds_unique hx2 ((hx1.const_mul ((x ^ 2 : ℝ) : ℂ)).congr fun k ↦ (hxk k).symm)

namespace QuarticW12

instance : CompleteSpace QuarticW12 := isClosed_quarticW12Submodule.completeSpace_coe

instance : SecondCountableTopology QuarticW12 := by
  have _ : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨ENNReal.ofNat_ne_top⟩
  have _ : SecondCountableTopology
      (WithLp 2 (ComplexW12 (volume : Measure ℝ) ⊤ × Lp ℂ 2 (volume : Measure ℝ))) :=
    (WithLp.prodContinuousLinearEquiv 2 ℂ (ComplexW12 (volume : Measure ℝ) ⊤)
      (Lp ℂ 2 (volume : Measure ℝ))).toHomeomorph.isInducing.secondCountableTopology
  exact Topology.IsInducing.subtypeVal.secondCountableTopology

instance : SeparableSpace QuarticW12 := inferInstance

/-- Projection `QuarticW12 →L[ℂ] ComplexW12 volume ⊤`. -/
def toComplexW12 : QuarticW12 →L[ℂ] ComplexW12 (volume : Measure ℝ) ⊤ :=
  (ContinuousLinearMap.fst ℂ _ _).comp
    ((WithLp.prodContinuousLinearEquiv 2 ℂ _ _).toContinuousLinearMap.comp
      quarticW12Submodule.subtypeL)

/-- Projection `QuarticW12 →L[ℂ] Lp ℂ 2 volume` extracting `x ↦ x² · u(x)`. -/
def quarticWeight : QuarticW12 →L[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
  (ContinuousLinearMap.snd ℂ _ _).comp
    ((WithLp.prodContinuousLinearEquiv 2 ℂ _ _).toContinuousLinearMap.comp
      quarticW12Submodule.subtypeL)

/-- The canonical embedding `QuarticW12 →L[ℂ] Lp ℂ 2 volume`. -/
def toLp : QuarticW12 →L[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
  lpTopRealₗᵢ.toContinuousLinearMap.comp (ComplexW12.toLp.comp toComplexW12)

theorem toComplexW12_apply (u : QuarticW12) : toComplexW12 u = WithLp.fst u.1 := (rfl)

theorem quarticWeight_apply (u : QuarticW12) : quarticWeight u = WithLp.snd u.1 := (rfl)

/-- Almost-everywhere identification of `QuarticW12.toLp u` with
`ComplexW12.toLp (toComplexW12 u)`. -/
theorem toLp_apply_ae (u : QuarticW12) :
    (toLp u : ℝ → ℂ) =ᵐ[volume] (ComplexW12.toLp (toComplexW12 u) : ℝ → ℂ) :=
  coeFn_lpTopRealₗᵢ _

/-- Almost-everywhere identity `(quarticWeight u)(x) = x² · (toLp u)(x)`. -/
theorem quarticWeight_ae (u : QuarticW12) :
    (quarticWeight u : ℝ → ℂ) =ᵐ[volume] fun x ↦ ((x ^ 2 : ℝ) : ℂ) * toLp u x := by
  filter_upwards [mem_quarticW12Submodule_iff.1 u.2, toLp_apply_ae u] with x h1 h2
  rw [quarticWeight_apply, h1, h2, toComplexW12_apply]

/-- The squared norm on `QuarticW12` is `‖toComplexW12 u‖² + ‖quarticWeight u‖²`. -/
theorem norm_sq_eq (u : QuarticW12) : ‖u‖ ^ 2 = ‖toComplexW12 u‖ ^ 2 + ‖quarticWeight u‖ ^ 2 := by
  simpa [toComplexW12_apply, quarticWeight_apply] using WithLp.prod_norm_sq_eq_of_L2 u.1

private theorem memLp_abs_mul_toLp (u : QuarticW12) :
    MemLp (fun x : ℝ ↦ (‖x‖ : ℂ) * ComplexW12.toLp (toComplexW12 u) x) 2
      (volume : Measure ℝ) := by
  have hm : AEStronglyMeasurable (fun x : ℝ ↦ (‖x‖ : ℂ) * ComplexW12.toLp (toComplexW12 u) x)
      (volume : Measure ℝ) :=
    (Complex.continuous_ofReal.comp continuous_norm).aestronglyMeasurable.mul
      (memLp_of_restrict_top_real
        (Lp.memLp (ComplexW12.toLp (toComplexW12 u)))).aestronglyMeasurable
  refine MemLp.of_le ((Lp.memLp (toLp u)).norm.add (Lp.memLp (quarticWeight u)).norm) hm ?_
  filter_upwards [toLp_apply_ae u, quarticWeight_ae u] with x htl hqw
  rw [← htl, Pi.add_apply, hqw, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg (r := ‖x‖) (norm_nonneg x),
    Real.norm_of_nonneg (r := x ^ 2) (sq_nonneg x),
    Real.norm_of_nonneg (r := ‖toLp u x‖ + x ^ 2 * ‖toLp u x‖) (by positivity)]
  have hx : ‖x‖ ≤ 1 + x ^ 2 := by
    rw [Real.norm_eq_abs]
    nlinarith [sq_nonneg (|x| - 1), sq_abs x]
  nlinarith [norm_nonneg (toLp u x)]

private def toConfinedW12Fun (u : QuarticW12) : ConfinedW12 ℝ :=
  ⟨WithLp.toLp 2 (toComplexW12 u, (memLp_abs_mul_toLp u).toLp _), by
    rw [mem_confinedW12Submodule_iff]
    filter_upwards [(memLp_abs_mul_toLp u).coeFn_toLp] with x hx
    simp only [WithLp.toLp_fst, WithLp.toLp_snd, hx]⟩

/-- Continuous complex-linear embedding `QuarticW12 →L[ℂ] ConfinedW12 ℝ`, using `|x| ≤ 1 + x²`. -/
def toConfinedW12 : QuarticW12 →L[ℂ] ConfinedW12 ℝ :=
  LinearMap.mkContinuous
    { toFun := toConfinedW12Fun
      map_add' := fun u v ↦ by
        apply Subtype.ext; apply (WithLp.ext_iff _).2
        refine Prod.ext (map_add toComplexW12 u v) (Lp.ext ?_)
        filter_upwards [(memLp_abs_mul_toLp (u + v)).coeFn_toLp,
          (memLp_abs_mul_toLp u).coeFn_toLp, (memLp_abs_mul_toLp v).coeFn_toLp,
          Lp.coeFn_add ((memLp_abs_mul_toLp u).toLp _) ((memLp_abs_mul_toLp v).toLp _),
          aeEq_of_aeEq_restrict_top_real (Lp.coeFn_add (ComplexW12.toLp (toComplexW12 u))
            (ComplexW12.toLp (toComplexW12 v)))] with x huv hu hv ha1 ha2
        change ((memLp_abs_mul_toLp (u + v)).toLp _) x =
          (((memLp_abs_mul_toLp u).toLp _) + ((memLp_abs_mul_toLp v).toLp _)) x
        rw [huv, ha1, Pi.add_apply, hu, hv, map_add, map_add, ha2, Pi.add_apply, mul_add]
      map_smul' := fun c u ↦ by
        apply Subtype.ext; apply (WithLp.ext_iff _).2
        refine Prod.ext (map_smul toComplexW12 c u) (Lp.ext ?_)
        filter_upwards [(memLp_abs_mul_toLp (c • u)).coeFn_toLp,
          (memLp_abs_mul_toLp u).coeFn_toLp,
          Lp.coeFn_smul c ((memLp_abs_mul_toLp u).toLp _),
          aeEq_of_aeEq_restrict_top_real
            (Lp.coeFn_smul c (ComplexW12.toLp (toComplexW12 u)))] with x hcu hu hs1 hs2
        change ((memLp_abs_mul_toLp (c • u)).toLp _) x =
          (c • ((memLp_abs_mul_toLp u).toLp _)) x
        rw [hcu, hs1, Pi.smul_apply, hu, map_smul, map_smul, hs2, Pi.smul_apply,
          smul_eq_mul, smul_eq_mul]; ring }
    2 fun u ↦ by
      simp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), mul_pow, ConfinedW12.norm_sq_eq,
        norm_sq_eq]
      have hfst : ConfinedW12.toComplexW12 (toConfinedW12Fun u) = toComplexW12 u :=
        ConfinedW12.toComplexW12_apply _
      have hwt : ‖ConfinedW12.weightMul (toConfinedW12Fun u)‖ ^ 2 ≤
          ‖toLp u‖ ^ 2 + ‖quarticWeight u‖ ^ 2 := by
        rw [← Lp.integral_norm_sq_eq_norm_sq, ← Lp.integral_norm_sq_eq_norm_sq,
          ← Lp.integral_norm_sq_eq_norm_sq,
          ← integral_add (Lp.memLp (toLp u)).norm.integrable_sq
            (Lp.memLp (quarticWeight u)).norm.integrable_sq]
        refine integral_mono_ae (Lp.memLp _).norm.integrable_sq
          ((Lp.memLp (toLp u)).norm.integrable_sq.add
            (Lp.memLp (quarticWeight u)).norm.integrable_sq) ?_
        filter_upwards [(memLp_abs_mul_toLp u).coeFn_toLp, toLp_apply_ae u,
          quarticWeight_ae u] with x hwm htl hqw
        rw [ConfinedW12.weightMul_apply]
        change ‖((memLp_abs_mul_toLp u).toLp _) x‖ ^ 2 ≤ _
        rw [hwm, ← htl, hqw, norm_mul, norm_mul, Complex.norm_real,
          Complex.norm_real, norm_norm, Real.norm_eq_abs (x ^ 2),
          abs_of_nonneg (sq_nonneg x), mul_pow, mul_pow, Real.norm_eq_abs x, sq_abs]
        nlinarith [sq_nonneg (x ^ 2 - 1), sq_nonneg ‖toLp u x‖]
      have hlp_le : ‖toLp u‖ ^ 2 ≤ ‖toComplexW12 u‖ ^ 2 := by
        have h1 : ‖toLp u‖ = ‖ComplexW12.toLp (toComplexW12 u)‖ := lpTopRealₗᵢ.norm_map _
        rw [h1]
        exact pow_le_pow_left₀ (norm_nonneg _) (ComplexW12.norm_toLp_le (toComplexW12 u)) 2
      rw [hfst]
      nlinarith [sq_nonneg ‖toComplexW12 u‖, sq_nonneg ‖quarticWeight u‖]

/-- Compatibility of `toConfinedW12` with the `L²(ℝ; ℂ)` embeddings. -/
theorem toLp_toConfinedW12 (u : QuarticW12) : ConfinedW12.toLp (toConfinedW12 u) = toLp u := by
  apply Lp.ext
  filter_upwards [ConfinedW12.toLp_apply_ae (toConfinedW12 u), toLp_apply_ae u] with x h1 h2
  have hfst : ConfinedW12.toComplexW12 (toConfinedW12 u) = toComplexW12 u :=
    ConfinedW12.toComplexW12_apply _
  rw [h1, hfst, h2]

/-- The canonical embedding `QuarticW12.toLp` is injective. -/
theorem toLp_injective : Function.Injective toLp := by
  intro u v h
  have h1 : toComplexW12 u = toComplexW12 v := ComplexW12.toLp_injective (lpTopRealₗᵢ.injective h)
  have h2 : quarticWeight u = quarticWeight v := by
    apply Lp.ext
    filter_upwards [quarticWeight_ae u, quarticWeight_ae v] with x hu hv
    rw [hu, hv, h]
  exact Subtype.ext ((WithLp.ext_iff _).2 (Prod.ext h1 h2))

/-- **Quartic Rellich compactness**: `QuarticW12.toLp : QuarticW12 →L[ℂ] L²(ℝ; ℂ)` is a compact
operator. -/
theorem isCompactOperator_toLp : IsCompactOperator toLp := by
  have hcomp : toLp = (ConfinedW12.toLp (E := ℝ)).comp toConfinedW12 :=
    ContinuousLinearMap.ext fun u ↦ (toLp_toConfinedW12 u).symm
  rw [hcomp, ContinuousLinearMap.coe_comp]
  exact ConfinedW12.isCompactOperator_toLp.comp_clm toConfinedW12

/-- Embed a real Sobolev function `u ∈ W^{1,2}(ℝ)` with `x² u ∈ L²(ℝ; ℂ)` into `QuarticW12`. -/
def ofRealW1p (u : TauCeti.W1p (volume : Measure ℝ) ⊤ 2)
    (hw : MemLp (fun x : ℝ ↦ ((x ^ 2 : ℝ) : ℂ) * ((TauCeti.W1p.value u x : ℝ) : ℂ)) 2
      (volume : Measure ℝ)) : QuarticW12 :=
  ⟨WithLp.toLp 2 (ComplexW12.ofRealW1p u, hw.toLp _), by
    rw [mem_quarticW12Submodule_iff]
    have h0 : TauCeti.W1p.value (0 : TauCeti.W1p (volume : Measure ℝ) ⊤ 2) = 0 := by
      rw [← TauCeti.W1p.valueL_apply, map_zero]
    filter_upwards [hw.coeFn_toLp,
      ae_of_ae_restrict_top_real (ComplexW12.toLp_apply_ae (ComplexW12.ofRealW1p u)),
      aeEq_of_aeEq_restrict_top_real
        (Lp.coeFn_zero ℝ 2 ((volume : Measure ℝ).restrict (⊤ : Opens ℝ)))] with x hwx htl hz
    simp only [WithLp.toLp_fst, WithLp.toLp_snd, hwx, htl, ComplexW12.rePart_apply,
      ComplexW12.imPart_apply, ComplexW12.re_ofRealW1p, ComplexW12.im_ofRealW1p, h0, hz,
      Pi.zero_apply, Complex.ofReal_zero, mul_zero, add_zero]⟩

@[simp]
theorem toComplexW12_ofRealW1p (u : TauCeti.W1p (volume : Measure ℝ) ⊤ 2)
    (hw : MemLp (fun x : ℝ ↦ ((x ^ 2 : ℝ) : ℂ) * ((TauCeti.W1p.value u x : ℝ) : ℂ)) 2
      (volume : Measure ℝ)) :
    toComplexW12 (ofRealW1p u hw) = ComplexW12.ofRealW1p u := (rfl)

/-- Pointwise almost-everywhere `L²` value of `ofRealW1p`. -/
theorem toLp_ofRealW1p_ae (u : TauCeti.W1p (volume : Measure ℝ) ⊤ 2)
    (hw : MemLp (fun x : ℝ ↦ ((x ^ 2 : ℝ) : ℂ) * ((TauCeti.W1p.value u x : ℝ) : ℂ)) 2
      (volume : Measure ℝ)) :
    (toLp (ofRealW1p u hw) : ℝ → ℂ) =ᵐ[volume] fun x ↦ (TauCeti.W1p.value u x : ℂ) := by
  have h0 : TauCeti.W1p.value (0 : TauCeti.W1p (volume : Measure ℝ) ⊤ 2) = 0 := by
    rw [← TauCeti.W1p.valueL_apply, map_zero]
  filter_upwards [toLp_apply_ae (ofRealW1p u hw),
    ae_of_ae_restrict_top_real (ComplexW12.toLp_apply_ae (ComplexW12.ofRealW1p u)),
    aeEq_of_aeEq_restrict_top_real
      (Lp.coeFn_zero ℝ 2 ((volume : Measure ℝ).restrict (⊤ : Opens ℝ)))] with x h1 h2 hz
  rw [h1, toComplexW12_ofRealW1p, h2, ComplexW12.rePart_apply, ComplexW12.imPart_apply,
    ComplexW12.re_ofRealW1p, ComplexW12.im_ofRealW1p, h0, hz, Pi.zero_apply,
    Complex.ofReal_zero, mul_zero, add_zero]

/-- Pointwise almost-everywhere quartic weight of `ofRealW1p`. -/
theorem quarticWeight_ofRealW1p_ae (u : TauCeti.W1p (volume : Measure ℝ) ⊤ 2)
    (hw : MemLp (fun x : ℝ ↦ ((x ^ 2 : ℝ) : ℂ) * ((TauCeti.W1p.value u x : ℝ) : ℂ)) 2
      (volume : Measure ℝ)) :
    (quarticWeight (ofRealW1p u hw) : ℝ → ℂ) =ᵐ[volume]
      fun x ↦ ((x ^ 2 : ℝ) : ℂ) * (TauCeti.W1p.value u x : ℂ) := by
  filter_upwards [quarticWeight_ae (ofRealW1p u hw), toLp_ofRealW1p_ae u hw] with x h1 h2
  rw [h1, h2]

/-- Embed a real test function `φ : 𝓓(⊤, ℝ)` into `QuarticW12`. -/
def ofTestFunction (φ : 𝓓((⊤ : Opens ℝ), ℝ)) : QuarticW12 :=
  have hmem : MemLp (fun x : ℝ ↦ ((x ^ 2 : ℝ) : ℂ) * (φ x : ℂ)) 2 (volume : Measure ℝ) :=
    ((Complex.continuous_ofReal.comp (continuous_id.pow 2)).mul
      (Complex.continuous_ofReal.comp φ.continuous)).memLp_of_hasCompactSupport
      (φ.hasCompactSupport.comp_left Complex.ofReal_zero |>.mul_left)
  ⟨WithLp.toLp 2 (ComplexW12.ofTestFunction volume ⊤ φ, hmem.toLp _), by
    rw [mem_quarticW12Submodule_iff]
    filter_upwards [hmem.coeFn_toLp,
      ComplexW12.toLp_ofTestFunction_top_ae (μ := (volume : Measure ℝ)) φ] with x hm hx
    simp only [WithLp.toLp_fst, WithLp.toLp_snd, hm, hx]⟩

@[simp]
theorem toComplexW12_ofTestFunction (φ : 𝓓((⊤ : Opens ℝ), ℝ)) :
    toComplexW12 (ofTestFunction φ) = ComplexW12.ofTestFunction volume ⊤ φ := (rfl)

/-- Pointwise almost-everywhere `L²` value of `ofTestFunction`. -/
theorem toLp_ofTestFunction_ae (φ : 𝓓((⊤ : Opens ℝ), ℝ)) :
    (toLp (ofTestFunction φ) : ℝ → ℂ) =ᵐ[volume] fun x ↦ (φ x : ℂ) := by
  filter_upwards [toLp_apply_ae (ofTestFunction φ),
    ComplexW12.toLp_ofTestFunction_top_ae (μ := (volume : Measure ℝ)) φ] with x h1 h2
  rw [h1, toComplexW12_ofTestFunction, h2]

/-- The canonical embedding `QuarticW12.toLp` has dense range in `Lp ℂ 2 volume`. -/
theorem denseRange_toLp : DenseRange toLp := by
  change Dense (Set.range toLp)
  rw [← ContinuousLinearMap.coe_coe, ← LinearMap.coe_range,
    Submodule.dense_iff_topologicalClosure_eq_top, Submodule.topologicalClosure_eq_top_iff,
    Submodule.eq_bot_iff]
  intro f hf
  have hf_top : MemLp (f : ℝ → ℂ) 2 ((volume : Measure ℝ).restrict (⊤ : Opens ℝ)) := by
    simpa [Opens.coe_top, Measure.restrict_univ] using Lp.memLp f
  have hzero := ComplexW12.ae_eq_zero_of_forall_testFunction_inner_eq_zero (f := hf_top.toLp f)
    fun φ ↦ by
      have h0 : ⟪toLp (ofTestFunction φ), f⟫_ℂ = 0 := hf _ ⟨ofTestFunction φ, rfl⟩
      rw [← h0, L2.inner_def, L2.inner_def, setIntegral_top_real]
      refine integral_congr_ae ?_
      filter_upwards [aeEq_of_aeEq_restrict_top_real hf_top.coeFn_toLp,
        toLp_apply_ae (ofTestFunction φ)] with x hx1 hx2
      rw [hx1, hx2, toComplexW12_ofTestFunction]
  apply Lp.ext
  filter_upwards [ae_of_ae_restrict_top_real hzero,
    aeEq_of_aeEq_restrict_top_real hf_top.coeFn_toLp,
    Lp.coeFn_zero ℂ 2 (volume : Measure ℝ)] with x h1 h2 h3
  rw [← h2, h1, h3]; rfl

end QuarticW12

/-! ### Section 2: Quartic Energy Sesquilinear Form `quarticForm` -/

/-- The 1D quartic anharmonic oscillator sesquilinear form
`q_{m,λ}(u, v) = (2 m)⁻¹ ∫ ⟪u', v'⟫ + λ ∫ x⁴ conj(u(x)) v(x) dx` on `QuarticW12`. -/
def quarticForm (m lam : ℝ) : QuarticW12 →L⋆[ℂ] QuarticW12 →L[ℂ] ℂ :=
  ((2 * m)⁻¹ : ℂ) •
      ((ContinuousLinearMap.toSesqForm QuarticW12.toComplexW12).comp QuarticW12.toComplexW12 -
        (ContinuousLinearMap.toSesqForm QuarticW12.toLp).comp QuarticW12.toLp) +
    (lam : ℂ) •
      ((ContinuousLinearMap.toSesqForm QuarticW12.quarticWeight).comp QuarticW12.quarticWeight)

/-- Unfolding identity for `quarticForm`. -/
theorem quarticForm_def (m lam : ℝ) :
    quarticForm m lam =
      ((2 * m)⁻¹ : ℂ) •
          ((ContinuousLinearMap.toSesqForm QuarticW12.toComplexW12).comp QuarticW12.toComplexW12 -
            (ContinuousLinearMap.toSesqForm QuarticW12.toLp).comp QuarticW12.toLp) +
        (lam : ℂ) •
          ((ContinuousLinearMap.toSesqForm QuarticW12.quarticWeight).comp
            QuarticW12.quarticWeight) := (rfl)

private theorem inner_toLp_quarticW12 (u v : QuarticW12) :
    ⟪QuarticW12.toLp u, QuarticW12.toLp v⟫_ℂ =
      ⟪ComplexW12.toLp (QuarticW12.toComplexW12 u),
        ComplexW12.toLp (QuarticW12.toComplexW12 v)⟫_ℂ :=
  lpTopRealₗᵢ.inner_map_map _ _

/-- Evaluation formula for `quarticForm` in terms of `magneticForm 0` and `quarticWeight`. -/
theorem quarticForm_apply (m lam : ℝ) (u v : QuarticW12) :
    quarticForm m lam u v =
      ((2 * m)⁻¹ : ℂ) *
          magneticForm 0 (QuarticW12.toComplexW12 u) (QuarticW12.toComplexW12 v) +
        (lam : ℂ) * ⟪QuarticW12.quarticWeight u, QuarticW12.quarticWeight v⟫_ℂ := by
  rw [quarticForm_def]
  simp only [add_apply, smul_apply, sub_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.toSesqForm_apply_coe, innerSL_apply_apply, smul_eq_mul,
    inner_toLp_quarticW12, inner_complexW12_sub_toLp]

/-- `quarticForm m lam` is Hermitian for all real parameters `m` and `lam`. -/
theorem quarticForm_herm (m lam : ℝ) (u v : QuarticW12) :
    starRingEnd ℂ (quarticForm m lam u v) = quarticForm m lam v u := by
  rw [quarticForm_def]
  simp only [add_apply, smul_apply, sub_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.toSesqForm_apply_coe, innerSL_apply_apply, smul_eq_mul,
    map_add, map_mul, map_sub, map_inv₀, map_ofNat, Complex.conj_ofReal, inner_conj_symm]

private theorem magneticEnergy_zero_eq_norm_grads (u : ComplexW12 (volume : Measure ℝ) ⊤) :
    magneticEnergy 0 u = ‖ComplexW12.reGrad u‖ ^ 2 + ‖ComplexW12.imGrad u‖ ^ 2 := by
  rw [magneticEnergy_def, ← Lp.integral_norm_sq_eq_norm_sq, ← Lp.integral_norm_sq_eq_norm_sq,
    ← integral_add (Lp.memLp (ComplexW12.reGrad u)).norm.integrable_sq
      (Lp.memLp (ComplexW12.imGrad u)).norm.integrable_sq]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  simp [magneticGradNormSq_def, magGradRe_def, magGradIm_def]

/-- Real-part quadratic form identity for `quarticForm m lam`. -/
theorem quarticForm_re_eq (m lam : ℝ) (u : QuarticW12) :
    (quarticForm m lam u u).re =
      (2 * m)⁻¹ *
          (‖ComplexW12.reGrad (QuarticW12.toComplexW12 u)‖ ^ 2 +
            ‖ComplexW12.imGrad (QuarticW12.toComplexW12 u)‖ ^ 2) +
        lam * ‖QuarticW12.quarticWeight u‖ ^ 2 := by
  rw [quarticForm_apply, magneticForm_self, magneticEnergy_zero_eq_norm_grads]
  have hcoeff : ((2 * m)⁻¹ : ℂ) = (((2 * m)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
  have hinner : (⟪QuarticW12.quarticWeight u, QuarticW12.quarticWeight u⟫_ℂ).re =
      ‖QuarticW12.quarticWeight u‖ ^ 2 := by
    simpa only [RCLike.re_to_complex] using
      (InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) (QuarticW12.quarticWeight u)).symm
  rw [hcoeff, ← Complex.ofReal_mul, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, hinner]

/-- Integral representation of the real part of `quarticForm m lam u u`. -/
theorem quarticForm_re_eq_integral (m lam : ℝ) (u : QuarticW12) :
    (quarticForm m lam u u).re =
      (2 * m)⁻¹ *
          (∫ x : ℝ,
            (ComplexW12.reGrad (QuarticW12.toComplexW12 u) x ^ 2 +
              ComplexW12.imGrad (QuarticW12.toComplexW12 u) x ^ 2)) +
        lam * ∫ x : ℝ, x ^ 4 * ‖QuarticW12.toLp u x‖ ^ 2 := by
  rw [quarticForm_re_eq, ← Lp.integral_norm_sq_eq_norm_sq, ← Lp.integral_norm_sq_eq_norm_sq,
    ← Lp.integral_norm_sq_eq_norm_sq,
    ← integral_add (Lp.memLp (ComplexW12.reGrad (QuarticW12.toComplexW12 u))).norm.integrable_sq
      (Lp.memLp (ComplexW12.imGrad (QuarticW12.toComplexW12 u))).norm.integrable_sq,
    setIntegral_top_real]
  congr 1
  · congr 1
    refine integral_congr_ae ?_
    filter_upwards with x
    simp [Real.norm_eq_abs, sq_abs]
  · congr 1
    refine integral_congr_ae ?_
    filter_upwards [QuarticW12.quarticWeight_ae u] with x hx
    rw [hx, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg x), mul_pow]
    ring

/-- Nonnegativity of `quarticForm m lam` for `m > 0` and `lam > 0`. -/
theorem quarticForm_nonneg {m lam : ℝ} (hm : 0 < m) (hlam : 0 < lam) (u : QuarticW12) :
    0 ≤ (quarticForm m lam u u).re := by
  rw [quarticForm_re_eq]; positivity

private theorem real_quartic_l2_bound (w : TauCeti.W1p (volume : Measure ℝ) ⊤ 2)
    (hw : Integrable (fun x : ℝ ↦ x ^ 4 * (TauCeti.W1p.value w x) ^ 2) (volume : Measure ℝ)) :
    (1 / 2 : ℝ) * ‖TauCeti.W1p.value w‖ ^ 2 ≤
      2 * ‖TauCeti.W1p.gradient w‖ ^ 2 +
        ∫ x : ℝ, x ^ 4 * (TauCeti.W1p.value w x) ^ 2 ∂(volume : Measure ℝ) := by
  have hint_w : Integrable (fun x : ℝ ↦ (TauCeti.W1p.value w x) ^ 2) (volume : Measure ℝ) := by
    simpa [Real.norm_eq_abs, sq_abs] using
      (memLp_of_restrict_top_real (Lp.memLp (TauCeti.W1p.value w))).norm.integrable_sq
  have hnorm_w : ‖TauCeti.W1p.value w‖ ^ 2 =
      ∫ x : ℝ, (TauCeti.W1p.value w x) ^ 2 ∂(volume : Measure ℝ) := by
    rw [← Lp.integral_norm_sq_eq_norm_sq, setIntegral_top_real]
    exact integral_congr_ae (ae_of_all _ fun x ↦ by simp [Real.norm_eq_abs, sq_abs])
  have hsplit := integral_add_compl measurableSet_Icc (s := Icc (-1 : ℝ) 1) hint_w
  have hinner : ∫ x in Icc (-1 : ℝ) 1, (TauCeti.W1p.value w x) ^ 2 ≤
      (1 / 2 : ℝ) * ‖TauCeti.W1p.value w‖ ^ 2 + 2 * ‖TauCeti.W1p.gradient w‖ ^ 2 := by
    have hae : (fun x : ℝ ↦ (TauCeti.W1p.value w x) ^ 2) =ᵐ[volume.restrict (Icc (-1 : ℝ) 1)]
        fun x : ℝ ↦ (TauCeti.W1p.realLineEval w x) ^ 2 := by
      filter_upwards [ae_restrict_of_ae (TauCeti.W1p.value_ae_eq_realLineEval w)] with x hx
      rw [hx]
    rw [integral_congr_ae hae]
    have hle : ∫ x in Icc (-1 : ℝ) 1, (TauCeti.W1p.realLineEval w x) ^ 2 ≤
        ∫ _ in Icc (-1 : ℝ) 1, (‖TauCeti.h1ValueL w‖ * ‖TauCeti.h1DerivL w‖) :=
      integral_mono_ae ((hint_w.integrableOn).congr_fun_ae hae)
        (integrableOn_const (by simp))
        (ae_of_all _ fun x ↦ TauCeti.W1p.realLineEval_sq_le_norm_mul_deriv w x)
    have hconst : ∫ _ in Icc (-1 : ℝ) 1, (‖TauCeti.h1ValueL w‖ * ‖TauCeti.h1DerivL w‖) =
        2 * (‖TauCeti.W1p.value w‖ * ‖TauCeti.W1p.gradient w‖) := by
      rw [setIntegral_const, Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal (by norm_num),
        smul_eq_mul, TauCeti.norm_h1ValueL, TauCeti.norm_h1DerivL]
      norm_num
    nlinarith [sq_nonneg (‖TauCeti.W1p.value w‖ - 2 * ‖TauCeti.W1p.gradient w‖)]
  have houter : ∫ x in (Icc (-1 : ℝ) 1)ᶜ, (TauCeti.W1p.value w x) ^ 2 ≤
      ∫ x : ℝ, x ^ 4 * (TauCeti.W1p.value w x) ^ 2 := by
    have h1 : ∫ x in (Icc (-1 : ℝ) 1)ᶜ, (TauCeti.W1p.value w x) ^ 2 ≤
        ∫ x in (Icc (-1 : ℝ) 1)ᶜ, x ^ 4 * (TauCeti.W1p.value w x) ^ 2 := by
      refine setIntegral_mono_on hint_w.integrableOn hw.integrableOn
        measurableSet_Icc.compl fun x hx ↦ ?_
      rw [mem_compl_iff, mem_Icc, not_and_or, not_le, not_le] at hx
      have hx2 : (1 : ℝ) ≤ x ^ 2 := by
        rcases hx with hlt | hgt <;> nlinarith
      have hx4 : (1 : ℝ) ≤ x ^ 4 := by nlinarith
      nlinarith [sq_nonneg (TauCeti.W1p.value w x)]
    exact h1.trans (setIntegral_le_integral hw (ae_of_all _ fun x ↦ by positivity))
  linarith

/-- Explicit positive spectral lower bound for `quarticForm m lam` (`m > 0`, `lam > 0`). -/
theorem quarticForm_lower_bound {m lam : ℝ} (hm : 0 < m) (hlam : 0 < lam) (u : QuarticW12) :
    (1 / 2 : ℝ) * min ((4 * m)⁻¹) lam * ‖QuarticW12.toLp u‖ ^ 2 ≤ (quarticForm m lam u u).re := by
  set v := QuarticW12.toComplexW12 u
  have htolp_ae : ∀ᵐ x : ℝ ∂(volume : Measure ℝ),
      QuarticW12.toLp u x =
        (TauCeti.W1p.value v.re x : ℂ) + Complex.I * (TauCeti.W1p.value v.im x : ℂ) := by
    filter_upwards [QuarticW12.toLp_apply_ae u,
      ae_of_ae_restrict_top_real (ComplexW12.toLp_apply_ae v)] with x h1 h2
    rw [h1, h2, ComplexW12.rePart_apply, ComplexW12.imPart_apply]
  have hnorm_ae : ∀ᵐ x : ℝ ∂(volume : Measure ℝ),
      ‖QuarticW12.toLp u x‖ ^ 2 =
        (TauCeti.W1p.value v.re x) ^ 2 + (TauCeti.W1p.value v.im x) ^ 2 := by
    filter_upwards [htolp_ae] with x hx
    rw [hx, Complex.sq_norm, Complex.normSq_apply]; simp [pow_two]
  have hqw_int : Integrable (fun x : ℝ ↦ x ^ 4 * ‖QuarticW12.toLp u x‖ ^ 2)
      (volume : Measure ℝ) := by
    refine (Lp.memLp (QuarticW12.quarticWeight u)).norm.integrable_sq.congr ?_
    filter_upwards [QuarticW12.quarticWeight_ae u] with x hx
    rw [hx, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg x), mul_pow]
    ring
  have hre_int : Integrable (fun x : ℝ ↦ x ^ 4 * (TauCeti.W1p.value v.re x) ^ 2)
      (volume : Measure ℝ) := by
    refine hqw_int.mono'
      (((continuous_id.pow 4).aestronglyMeasurable).mul
        ((memLp_of_restrict_top_real (Lp.memLp (TauCeti.W1p.value v.re))).aestronglyMeasurable.pow
          2)) ?_
    filter_upwards [hnorm_ae] with x hx
    rw [Real.norm_of_nonneg (by positivity), hx]
    nlinarith [sq_nonneg (TauCeti.W1p.value v.im x), pow_nonneg (sq_nonneg x) 2]
  have him_int : Integrable (fun x : ℝ ↦ x ^ 4 * (TauCeti.W1p.value v.im x) ^ 2)
      (volume : Measure ℝ) := by
    refine hqw_int.mono'
      (((continuous_id.pow 4).aestronglyMeasurable).mul
        ((memLp_of_restrict_top_real (Lp.memLp (TauCeti.W1p.value v.im))).aestronglyMeasurable.pow
          2)) ?_
    filter_upwards [hnorm_ae] with x hx
    rw [Real.norm_of_nonneg (by positivity), hx]
    nlinarith [sq_nonneg (TauCeti.W1p.value v.re x), pow_nonneg (sq_nonneg x) 2]
  have hre := real_quartic_l2_bound v.re hre_int
  have him := real_quartic_l2_bound v.im him_int
  have hqw_eq : ‖QuarticW12.quarticWeight u‖ ^ 2 =
      (∫ x : ℝ, x ^ 4 * (TauCeti.W1p.value v.re x) ^ 2) +
        (∫ x : ℝ, x ^ 4 * (TauCeti.W1p.value v.im x) ^ 2) := by
    have hadd := integral_add hre_int him_int
    rw [← hadd, ← Lp.integral_norm_sq_eq_norm_sq]
    refine integral_congr_ae ?_
    filter_upwards [QuarticW12.quarticWeight_ae u, hnorm_ae] with x hqw hn
    rw [hqw, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg x), mul_pow,
      hn]
    ring
  have htolp_sq : ‖QuarticW12.toLp u‖ ^ 2 =
      ‖TauCeti.W1p.value v.re‖ ^ 2 + ‖TauCeti.W1p.value v.im‖ ^ 2 := by
    have h1 : ‖QuarticW12.toLp u‖ = ‖ComplexW12.toLp v‖ := lpTopRealₗᵢ.norm_map _
    rw [h1, ComplexW12.norm_toLp_sq]
  have hsum : (1 / 2 : ℝ) * ‖QuarticW12.toLp u‖ ^ 2 ≤
      2 * (‖ComplexW12.reGrad v‖ ^ 2 + ‖ComplexW12.imGrad v‖ ^ 2) +
        ‖QuarticW12.quarticWeight u‖ ^ 2 := by
    have hgre : ‖ComplexW12.reGrad v‖ = ‖TauCeti.W1p.gradient v.re‖ :=
      congr_arg norm (ComplexW12.reGrad_apply v)
    have hgim : ‖ComplexW12.imGrad v‖ = ‖TauCeti.W1p.gradient v.im‖ :=
      congr_arg norm (ComplexW12.imGrad_apply v)
    rw [htolp_sq, hqw_eq, hgre, hgim]
    linarith
  set c := min ((4 * m)⁻¹) lam
  have hc_pos : 0 < c := lt_min (by positivity) hlam
  have hc_m : 2 * c ≤ (2 * m)⁻¹ := by
    have hcm : c ≤ (4 * m)⁻¹ := min_le_left _ _
    have h2 : 2 * (4 * m)⁻¹ = (2 * m)⁻¹ := by field_simp; ring
    linarith
  have hc_lam : c ≤ lam := min_le_right _ _
  rw [quarticForm_re_eq]
  have hmul : c * ((1 / 2 : ℝ) * ‖QuarticW12.toLp u‖ ^ 2) ≤
      c * (2 * (‖ComplexW12.reGrad v‖ ^ 2 + ‖ComplexW12.imGrad v‖ ^ 2) +
        ‖QuarticW12.quarticWeight u‖ ^ 2) :=
    mul_le_mul_of_nonneg_left hsum hc_pos.le
  nlinarith [sq_nonneg ‖ComplexW12.reGrad v‖, sq_nonneg ‖ComplexW12.imGrad v‖,
    sq_nonneg ‖QuarticW12.quarticWeight u‖]

/-- Coercivity of `quarticForm m lam` on `QuarticW12` for `m > 0` and `lam > 0`. -/
theorem isSesqCoercive_quarticForm {m lam : ℝ} (hm : 0 < m) (hlam : 0 < lam) :
    (quarticForm m lam).IsSesqCoercive := by
  set c := min ((4 * m)⁻¹) lam
  have hc_pos : 0 < c := lt_min (by positivity) hlam
  refine ⟨c / 4, by positivity, fun u ↦ ?_⟩
  rw [RCLike.re_to_complex]
  have hlb := quarticForm_lower_bound hm hlam u
  have hre := quarticForm_re_eq m lam u
  have hnsq := QuarticW12.norm_sq_eq u
  have hcw := norm_complexW12_sq_eq_toLp_add_magneticEnergy_zero (QuarticW12.toComplexW12 u)
  rw [magneticEnergy_zero_eq_norm_grads] at hcw
  have htolp : ‖QuarticW12.toLp u‖ = ‖ComplexW12.toLp (QuarticW12.toComplexW12 u)‖ :=
    lpTopRealₗᵢ.norm_map _
  have hc_m : c ≤ (2 * m)⁻¹ :=
    (min_le_left _ _).trans (inv_anti₀ (by positivity) (by linarith))
  have hc_lam : c ≤ lam := min_le_right _ _
  have h1 : (c / 4) * ‖QuarticW12.toLp u‖ ^ 2 ≤ (1 / 2 : ℝ) * (quarticForm m lam u u).re := by
    linarith
  have h2 : (c / 4) *
      (‖ComplexW12.reGrad (QuarticW12.toComplexW12 u)‖ ^ 2 +
        ‖ComplexW12.imGrad (QuarticW12.toComplexW12 u)‖ ^ 2 +
        ‖QuarticW12.quarticWeight u‖ ^ 2) ≤ (1 / 2 : ℝ) * (quarticForm m lam u u).re := by
    nlinarith [sq_nonneg ‖ComplexW12.reGrad (QuarticW12.toComplexW12 u)‖,
      sq_nonneg ‖ComplexW12.imGrad (QuarticW12.toComplexW12 u)‖,
      sq_nonneg ‖QuarticW12.quarticWeight u‖]
  rw [hnsq, hcw, ← htolp]
  linarith

/-! ### Section 3: The 1D Quartic Schrödinger Operator `quarticOscillator1D` -/

/-- The 1D quartic anharmonic oscillator operator `-(2 m)⁻¹ d²/dx² + λ x⁴` on `L²(ℝ; ℂ)`,
constructed as the Kato form operator associated with `quarticForm m lam`. -/
def quarticOscillator1D (m lam : ℝ) :
    Lp ℂ 2 (volume : Measure ℝ) →ₗ.[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
  formOperator QuarticW12.toLp (quarticForm m lam)
    QuarticW12.toLp_injective QuarticW12.denseRange_toLp

/-- Unfolding identity for `quarticOscillator1D`. -/
theorem quarticOscillator1D_def (m lam : ℝ) :
    quarticOscillator1D m lam =
      formOperator QuarticW12.toLp (quarticForm m lam)
        QuarticW12.toLp_injective QuarticW12.denseRange_toLp := (rfl)

private theorem quarticForm_shift_coercive {m lam : ℝ} (hm : 0 < m) (hlam : 0 < lam) :
    ∃ α > 0, ∀ u : QuarticW12,
      α * ‖u‖ ^ 2 ≤ (quarticForm m lam u u).re + ‖QuarticW12.toLp u‖ ^ 2 := by
  obtain ⟨α, hα, hcoer⟩ := isSesqCoercive_quarticForm hm hlam
  exact ⟨α, hα, fun u ↦ (by simpa only [RCLike.re_to_complex] using hcoer u :
    α * ‖u‖ ^ 2 ≤ (quarticForm m lam u u).re).trans (le_add_of_nonneg_right (sq_nonneg _))⟩

/-- `quarticOscillator1D m lam` is self-adjoint on `L²(ℝ; ℂ)` for `m > 0` and `lam > 0`. -/
theorem isSelfAdjoint_quarticOscillator1D {m lam : ℝ} (hm : 0 < m) (hlam : 0 < lam) :
    IsSelfAdjoint (quarticOscillator1D m lam) :=
  isSelfAdjoint_formOperator QuarticW12.toLp_injective QuarticW12.denseRange_toLp
    (quarticForm_herm m lam) (quarticForm_nonneg hm hlam) (quarticForm_shift_coercive hm hlam)

/-- The domain of `quarticOscillator1D m lam` is dense in `L²(ℝ; ℂ)` for `m > 0` and `lam > 0`. -/
theorem dense_quarticOscillator1D_domain {m lam : ℝ} (hm : 0 < m) (hlam : 0 < lam) :
    Dense ((quarticOscillator1D m lam).domain : Set (Lp ℂ 2 (volume : Measure ℝ))) :=
  dense_formOperator_domain QuarticW12.toLp_injective QuarticW12.denseRange_toLp
    (quarticForm_herm m lam) (quarticForm_nonneg hm hlam) (quarticForm_shift_coercive hm hlam)

/-- Spectral lower bound `(1 / 2) * min ((4 * m)⁻¹) lam` for `quarticOscillator1D m lam`. -/
theorem hasLowerBound_quarticOscillator1D {m lam : ℝ} (hm : 0 < m) (hlam : 0 < lam) :
    (quarticOscillator1D m lam).HasLowerBound ((1 / 2 : ℝ) * min ((4 * m)⁻¹) lam) :=
  formOperator_hasLowerBound QuarticW12.toLp_injective QuarticW12.denseRange_toLp
    (quarticForm_lower_bound hm hlam)

/-- `quarticOscillator1D m lam` has compact resolvent on `L²(ℝ; ℂ)` for `m > 0` and `lam > 0`. -/
theorem hasCompactResolvent_quarticOscillator1D {m lam : ℝ} (hm : 0 < m) (hlam : 0 < lam) :
    (quarticOscillator1D m lam).HasCompactResolvent :=
  hasCompactResolvent_formOperator QuarticW12.toLp_injective QuarticW12.denseRange_toLp
    QuarticW12.isCompactOperator_toLp (quarticForm_herm m lam) (quarticForm_nonneg hm hlam)
    (quarticForm_shift_coercive hm hlam)

/-! #### Classical differential operator identification on `C_c²(ℝ; ℂ)` -/

private theorem contDiff_real_of_complex {u : ℝ → ℂ} (hu : ContDiff ℝ 2 u) :
    ContDiff ℝ 2 (fun x ↦ (u x).re) ∧ ContDiff ℝ 2 (fun x ↦ (u x).im) :=
  ⟨Complex.reCLM.contDiff.comp hu, Complex.imCLM.contDiff.comp hu⟩

private theorem deriv_re_im_of_contDiff {u : ℝ → ℂ} (hu : ContDiff ℝ 2 u) (x : ℝ) :
    deriv (fun t ↦ (u t).re) x = (deriv u x).re ∧
      deriv (fun t ↦ (u t).im) x = (deriv u x).im ∧
      deriv (deriv (fun t ↦ (u t).re)) x = (deriv (deriv u) x).re ∧
      deriv (deriv (fun t ↦ (u t).im)) x = (deriv (deriv u) x).im := by
  have hd1 : ∀ t, HasDerivAt u (deriv u t) t := fun t ↦
    (hu.differentiable (by norm_num) t).hasDerivAt
  have hre1 : ∀ t, deriv (fun s ↦ (u s).re) t = (deriv u t).re := fun t ↦
    (Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (hd1 t)).deriv
  have him1 : ∀ t, deriv (fun s ↦ (u s).im) t = (deriv u t).im := fun t ↦
    (Complex.imCLM.hasFDerivAt.comp_hasDerivAt t (hd1 t)).deriv
  have hdu : ContDiff ℝ 1 (deriv u) := by
    have h1 := (contDiff_succ_iff_deriv (n := 1)).1 hu
    exact h1.2.2
  have hd2 : HasDerivAt (deriv u) (deriv (deriv u) x) x :=
    (hdu.differentiable one_ne_zero x).hasDerivAt
  have hre2 : deriv (deriv (fun s ↦ (u s).re)) x = (deriv (deriv u) x).re := by
    rw [show deriv (fun s ↦ (u s).re) = fun t ↦ (deriv u t).re from funext hre1]
    exact (Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hd2).deriv
  have him2 : deriv (deriv (fun s ↦ (u s).im)) x = (deriv (deriv u) x).im := by
    rw [show deriv (fun s ↦ (u s).im) = fun t ↦ (deriv u t).im from funext him1]
    exact (Complex.imCLM.hasFDerivAt.comp_hasDerivAt x hd2).deriv
  exact ⟨hre1 x, him1 x, hre2, him2⟩

private theorem w1p_of_contDiff_real {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g) (hgs : HasCompactSupport g) :
    ∃ w : TauCeti.W1p (volume : Measure ℝ) ⊤ 2,
      (TauCeti.W1p.value w : ℝ → ℝ) =ᵐ[volume] g ∧
      (TauCeti.W1p.gradient w : ℝ → ℝ) =ᵐ[volume] deriv g ∧
      ∀ a : TauCeti.W1p (volume : Measure ℝ) ⊤ 2,
        ∫ x : ℝ, (TauCeti.W1p.gradient a x) * (TauCeti.W1p.gradient w x) ∂(volume : Measure ℝ) =
          -(∫ x : ℝ, (TauCeti.W1p.value a x) * deriv (deriv g) x ∂(volume : Measure ℝ)) := by
  have hg1 : ContDiff ℝ 1 (deriv g) := ((contDiff_succ_iff_deriv (n := 1)).1 hg).2.2
  have hdg_cont : Continuous (deriv g) := hg1.continuous
  have hddg_cont : Continuous (deriv (deriv g)) :=
    ((contDiff_succ_iff_deriv (n := 0)).1 hg1).2.2.continuous
  have hdg_supp : HasCompactSupport (deriv g) := hgs.deriv
  have hddg_supp : HasCompactSupport (deriv (deriv g)) := hdg_supp.deriv
  have hg_lp : MemLp g 2 (volume : Measure ℝ) :=
    hg.continuous.memLp_of_hasCompactSupport hgs
  have hdg_lp : MemLp (deriv g) 2 (volume : Measure ℝ) :=
    hdg_cont.memLp_of_hasCompactSupport hdg_supp
  have hddg_lp : MemLp (deriv (deriv g)) 2 (volume : Measure ℝ) :=
    hddg_cont.memLp_of_hasCompactSupport hddg_supp
  have hftc1 : ∀ a b : ℝ, a ≤ b → g b - g a = ∫ t in a..b, deriv g t := fun a b _ ↦
    (intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ ↦ (hg.differentiable (by norm_num) t).hasDerivAt)
      (hdg_cont.intervalIntegrable _ _)).symm
  have hftc2 : ∀ a b : ℝ, a ≤ b → deriv g b - deriv g a = ∫ t in a..b, deriv (deriv g) t :=
    fun a b _ ↦
      (intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t _ ↦ (hg1.differentiable one_ne_zero t).hasDerivAt)
        (hddg_cont.intervalIntegrable _ _)).symm
  let w : TauCeti.W1p (volume : Measure ℝ) ⊤ 2 :=
    TauCeti.W1p.ofRealLineFTC hg.continuous hg_lp hdg_lp hftc1
  let dw : TauCeti.W1p (volume : Measure ℝ) ⊤ 2 :=
    TauCeti.W1p.ofRealLineFTC hdg_cont hdg_lp hddg_lp hftc2
  have hw_val : (TauCeti.W1p.value w : ℝ → ℝ) =ᵐ[volume] g := by
    filter_upwards [TauCeti.W1p.h1ValueL_ofRealLineFTC_ae hg.continuous hg_lp hdg_lp hftc1]
      with x hx
    rwa [← TauCeti.coeFn_h1ValueL]
  have hw_grad : (TauCeti.W1p.gradient w : ℝ → ℝ) =ᵐ[volume] deriv g := by
    filter_upwards [TauCeti.W1p.h1DerivL_ofRealLineFTC_ae hg.continuous hg_lp hdg_lp hftc1]
      with x hx
    rwa [← TauCeti.coeFn_h1DerivL]
  refine ⟨w, hw_val, hw_grad, fun a ↦ ?_⟩
  have h1 : ∫ x : ℝ, (TauCeti.W1p.gradient a x) * (TauCeti.W1p.gradient w x) =
      ∫ x : ℝ, (TauCeti.h1DerivL a : ℝ → ℝ) x * TauCeti.W1p.realLineEval dw x := by
    refine integral_congr_ae ?_
    filter_upwards [hw_grad] with x hx
    rw [TauCeti.coeFn_h1DerivL, hx, TauCeti.W1p.realLineEval_ofRealLineFTC]
  have hibp := TauCeti.W1p.integral_realLineEval_mul_h1DerivL a dw
  have h2 : ∫ x : ℝ, TauCeti.W1p.realLineEval a x * (TauCeti.h1DerivL dw : ℝ → ℝ) x =
      ∫ x : ℝ, (TauCeti.W1p.value a x) * deriv (deriv g) x := by
    refine integral_congr_ae ?_
    filter_upwards [TauCeti.W1p.value_ae_eq_realLineEval a,
      TauCeti.W1p.h1DerivL_ofRealLineFTC_ae hdg_cont hdg_lp hddg_lp hftc2] with x hv hdw
    rw [hv, hdw]
  linarith

private theorem magneticForm_zero_ofPair_eq_inner_neg_deriv2
    {u : ℝ → ℂ} (hu_diff : ContDiff ℝ 2 u) (hu_supp : HasCompactSupport u)
    {wre wim : TauCeti.W1p (volume : Measure ℝ) ⊤ 2}
    (hre_ibp : ∀ a : TauCeti.W1p (volume : Measure ℝ) ⊤ 2,
      ∫ x : ℝ, (TauCeti.W1p.gradient a x) * (TauCeti.W1p.gradient wre x) ∂(volume : Measure ℝ) =
        -(∫ x : ℝ, (TauCeti.W1p.value a x) * deriv (deriv (fun t ↦ (u t).re)) x
          ∂(volume : Measure ℝ)))
    (him_ibp : ∀ a : TauCeti.W1p (volume : Measure ℝ) ⊤ 2,
      ∫ x : ℝ, (TauCeti.W1p.gradient a x) * (TauCeti.W1p.gradient wim x) ∂(volume : Measure ℝ) =
        -(∫ x : ℝ, (TauCeti.W1p.value a x) * deriv (deriv (fun t ↦ (u t).im)) x
          ∂(volume : Measure ℝ)))
    {hdd_lp : MemLp (fun x : ℝ ↦ -deriv (deriv u) x) 2 (volume : Measure ℝ)}
    (v : QuarticW12) :
    magneticForm 0 (QuarticW12.toComplexW12 v) (ComplexW12.ofPair wre wim) =
      ⟪QuarticW12.toLp v, hdd_lp.toLp _⟫_ℂ := by
  obtain ⟨hre_diff, him_diff⟩ := contDiff_real_of_complex hu_diff
  have hre_supp : HasCompactSupport (fun x ↦ (u x).re) := hu_supp.comp_left Complex.zero_re
  have him_supp : HasCompactSupport (fun x ↦ (u x).im) := hu_supp.comp_left Complex.zero_im
  let x_c : ComplexW12 (volume : Measure ℝ) ⊤ := ComplexW12.ofPair wre wim
  set vc := QuarticW12.toComplexW12 v
  have hint_mag : Integrable (magneticGradInner 0 vc x_c)
      ((volume : Measure ℝ).restrict (⊤ : Opens ℝ)) :=
    integrable_magneticGradInner (A := 0) (M := 0) aestronglyMeasurable_zero
      (fun _ ↦ by simp only [Pi.zero_apply, norm_zero, le_rfl]) vc x_c
  have hint_in := L2.integrable_inner (𝕜 := ℂ) (QuarticW12.toLp v) (hdd_lp.toLp _)
  have hmul_int (f g : Lp ℝ 2 ((volume : Measure ℝ).restrict (⊤ : Opens ℝ))) :
      Integrable (fun x : ℝ ↦ f x * g x) (volume : Measure ℝ) :=
    (memLp_of_restrict_top_real (Lp.memLp f)).integrable_mul
      (memLp_of_restrict_top_real (Lp.memLp g))
  have hdd_re_lp : MemLp (deriv (deriv (fun x ↦ (u x).re))) 2 (volume : Measure ℝ) := by
    have h1 : ContDiff ℝ 1 (deriv (fun x ↦ (u x).re)) :=
      ((contDiff_succ_iff_deriv (n := 1)).1 hre_diff).2.2
    exact (((contDiff_succ_iff_deriv (n := 0)).1 h1).2.2.continuous).memLp_of_hasCompactSupport
      hre_supp.deriv.deriv
  have hdd_im_lp : MemLp (deriv (deriv (fun x ↦ (u x).im))) 2 (volume : Measure ℝ) := by
    have h1 : ContDiff ℝ 1 (deriv (fun x ↦ (u x).im)) :=
      ((contDiff_succ_iff_deriv (n := 1)).1 him_diff).2.2
    exact (((contDiff_succ_iff_deriv (n := 0)).1 h1).2.2.continuous).memLp_of_hasCompactSupport
      him_supp.deriv.deriv
  have hv_tolp_ae : ∀ᵐ x : ℝ ∂(volume : Measure ℝ),
      QuarticW12.toLp v x =
        (TauCeti.W1p.value vc.re x : ℂ) + Complex.I * (TauCeti.W1p.value vc.im x : ℂ) := by
    filter_upwards [QuarticW12.toLp_apply_ae v,
      ae_of_ae_restrict_top_real (ComplexW12.toLp_apply_ae vc)] with x h1 h2
    rw [h1, h2, ComplexW12.rePart_apply, ComplexW12.imPart_apply]
  apply Complex.ext
  · rw [magneticForm_def, ← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hint_mag,
      setIntegral_top_real, L2.inner_def, ← Complex.reCLM_apply,
      ← Complex.reCLM.integral_comp_comm hint_in]
    have hL : ∫ x : ℝ, (magneticGradInner 0 vc x_c x).re =
        (∫ x : ℝ, TauCeti.W1p.gradient vc.re x * TauCeti.W1p.gradient wre x) +
          (∫ x : ℝ, TauCeti.W1p.gradient vc.im x * TauCeti.W1p.gradient wim x) := by
      refine (integral_congr_ae (ae_of_all _ fun x ↦ ?_)).trans
        (integral_add (hmul_int (TauCeti.W1p.gradient vc.re) (TauCeti.W1p.gradient wre))
          (hmul_int (TauCeti.W1p.gradient vc.im) (TauCeti.W1p.gradient wim)))
      dsimp only [x_c]
      simp only [magneticGradInner_def, magGradRe_def, magGradIm_def, Pi.zero_apply, smul_zero,
        add_zero, sub_zero, RCLike.inner_apply, conj_trivial, ComplexW12.reGrad_apply,
        ComplexW12.imGrad_apply, ComplexW12.re_ofPair, ComplexW12.im_ofPair]
      ring
    have hR : ∫ x : ℝ, Complex.reCLM (⟪QuarticW12.toLp v x, hdd_lp.toLp _ x⟫_ℂ) =
        -(∫ x : ℝ, TauCeti.W1p.value vc.re x * deriv (deriv (fun t ↦ (u t).re)) x) +
          -(∫ x : ℝ, TauCeti.W1p.value vc.im x * deriv (deriv (fun t ↦ (u t).im)) x) := by
      rw [← integral_neg, ← integral_neg]
      refine (integral_congr_ae ?_).trans
        (integral_add
          ((memLp_of_restrict_top_real (Lp.memLp (TauCeti.W1p.value vc.re))).integrable_mul
            hdd_re_lp).neg
          ((memLp_of_restrict_top_real (Lp.memLp (TauCeti.W1p.value vc.im))).integrable_mul
            hdd_im_lp).neg)
      filter_upwards [hv_tolp_ae, hdd_lp.coeFn_toLp] with x hv hd
      have hd2 := deriv_re_im_of_contDiff hu_diff x
      rw [Complex.reCLM_apply, hv, hd, RCLike.inner_apply]
      simp only [hd2.2.2.1, hd2.2.2.2, Complex.add_re, Complex.add_im, Complex.mul_re,
        Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
        Complex.conj_re, Complex.conj_im, Complex.neg_re, Complex.neg_im]
      ring
    change ∫ x : ℝ, (magneticGradInner 0 vc x_c x).re = _
    rw [hL, hR, hre_ibp vc.re, him_ibp vc.im]
  · rw [magneticForm_def, ← Complex.imCLM_apply, ← Complex.imCLM.integral_comp_comm hint_mag,
      setIntegral_top_real, L2.inner_def, ← Complex.imCLM_apply,
      ← Complex.imCLM.integral_comp_comm hint_in]
    have hL : ∫ x : ℝ, (magneticGradInner 0 vc x_c x).im =
        (∫ x : ℝ, TauCeti.W1p.gradient vc.re x * TauCeti.W1p.gradient wim x) -
          (∫ x : ℝ, TauCeti.W1p.gradient vc.im x * TauCeti.W1p.gradient wre x) := by
      refine (integral_congr_ae (ae_of_all _ fun x ↦ ?_)).trans
        (integral_sub (hmul_int (TauCeti.W1p.gradient vc.re) (TauCeti.W1p.gradient wim))
          (hmul_int (TauCeti.W1p.gradient vc.im) (TauCeti.W1p.gradient wre)))
      dsimp only [x_c]
      simp only [magneticGradInner_def, magGradRe_def, magGradIm_def, Pi.zero_apply, smul_zero,
        add_zero, sub_zero, RCLike.inner_apply, conj_trivial, ComplexW12.reGrad_apply,
        ComplexW12.imGrad_apply, ComplexW12.re_ofPair, ComplexW12.im_ofPair]
      ring
    have hR : ∫ x : ℝ, Complex.imCLM (⟪QuarticW12.toLp v x, hdd_lp.toLp _ x⟫_ℂ) =
        -(∫ x : ℝ, TauCeti.W1p.value vc.re x * deriv (deriv (fun t ↦ (u t).im)) x) -
          -(∫ x : ℝ, TauCeti.W1p.value vc.im x * deriv (deriv (fun t ↦ (u t).re)) x) := by
      rw [← integral_neg, ← integral_neg]
      refine (integral_congr_ae ?_).trans
        (integral_sub
          ((memLp_of_restrict_top_real (Lp.memLp (TauCeti.W1p.value vc.re))).integrable_mul
            hdd_im_lp).neg
          ((memLp_of_restrict_top_real (Lp.memLp (TauCeti.W1p.value vc.im))).integrable_mul
            hdd_re_lp).neg)
      filter_upwards [hv_tolp_ae, hdd_lp.coeFn_toLp] with x hv hd
      have hd2 := deriv_re_im_of_contDiff hu_diff x
      rw [Complex.imCLM_apply, hv, hd, RCLike.inner_apply]
      simp only [hd2.2.2.1, hd2.2.2.2, Complex.add_re, Complex.add_im, Complex.mul_re,
        Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
        Complex.conj_re, Complex.conj_im, Complex.neg_re, Complex.neg_im]
      ring
    change ∫ x : ℝ, (magneticGradInner 0 vc x_c x).im = _
    rw [hL, hR, him_ibp vc.re, hre_ibp vc.im]

private theorem exists_quarticW12_and_ibp_of_contDiff_compactSupport
    (m lam : ℝ) {u : ℝ → ℂ} (hu_diff : ContDiff ℝ 2 u) (hu_supp : HasCompactSupport u)
    {uLp : Lp ℂ 2 (volume : Measure ℝ)} (hu_ae : (uLp : ℝ → ℂ) =ᵐ[volume] u) :
    ∃ (x_u : QuarticW12) (fLp : Lp ℂ 2 (volume : Measure ℝ)),
      QuarticW12.toLp x_u = uLp ∧
      (fLp : ℝ → ℂ) =ᵐ[volume]
        (fun x ↦ -((2 * m)⁻¹ : ℂ) * deriv (deriv u) x +
          (lam : ℂ) * ((x ^ 4 : ℝ) : ℂ) * u x) ∧
      ∀ v : QuarticW12, quarticForm m lam v x_u = ⟪QuarticW12.toLp v, fLp⟫_ℂ := by
  obtain ⟨hre_diff, him_diff⟩ := contDiff_real_of_complex hu_diff
  have hre_supp : HasCompactSupport (fun x ↦ (u x).re) := hu_supp.comp_left Complex.zero_re
  have him_supp : HasCompactSupport (fun x ↦ (u x).im) := hu_supp.comp_left Complex.zero_im
  obtain ⟨wre, hre_val, _, hre_ibp⟩ := w1p_of_contDiff_real hre_diff hre_supp
  obtain ⟨wim, him_val, _, him_ibp⟩ := w1p_of_contDiff_real him_diff him_supp
  let x_c : ComplexW12 (volume : Measure ℝ) ⊤ := ComplexW12.ofPair wre wim
  have hx_c_ae : (ComplexW12.toLp x_c : ℝ → ℂ) =ᵐ[volume] u := by
    filter_upwards [ae_of_ae_restrict_top_real (ComplexW12.toLp_apply_ae x_c),
      hre_val, him_val] with x htl hr hi
    rw [htl, ComplexW12.rePart_apply, ComplexW12.imPart_apply, ComplexW12.re_ofPair,
      ComplexW12.im_ofPair, hr, hi, mul_comm Complex.I]
    exact Complex.re_add_im (u x)
  have hmem_qw : MemLp (fun x : ℝ ↦ ((x ^ 2 : ℝ) : ℂ) * u x) 2 (volume : Measure ℝ) :=
    ((Complex.continuous_ofReal.comp (continuous_id.pow 2)).mul
      hu_diff.continuous).memLp_of_hasCompactSupport hu_supp.mul_left
  let x_u : QuarticW12 := ⟨WithLp.toLp 2 (x_c, hmem_qw.toLp _), by
    rw [mem_quarticW12Submodule_iff]
    filter_upwards [hmem_qw.coeFn_toLp, hx_c_ae] with x h1 h2
    simp only [WithLp.toLp_fst, WithLp.toLp_snd, h1, h2]⟩
  have htoLp_xu : QuarticW12.toLp x_u = uLp := by
    apply Lp.ext
    filter_upwards [QuarticW12.toLp_apply_ae x_u, hx_c_ae, hu_ae] with x h1 h2 h3
    rw [h1, show QuarticW12.toComplexW12 x_u = x_c from rfl, h2, h3]
  have hd2u_cont : Continuous (deriv (deriv u)) := by
    have hdu : ContDiff ℝ 1 (deriv u) := ((contDiff_succ_iff_deriv (n := 1)).1 hu_diff).2.2
    exact ((contDiff_succ_iff_deriv (n := 0)).1 hdu).2.2.continuous
  have hd2u_supp : HasCompactSupport (deriv (deriv u)) := hu_supp.deriv.deriv
  have hmem_f : MemLp (fun x : ℝ ↦ -((2 * m)⁻¹ : ℂ) * deriv (deriv u) x +
      (lam : ℂ) * ((x ^ 4 : ℝ) : ℂ) * u x) 2 (volume : Measure ℝ) :=
    ((continuous_const.mul hd2u_cont).memLp_of_hasCompactSupport hd2u_supp.mul_left).add
      (((continuous_const.mul (Complex.continuous_ofReal.comp (continuous_id.pow 4))).mul
        hu_diff.continuous).memLp_of_hasCompactSupport hu_supp.mul_left)
  refine ⟨x_u, hmem_f.toLp _, htoLp_xu, hmem_f.coeFn_toLp, fun v ↦ ?_⟩
  rw [quarticForm_apply, show QuarticW12.toComplexW12 x_u = x_c from rfl]
  have hdd_lp : MemLp (fun x : ℝ ↦ -deriv (deriv u) x) 2 (volume : Measure ℝ) :=
    (hd2u_cont.neg).memLp_of_hasCompactSupport hd2u_supp.neg
  have hmag : magneticForm 0 (QuarticW12.toComplexW12 v) x_c =
      ⟪QuarticW12.toLp v, hdd_lp.toLp _⟫_ℂ :=
    magneticForm_zero_ofPair_eq_inner_neg_deriv2 hu_diff hu_supp hre_ibp him_ibp v
  have hpot_lp : MemLp (fun x : ℝ ↦ ((x ^ 4 : ℝ) : ℂ) * u x) 2 (volume : Measure ℝ) :=
    ((Complex.continuous_ofReal.comp (continuous_id.pow 4)).mul
      hu_diff.continuous).memLp_of_hasCompactSupport hu_supp.mul_left
  have hpot : ⟪QuarticW12.quarticWeight v, QuarticW12.quarticWeight x_u⟫_ℂ =
      ⟪QuarticW12.toLp v, hpot_lp.toLp _⟫_ℂ := by
    rw [L2.inner_def, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [QuarticW12.quarticWeight_ae v, QuarticW12.quarticWeight_ae x_u,
      QuarticW12.toLp_apply_ae x_u, hx_c_ae, hpot_lp.coeFn_toLp] with x hqv hqx htlx hxc hpl
    rw [hqv, hqx, htlx, show QuarticW12.toComplexW12 x_u = x_c from rfl, hxc, hpl,
      RCLike.inner_apply, RCLike.inner_apply, map_mul, Complex.conj_ofReal]
    push_cast; ring
  have hf_eq : hmem_f.toLp _ =
      ((2 * m)⁻¹ : ℂ) • hdd_lp.toLp _ + (lam : ℂ) • hpot_lp.toLp _ := by
    apply Lp.ext
    filter_upwards [hmem_f.coeFn_toLp,
      Lp.coeFn_add (((2 * m)⁻¹ : ℂ) • hdd_lp.toLp _) ((lam : ℂ) • hpot_lp.toLp _),
      Lp.coeFn_smul ((2 * m)⁻¹ : ℂ) (hdd_lp.toLp _),
      Lp.coeFn_smul (lam : ℂ) (hpot_lp.toLp _),
      hdd_lp.coeFn_toLp, hpot_lp.coeFn_toLp] with x hf hadd hs1 hs2 hdd hp
    rw [hf, hadd, Pi.add_apply, hs1, hs2, Pi.smul_apply, Pi.smul_apply, smul_eq_mul,
      smul_eq_mul, hdd, hp]
    ring
  rw [hmag, hpot, hf_eq, inner_add_right, inner_smul_right, inner_smul_right]

/-- Every compactly supported `C²` function `u : ℝ → ℂ` lies in the domain of
`quarticOscillator1D m lam`. -/
theorem mem_quarticOscillator1D_domain_of_contDiff_compactSupport
    (m lam : ℝ) {u : ℝ → ℂ} (hu_diff : ContDiff ℝ 2 u) (hu_supp : HasCompactSupport u)
    {uLp : Lp ℂ 2 (volume : Measure ℝ)} (hu_ae : (uLp : ℝ → ℂ) =ᵐ[volume] u) :
    uLp ∈ (quarticOscillator1D m lam).domain := by
  obtain ⟨x_u, fLp, htoLp, _, hform⟩ :=
    exists_quarticW12_and_ibp_of_contDiff_compactSupport m lam hu_diff hu_supp hu_ae
  rw [quarticOscillator1D_def, mem_formOperator_domain_iff]
  exact ⟨x_u, htoLp, fLp, hform⟩

/-- On compactly supported `C²` functions, `quarticOscillator1D m lam` acts classically as
`-(2 m)⁻¹ u''(x) + λ x⁴ u(x)`. -/
theorem quarticOscillator1D_apply_of_contDiff_compactSupport
    (m lam : ℝ) {u : ℝ → ℂ} (hu_diff : ContDiff ℝ 2 u) (hu_supp : HasCompactSupport u)
    {uLp : Lp ℂ 2 (volume : Measure ℝ)} (hu_ae : (uLp : ℝ → ℂ) =ᵐ[volume] u) :
    (quarticOscillator1D m lam
        ⟨uLp, mem_quarticOscillator1D_domain_of_contDiff_compactSupport m lam
          hu_diff hu_supp hu_ae⟩ : ℝ → ℂ) =ᵐ[volume]
      fun x ↦ -((2 * m)⁻¹ : ℂ) * deriv (deriv u) x +
        (lam : ℂ) * ((x ^ 4 : ℝ) : ℂ) * u x := by
  obtain ⟨x_u, fLp, htoLp, hf_ae, hform⟩ :=
    exists_quarticW12_and_ibp_of_contDiff_compactSupport m lam hu_diff hu_supp hu_ae
  have heq : quarticOscillator1D m lam
      ⟨uLp, mem_quarticOscillator1D_domain_of_contDiff_compactSupport m lam
        hu_diff hu_supp hu_ae⟩ = fLp :=
    formOperator_apply_eq QuarticW12.toLp_injective QuarticW12.denseRange_toLp _ htoLp hform
  rw [heq]
  exact hf_ae

/-! ### Section 4: Non-Degenerate Positive and Negative Witnesses -/

/-- Positive witness: there exists a nonzero element `u : QuarticW12` with nonzero `L²` image,
constructed from a smooth compactly supported bump function on `ℝ`. -/
theorem exists_nonzero_quarticW12 :
    ∃ u : QuarticW12, u ≠ 0 ∧ QuarticW12.toLp u ≠ 0 := by
  let b : ContDiffBump (0 : ℝ) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  let φ : 𝓓((⊤ : Opens ℝ), ℝ) := ⟨b, b.contDiff, b.hasCompactSupport, subset_univ _⟩
  have hlp : QuarticW12.toLp (QuarticW12.ofTestFunction φ) ≠ 0 := by
    intro h0
    have hzero : ∀ᵐ x ∂(volume : Measure ℝ), φ x = 0 := by
      filter_upwards [QuarticW12.toLp_ofTestFunction_ae φ,
        Lp.coeFn_zero ℂ 2 (volume : Measure ℝ)] with x h1 h2
      rw [h0] at h1
      exact Complex.ofReal_eq_zero.1 (h1.symm.trans h2)
    have hall := (φ.continuous.ae_eq_iff_eq volume continuous_const).1 hzero
    have h1 : φ 0 = 1 := b.one_of_mem_closedBall (Metric.mem_closedBall_self zero_le_one)
    linarith [congrFun hall 0]
  exact ⟨QuarticW12.ofTestFunction φ,
    fun h ↦ hlp (by rw [h, ContinuousLinearMap.map_zero]), hlp⟩

instance : Nontrivial QuarticW12 :=
  let ⟨u, hu, _⟩ := exists_nonzero_quarticW12; ⟨⟨u, 0, hu⟩⟩

/-- Negative witness: there exists a pair `(0, f)` with `f ≠ 0` outside `quarticW12Submodule`,
confirming that the quartic weight constraint is non-vacuous. -/
theorem exists_not_mem_quarticW12Submodule :
    ∃ p : WithLp 2 (ComplexW12 (volume : Measure ℝ) ⊤ × Lp ℂ 2 (volume : Measure ℝ)),
      p ∉ quarticW12Submodule := by
  obtain ⟨u, _, hlp⟩ := exists_nonzero_quarticW12
  refine ⟨WithLp.toLp 2 (0, QuarticW12.toLp u), fun hmem ↦ hlp ?_⟩
  apply Lp.ext
  filter_upwards [mem_quarticW12Submodule_iff.1 hmem,
    Lp.coeFn_zero ℂ 2 (volume : Measure ℝ),
    aeEq_of_aeEq_restrict_top_real
      (Lp.coeFn_zero ℂ 2 ((volume : Measure ℝ).restrict (⊤ : Opens ℝ)))] with x hx h0 h0'
  rw [WithLp.toLp_snd, WithLp.toLp_fst, map_zero, h0', Pi.zero_apply, mul_zero] at hx
  rw [hx, h0, Pi.zero_apply]

end MagneticSchrodinger

end

end
