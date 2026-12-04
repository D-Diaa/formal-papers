module

public import Mathlib.Topology.Compactification.OnePoint.Basic
public import TauCeti.Analysis.Complex.Pompeiu.Pointwise
public import TauCeti.Analysis.Complex.Pompeiu.Weak
public import TauCeti.Analysis.Complex.Wirtinger.Beurling.Cauchy
public import TauCeti.Analysis.Complex.Wirtinger.Weyl

import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import TauCeti.Analysis.Calculus.ContinuousLinearMapInverse
import TauCeti.Analysis.Sobolev.Morrey.Basic
import TauCeti.MeasureTheory.Function.Lp.ApproximateIdentity

/-!
# Small-Distortion Measurable Riemann Mapping Theorem in $L^4$

Under standard Lean axioms, linear $L^4$ Beltrami solver, universal $1/2$-Hölder estimate for the
Cauchy transform,
holomorphic parameter dependence, and $C^1$ uniqueness for compactly supported Beltrami
coefficients $\mu \in L^\infty(\mathbb{C})$ with $\|\mu\|_\infty \le \varepsilon_0$, where
$\varepsilon_0 = (4(\|T_4\| + 1))^{-1}$ depends only on the operator norm of the planar Beurling
transform $T_4$ on $L^4(\mathbb{C})$.

## Main declarations

- `Dynamics.beurlingT4`, `Dynamics.beltramiEps`: the $L^4$ Beurling operator and universal
  distortion threshold $\varepsilon_0 > 0$.
- `Dynamics.beltramiSource`, `Dynamics.beltramiMap`: unique compactly supported $L^4$ solution
  $h = (I - M_\mu T_4)^{-1}\mu$ and normalized Beltrami map $\psi_\mu(w) = w + (P h)(w)$.
- `Dynamics.exists_holder_cauchyTransform_memLp4`: universal $1/2$-Hölder bound for the planar
  Cauchy transform on compactly supported $L^4$ sources.
- `Dynamics.eq_cauchyTransform_of_contDiff_tendsto_zero`, `Dynamics.beltramiMap_eq_of_contDiff`:
  Cauchy representation and uniqueness of normalized $C^1$ Beltrami solutions.
- `Dynamics.differentiableOn_beltramiMap_param`: holomorphic dependence of $\psi_{\mu_\lambda}(w)$
  on a complex parameter $\lambda$ when $\lambda \mapsto \mu_\lambda$ is holomorphic in $L^\infty$.
-/

@[expose] public section

open MeasureTheory Complex Metric Set Filter Function Bornology TauCeti
open scoped ENNReal NNReal Topology ComplexConjugate ContDiff Convolution Distributions

namespace Dynamics

local instance instFactOneLeFour : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

local instance instFactOneLeFourThirds : Fact ((1 : ℝ≥0∞) ≤ 4 / 3) := by
  refine ⟨?_⟩
  have h43 : (4 / 3 : ℝ≥0∞) ≠ ⊤ := ENNReal.div_ne_top ENNReal.ofNat_ne_top (by norm_num)
  rw [← ENNReal.toReal_le_toReal ENNReal.one_ne_top h43, ENNReal.toReal_one, ENNReal.toReal_div,
    ENNReal.toReal_ofNat, ENNReal.toReal_ofNat]
  norm_num

local instance instHolderConjugateFour : (4 : ℝ≥0∞).HolderConjugate (4 / 3 : ℝ≥0∞) := by
  rw [ENNReal.holderConjugate_iff]
  have h43inv : (4 / 3 : ℝ≥0∞)⁻¹ ≠ ⊤ :=
    ENNReal.inv_ne_top.mpr (by simp [ENNReal.div_eq_zero_iff])
  have h4inv : (4 : ℝ≥0∞)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr (by norm_num)
  rw [← ENNReal.toReal_eq_toReal_iff'
      (ENNReal.add_ne_top.mpr ⟨h4inv, h43inv⟩) ENNReal.one_ne_top,
    ENNReal.toReal_add h4inv h43inv, ENNReal.toReal_inv, ENNReal.toReal_inv,
    ENNReal.toReal_div, ENNReal.toReal_ofNat, ENNReal.toReal_ofNat, ENNReal.toReal_one]
  norm_num

local instance instHolderConjugateFourThirds :
    (4 / 3 : ℝ≥0∞).HolderConjugate (4 : ℝ≥0∞) :=
  instHolderConjugateFour.symm

theorem four_thirds_lt_two : (4 / 3 : ℝ≥0∞) < 2 := by
  have h43 : (4 / 3 : ℝ≥0∞) ≠ ⊤ := ENNReal.div_ne_top ENNReal.ofNat_ne_top (by norm_num)
  rw [← ENNReal.toReal_lt_toReal h43 ENNReal.ofNat_ne_top, ENNReal.toReal_div,
    ENNReal.toReal_ofNat, ENNReal.toReal_ofNat, ENNReal.toReal_ofNat]
  norm_num

/-- Pointwise multiplication of an $L^p$ function by an essentially bounded measurable function
remains in $L^p$. -/
theorem memLp_mul_of_ae_bound {μ u : ℂ → ℂ} {p : ℝ≥0∞}
    (hu : MemLp u p volume) (hμm : AEStronglyMeasurable μ volume) {k : ℝ}
    (hk : 0 ≤ k) (hμb : ∀ᵐ z ∂volume, ‖μ z‖ ≤ k) :
    MemLp (fun z ↦ μ z * u z) p volume := by
  rw [memLp_iff]
  have hle : eLpNorm (fun z ↦ μ z * u z) p volume ≤ ENNReal.ofReal k * eLpNorm u p volume := by
    calc eLpNorm (fun z ↦ μ z * u z) p volume
        ≤ eLpNorm (k • fun z ↦ ‖u z‖) p volume := by
          refine eLpNorm_mono_ae (hμm.mul hu.aestronglyMeasurable) ?_
          filter_upwards [hμb] with z hz
          simp only [Pi.smul_apply, smul_eq_mul, norm_mul,
            Real.norm_of_nonneg (mul_nonneg hk (norm_nonneg _))]
          exact mul_le_mul_of_nonneg_right hz (norm_nonneg _)
      _ = ENNReal.ofReal k * eLpNorm (fun z ↦ ‖u z‖) p volume := by
          have := eLpNorm_const_smul (c := k) (f := fun z ↦ ‖u z‖) (p := p) (μ := volume)
          simpa [Real.eNorm_eq_ofReal hk] using this
      _ = ENNReal.ofReal k * eLpNorm u p volume := by
          rw [eLpNorm_norm u hu.aestronglyMeasurable]
  exact hle.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hu.eLpNorm_lt_top)

section LinearBeltramiL4

/-- The planar Beurling transform on $L^4(\mathbb{C})$. -/
noncomputable def beurlingT4 :
    Lp ℂ (4 : ℝ≥0∞) (volume : Measure ℂ) →L[ℂ]
      Lp ℂ (4 : ℝ≥0∞) (volume : Measure ℂ) :=
  TauCeti.beurlingLp (F := ℂ) (4 : ℝ≥0∞) (by norm_num) ENNReal.ofNat_ne_top

lemma beurlingT4_def :
    beurlingT4 =
      TauCeti.beurlingLp (F := ℂ) (4 : ℝ≥0∞) (by norm_num) ENNReal.ofNat_ne_top := rfl

/-- Universal small-distortion threshold $\varepsilon_0 = (4(\|T_4\| + 1))^{-1} > 0$. -/
noncomputable def beltramiEps : ℝ := (4 * (‖beurlingT4‖ + 1))⁻¹

lemma beltramiEps_def : beltramiEps = (4 * (‖beurlingT4‖ + 1))⁻¹ := rfl

theorem beltramiEps_pos : 0 < beltramiEps := by
  rw [beltramiEps_def]
  have h : 0 ≤ ‖beurlingT4‖ := norm_nonneg _
  positivity

theorem beltramiEps_le_quarter : beltramiEps ≤ 1 / 4 := by
  rw [beltramiEps_def, one_div]
  have h : 0 ≤ ‖beurlingT4‖ := norm_nonneg _
  exact inv_anti₀ (by positivity) (by linarith)

theorem beltramiEps_mul_norm_beurlingT4_le : beltramiEps * ‖beurlingT4‖ ≤ 1 / 4 := by
  rw [beltramiEps_def]
  have h : 0 ≤ ‖beurlingT4‖ := norm_nonneg _
  rw [inv_mul_le_iff₀ (by positivity)]
  linarith

/-- Pointwise multiplication by an essentially bounded measurable function on $L^4(\mathbb{C})$. -/
noncomputable def mulLp4CLM (μ : ℂ → ℂ) (hμm : AEStronglyMeasurable μ volume) {k : ℝ}
    (hk : 0 ≤ k) (hμb : ∀ᵐ z ∂volume, ‖μ z‖ ≤ k) :
    Lp ℂ (4 : ℝ≥0∞) (volume : Measure ℂ) →L[ℂ]
      Lp ℂ (4 : ℝ≥0∞) (volume : Measure ℂ) :=
  LinearMap.mkContinuous
    { toFun := fun u ↦
        (memLp_mul_of_ae_bound (Lp.memLp u) hμm hk hμb).toLp (fun z ↦ μ z * u z)
      map_add' := fun u v ↦ by
        apply Lp.ext
        filter_upwards [(memLp_mul_of_ae_bound (Lp.memLp (u + v)) hμm hk hμb).coeFn_toLp,
          Lp.coeFn_add ((memLp_mul_of_ae_bound (Lp.memLp u) hμm hk hμb).toLp _)
            ((memLp_mul_of_ae_bound (Lp.memLp v) hμm hk hμb).toLp _),
          (memLp_mul_of_ae_bound (Lp.memLp u) hμm hk hμb).coeFn_toLp,
          (memLp_mul_of_ae_bound (Lp.memLp v) hμm hk hμb).coeFn_toLp,
          Lp.coeFn_add u v] with z h1 h2 h3 h4 h5
        simp only [Pi.add_apply] at h2 h5 ⊢
        rw [h1, h2, h3, h4, h5, mul_add]
      map_smul' := fun c u ↦ by
        apply Lp.ext
        filter_upwards [(memLp_mul_of_ae_bound (Lp.memLp (c • u)) hμm hk hμb).coeFn_toLp,
          Lp.coeFn_smul c ((memLp_mul_of_ae_bound (Lp.memLp u) hμm hk hμb).toLp _),
          (memLp_mul_of_ae_bound (Lp.memLp u) hμm hk hμb).coeFn_toLp,
          Lp.coeFn_smul c u] with z h1 h2 h3 h4
        simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul] at h2 h4 ⊢
        rw [h1, h2, h3, h4]; ring }
    k fun u ↦ by
      rw [Lp.norm_def, Lp.norm_def]
      have hle : eLpNorm (fun z ↦ μ z * u z) 4 volume ≤
          ENNReal.ofReal k * eLpNorm u 4 volume := by
        calc eLpNorm (fun z ↦ μ z * u z) 4 volume
            ≤ eLpNorm (k • fun z ↦ ‖u z‖) 4 volume := by
              refine eLpNorm_mono_ae (hμm.mul (Lp.memLp u).aestronglyMeasurable) ?_
              filter_upwards [hμb] with z hz
              simp only [Pi.smul_apply, smul_eq_mul, norm_mul,
                Real.norm_of_nonneg (mul_nonneg hk (norm_nonneg _))]
              exact mul_le_mul_of_nonneg_right hz (norm_nonneg _)
          _ = ENNReal.ofReal k * eLpNorm (fun z ↦ ‖u z‖) 4 volume := by
              have := eLpNorm_const_smul (c := k) (f := fun z ↦ ‖u z‖) (p := 4) (μ := volume)
              simpa [Real.eNorm_eq_ofReal hk] using this
          _ = ENNReal.ofReal k * eLpNorm u 4 volume := by
              rw [eLpNorm_norm (u : ℂ → ℂ) (Lp.memLp u).aestronglyMeasurable]
      have hcoe := (memLp_mul_of_ae_bound (Lp.memLp u) hμm hk hμb).coeFn_toLp
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [eLpNorm_congr_ae hcoe]
      have hfin : ENNReal.ofReal k * eLpNorm u 4 volume ≠ ⊤ :=
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.memLp u).eLpNorm_lt_top.ne
      calc (eLpNorm (fun z ↦ μ z * u z) 4 volume).toReal
          ≤ (ENNReal.ofReal k * eLpNorm u 4 volume).toReal := ENNReal.toReal_mono hfin hle
        _ = k * (eLpNorm u 4 volume).toReal := by
            rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hk]

theorem coeFn_mulLp4CLM (μ : ℂ → ℂ) (hμm : AEStronglyMeasurable μ volume) {k : ℝ}
    (hk : 0 ≤ k) (hμb : ∀ᵐ z ∂volume, ‖μ z‖ ≤ k)
    (u : Lp ℂ (4 : ℝ≥0∞) volume) :
    (mulLp4CLM μ hμm hk hμb u : ℂ → ℂ) =ᵐ[volume] fun z ↦ μ z * u z :=
  (memLp_mul_of_ae_bound (Lp.memLp u) hμm hk hμb).coeFn_toLp

theorem norm_mulLp4CLM_le (μ : ℂ → ℂ) (hμm : AEStronglyMeasurable μ volume) {k : ℝ}
    (hk : 0 ≤ k) (hμb : ∀ᵐ z ∂volume, ‖μ z‖ ≤ k) :
    ‖mulLp4CLM μ hμm hk hμb‖ ≤ k :=
  LinearMap.mkContinuous_norm_le _ hk _

/-- The Beltrami contraction operator $A_\mu = M_\mu \circ T_4$ on $L^4(\mathbb{C})$. -/
noncomputable def beltramiOpL4 (μ : ℂ → ℂ) (hμm : AEStronglyMeasurable μ volume) {k : ℝ}
    (hk : 0 ≤ k) (hμb : ∀ᵐ z ∂volume, ‖μ z‖ ≤ k) :
    Lp ℂ (4 : ℝ≥0∞) (volume : Measure ℂ) →L[ℂ]
      Lp ℂ (4 : ℝ≥0∞) (volume : Measure ℂ) :=
  (mulLp4CLM μ hμm hk hμb).comp beurlingT4

@[simp]
theorem beltramiOpL4_apply (μ : ℂ → ℂ) (hμm : AEStronglyMeasurable μ volume) {k : ℝ}
    (hk : 0 ≤ k) (hμb : ∀ᵐ z ∂volume, ‖μ z‖ ≤ k)
    (u : Lp ℂ (4 : ℝ≥0∞) volume) :
    beltramiOpL4 μ hμm hk hμb u = mulLp4CLM μ hμm hk hμb (beurlingT4 u) := rfl

theorem norm_beltramiOpL4_le (μ : ℂ → ℂ) (hμm : AEStronglyMeasurable μ volume) {k : ℝ}
    (hk : 0 ≤ k) (hμb : ∀ᵐ z ∂volume, ‖μ z‖ ≤ k) :
    ‖beltramiOpL4 μ hμm hk hμb‖ ≤ k * ‖beurlingT4‖ :=
  (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul_of_nonneg_right (norm_mulLp4CLM_le μ hμm hk hμb) (norm_nonneg _))

theorem norm_beltramiOpL4_le_quarter (μ : ℂ → ℂ) (hμm : AEStronglyMeasurable μ volume)
    (hμb : ∀ᵐ z ∂volume, ‖μ z‖ ≤ beltramiEps) :
    ‖beltramiOpL4 μ hμm beltramiEps_pos.le hμb‖ ≤ 1 / 4 :=
  (norm_beltramiOpL4_le μ hμm beltramiEps_pos.le hμb).trans
    beltramiEps_mul_norm_beurlingT4_le

/-- Invertibility of $I - M_\mu T_4$ on $L^4(\mathbb{C})$ whenever
$\|\mu\|_\infty \le \varepsilon_0$. -/
theorem isInvertible_id_sub_beltramiOpL4 (μ : ℂ → ℂ) (hμm : AEStronglyMeasurable μ volume)
    (hμb : ∀ᵐ z ∂volume, ‖μ z‖ ≤ beltramiEps) :
    (ContinuousLinearMap.id ℂ (Lp ℂ (4 : ℝ≥0∞) volume) -
      beltramiOpL4 μ hμm beltramiEps_pos.le hμb).IsInvertible := by
  refine ContinuousLinearMap.isInvertible_of_mul_norm_sub_lt
    (L := ContinuousLinearMap.id ℂ (Lp ℂ (4 : ℝ≥0∞) volume)) (C := 1)
    Function.surjective_id (fun x ↦ by simp) ?_
  rw [one_mul, sub_sub_cancel_left, norm_neg]
  exact (norm_beltramiOpL4_le_quarter μ hμm hμb).trans_lt (by norm_num)

/-- Bounded inverse $(I - M_\mu T_4)^{-1}$ on $L^4(\mathbb{C})$ with operator norm $\le 2$. -/
noncomputable def beltramiInvL4 (μ : ℂ → ℂ) (hμm : AEStronglyMeasurable μ volume)
    (hμb : ∀ᵐ z ∂volume, ‖μ z‖ ≤ beltramiEps) :
    Lp ℂ (4 : ℝ≥0∞) (volume : Measure ℂ) ≃L[ℂ]
      Lp ℂ (4 : ℝ≥0∞) (volume : Measure ℂ) :=
  (isInvertible_id_sub_beltramiOpL4 μ hμm hμb).choose.symm

theorem beltramiInvL4_spec (μ : ℂ → ℂ) (hμm : AEStronglyMeasurable μ volume)
    (hμb : ∀ᵐ z ∂volume, ‖μ z‖ ≤ beltramiEps) :
    ((beltramiInvL4 μ hμm hμb).symm : Lp ℂ (4 : ℝ≥0∞) volume →L[ℂ] _) =
      ContinuousLinearMap.id ℂ _ - beltramiOpL4 μ hμm beltramiEps_pos.le hμb := by
  simpa [beltramiInvL4] using (isInvertible_id_sub_beltramiOpL4 μ hμm hμb).choose_spec

theorem beltramiInvL4_apply_sub (μ : ℂ → ℂ) (hμm : AEStronglyMeasurable μ volume)
    (hμb : ∀ᵐ z ∂volume, ‖μ z‖ ≤ beltramiEps) (g : Lp ℂ (4 : ℝ≥0∞) volume) :
    beltramiInvL4 μ hμm hμb g -
      beltramiOpL4 μ hμm beltramiEps_pos.le hμb (beltramiInvL4 μ hμm hμb g) = g := by
  have h := congrArg
    (fun L : Lp ℂ (4 : ℝ≥0∞) volume →L[ℂ] _ ↦ L (beltramiInvL4 μ hμm hμb g))
    (beltramiInvL4_spec μ hμm hμb)
  simpa using h.symm

theorem beltramiInvL4_unique (μ : ℂ → ℂ) (hμm : AEStronglyMeasurable μ volume)
    (hμb : ∀ᵐ z ∂volume, ‖μ z‖ ≤ beltramiEps) {h g : Lp ℂ (4 : ℝ≥0∞) volume}
    (heq : h - beltramiOpL4 μ hμm beltramiEps_pos.le hμb h = g) :
    h = beltramiInvL4 μ hμm hμb g := by
  apply (beltramiInvL4 μ hμm hμb).symm.injective
  have h1 : (beltramiInvL4 μ hμm hμb).symm h = g := by
    have := congrArg (fun L : Lp ℂ (4 : ℝ≥0∞) volume →L[ℂ] _ ↦ L h)
      (beltramiInvL4_spec μ hμm hμb)
    rw [← heq]
    simpa only [ContinuousLinearEquiv.coe_coe, sub_apply,
      ContinuousLinearMap.id_apply] using this
  rw [h1, ContinuousLinearEquiv.symm_apply_apply]

theorem norm_beltramiInvL4_apply_le (μ : ℂ → ℂ) (hμm : AEStronglyMeasurable μ volume)
    (hμb : ∀ᵐ z ∂volume, ‖μ z‖ ≤ beltramiEps) (g : Lp ℂ (4 : ℝ≥0∞) volume) :
    ‖beltramiInvL4 μ hμm hμb g‖ ≤ 2 * ‖g‖ := by
  set h := beltramiInvL4 μ hμm hμb g
  have hsub : h = g + beltramiOpL4 μ hμm beltramiEps_pos.le hμb h :=
    eq_add_of_sub_eq (beltramiInvL4_apply_sub μ hμm hμb g)
  have hA : ‖beltramiOpL4 μ hμm beltramiEps_pos.le hμb h‖ ≤ (1 / 4) * ‖h‖ :=
    (ContinuousLinearMap.le_opNorm _ h).trans
      (mul_le_mul_of_nonneg_right (norm_beltramiOpL4_le_quarter μ hμm hμb) (norm_nonneg h))
  have hle : ‖h‖ ≤ ‖g‖ + (1 / 4) * ‖h‖ := by
    calc ‖h‖ = ‖g + beltramiOpL4 μ hμm beltramiEps_pos.le hμb h‖ := by rw [← hsub]
      _ ≤ ‖g‖ + ‖beltramiOpL4 μ hμm beltramiEps_pos.le hμb h‖ := norm_add_le _ _
      _ ≤ ‖g‖ + (1 / 4) * ‖h‖ := by linarith
  linarith [norm_nonneg g]

theorem memLp4_of_support_subset_closedBall {μ : ℂ → ℂ} {R : ℝ}
    (hμm : AEStronglyMeasurable μ volume) {k : ℝ} (hμb : ∀ᵐ z ∂volume, ‖μ z‖ ≤ k)
    (hsupp : support μ ⊆ closedBall (0 : ℂ) R) :
    MemLp μ (4 : ℝ≥0∞) volume := by
  have hcomp : volume (closedBall (0 : ℂ) R) < ⊤ := measure_closedBall_lt_top
  have hmBall : NullMeasurableSet (closedBall (0 : ℂ) R) volume :=
    measurableSet_closedBall.nullMeasurableSet
  rw [memLp_iff]
  calc eLpNorm μ 4 volume
      ≤ eLpNorm ((closedBall (0 : ℂ) R).indicator (fun _ ↦ (max k 0 : ℝ))) 4 volume := by
        refine eLpNorm_mono_ae hμm ?_
        filter_upwards [hμb] with z hz
        by_cases hmem : z ∈ closedBall (0 : ℂ) R
        · rw [indicator_of_mem hmem, Real.norm_of_nonneg (le_max_right k 0)]
          exact hz.trans (le_max_left k 0)
        · have hz0 : μ z = 0 := notMem_support.mp fun h ↦ hmem (hsupp h)
          rw [hz0, indicator_of_notMem hmem, norm_zero, norm_zero]
    _ < ⊤ :=
        (memLp_indicator_const (4 : ℝ≥0∞) hmBall (max k 0) (Or.inr hcomp.ne)).eLpNorm_lt_top

/-- Canonical $L^4$ Beltrami source class $h_\mu = (I - M_\mu T_4)^{-1}\mu \in L^4(\mathbb{C})$. -/
noncomputable def beltramiSourceLp {μ : ℂ → ℂ} {R : ℝ}
    (hμm : AEStronglyMeasurable μ volume) (hμb : ∀ᵐ z ∂volume, ‖μ z‖ ≤ beltramiEps)
    (hsupp : support μ ⊆ closedBall (0 : ℂ) R) :
    Lp ℂ (4 : ℝ≥0∞) (volume : Measure ℂ) :=
  beltramiInvL4 μ hμm hμb ((memLp4_of_support_subset_closedBall hμm hμb hsupp).toLp μ)

theorem beltramiSourceLp_def {μ : ℂ → ℂ} {R : ℝ}
    (hμm : AEStronglyMeasurable μ volume) (hμb : ∀ᵐ z ∂volume, ‖μ z‖ ≤ beltramiEps)
    (hsupp : support μ ⊆ closedBall (0 : ℂ) R) :
    beltramiSourceLp hμm hμb hsupp =
      beltramiInvL4 μ hμm hμb ((memLp4_of_support_subset_closedBall hμm hμb hsupp).toLp μ) := rfl

/-- Pointwise representative of $h_\mu$ vanishing strictly outside `support μ`. -/
noncomputable def beltramiSource {μ : ℂ → ℂ} {R : ℝ}
    (hμm : AEStronglyMeasurable μ volume) (hμb : ∀ᵐ z ∂volume, ‖μ z‖ ≤ beltramiEps)
    (hsupp : support μ ⊆ closedBall (0 : ℂ) R) : ℂ → ℂ :=
  fun z ↦ μ z * (1 + (beurlingT4 (beltramiSourceLp hμm hμb hsupp) : ℂ → ℂ) z)

theorem beltramiSource_apply {μ : ℂ → ℂ} {R : ℝ}
    (hμm : AEStronglyMeasurable μ volume) (hμb : ∀ᵐ z ∂volume, ‖μ z‖ ≤ beltramiEps)
    (hsupp : support μ ⊆ closedBall (0 : ℂ) R) (z : ℂ) :
    beltramiSource hμm hμb hsupp z =
      μ z * (1 + (beurlingT4 (beltramiSourceLp hμm hμb hsupp) : ℂ → ℂ) z) := rfl

theorem support_beltramiSource_subset {μ : ℂ → ℂ} {R : ℝ}
    (hμm : AEStronglyMeasurable μ volume) (hμb : ∀ᵐ z ∂volume, ‖μ z‖ ≤ beltramiEps)
    (hsupp : support μ ⊆ closedBall (0 : ℂ) R) :
    support (beltramiSource hμm hμb hsupp) ⊆ closedBall (0 : ℂ) R := by
  intro z hz
  refine hsupp ?_
  intro h0
  exact hz (by simp [beltramiSource, h0])

theorem beltramiSource_ae_eq_beltramiSourceLp {μ : ℂ → ℂ} {R : ℝ}
    (hμm : AEStronglyMeasurable μ volume) (hμb : ∀ᵐ z ∂volume, ‖μ z‖ ≤ beltramiEps)
    (hsupp : support μ ⊆ closedBall (0 : ℂ) R) :
    beltramiSource hμm hμb hsupp =ᵐ[volume] beltramiSourceLp hμm hμb hsupp := by
  set h := beltramiSourceLp hμm hμb hsupp
  set g := (memLp4_of_support_subset_closedBall hμm hμb hsupp).toLp μ
  have heq : h = g + beltramiOpL4 μ hμm beltramiEps_pos.le hμb h :=
    eq_add_of_sub_eq (beltramiInvL4_apply_sub μ hμm hμb g)
  have hadd : (h : ℂ → ℂ) =ᵐ[volume]
      (g : ℂ → ℂ) + (beltramiOpL4 μ hμm beltramiEps_pos.le hμb h : ℂ → ℂ) := by
    have h0 := Lp.coeFn_add g (beltramiOpL4 μ hμm beltramiEps_pos.le hμb h)
    rwa [← heq] at h0
  filter_upwards [hadd, (memLp4_of_support_subset_closedBall hμm hμb hsupp).coeFn_toLp,
    coeFn_mulLp4CLM μ hμm beltramiEps_pos.le hμb (beurlingT4 h)] with z hz hg hmul
  simp only [Pi.add_apply, beltramiOpL4, ContinuousLinearMap.comp_apply] at hz
  rw [hz, hg, hmul, beltramiSource, mul_add, mul_one]

theorem memLp_beltramiSource {μ : ℂ → ℂ} {R : ℝ}
    (hμm : AEStronglyMeasurable μ volume) (hμb : ∀ᵐ z ∂volume, ‖μ z‖ ≤ beltramiEps)
    (hsupp : support μ ⊆ closedBall (0 : ℂ) R) :
    MemLp (beltramiSource hμm hμb hsupp) (4 : ℝ≥0∞) volume :=
  (Lp.memLp _).ae_eq (beltramiSource_ae_eq_beltramiSourceLp hμm hμb hsupp).symm

/-- Normalized Beltrami map $\psi_\mu(w) = w + (P h_\mu)(w)$ on $\mathbb{C}$. -/
noncomputable def beltramiMap {μ : ℂ → ℂ} {R : ℝ}
    (hμm : AEStronglyMeasurable μ volume) (hμb : ∀ᵐ z ∂volume, ‖μ z‖ ≤ beltramiEps)
    (hsupp : support μ ⊆ closedBall (0 : ℂ) R) (w : ℂ) : ℂ :=
  w + cauchyTransform (beltramiSource hμm hμb hsupp) w

theorem beltramiMap_apply {μ : ℂ → ℂ} {R : ℝ}
    (hμm : AEStronglyMeasurable μ volume) (hμb : ∀ᵐ z ∂volume, ‖μ z‖ ≤ beltramiEps)
    (hsupp : support μ ⊆ closedBall (0 : ℂ) R) (w : ℂ) :
    beltramiMap hμm hμb hsupp w = w + cauchyTransform (beltramiSource hμm hμb hsupp) w := rfl

theorem norm_beltramiSourceLp_sub_le {μ₁ μ₂ : ℂ → ℂ} {R : ℝ}
    (hμ₁m : AEStronglyMeasurable μ₁ volume)
    (hμ₁b : ∀ᵐ z ∂volume, ‖μ₁ z‖ ≤ beltramiEps)
    (hsupp₁ : support μ₁ ⊆ closedBall (0 : ℂ) R)
    (hμ₂m : AEStronglyMeasurable μ₂ volume)
    (hμ₂b : ∀ᵐ z ∂volume, ‖μ₂ z‖ ≤ beltramiEps)
    (hsupp₂ : support μ₂ ⊆ closedBall (0 : ℂ) R) :
    ‖beltramiSourceLp hμ₁m hμ₁b hsupp₁ - beltramiSourceLp hμ₂m hμ₂b hsupp₂‖ ≤
      2 * (eLpNorm (fun z ↦ (μ₁ z - μ₂ z) *
        (1 + (beurlingT4 (beltramiSourceLp hμ₂m hμ₂b hsupp₂) : ℂ → ℂ) z))
        4 volume).toReal := by
  set h₁ := beltramiSourceLp hμ₁m hμ₁b hsupp₁
  set h₂ := beltramiSourceLp hμ₂m hμ₂b hsupp₂
  have hdiff_mem :
      MemLp (fun z ↦ (μ₁ z - μ₂ z) * (1 + (beurlingT4 h₂ : ℂ → ℂ) z)) 4 volume := by
    have h1 : MemLp (fun z ↦ μ₁ z - μ₂ z) 4 volume :=
      (memLp4_of_support_subset_closedBall hμ₁m hμ₁b hsupp₁).sub
        (memLp4_of_support_subset_closedBall hμ₂m hμ₂b hsupp₂)
    have h2 :
        MemLp (fun z ↦ (μ₁ z - μ₂ z) * (beurlingT4 h₂ : ℂ → ℂ) z) 4 volume := by
      refine memLp_mul_of_ae_bound (k := 2 * beltramiEps) (Lp.memLp (beurlingT4 h₂))
        (hμ₁m.sub hμ₂m) (mul_nonneg (by norm_num) beltramiEps_pos.le) ?_
      filter_upwards [hμ₁b, hμ₂b] with z hz₁ hz₂
      exact (norm_sub_le _ _).trans (by linarith)
    refine (h1.add h2).ae_eq (.of_forall fun z ↦ ?_)
    simp only [Pi.add_apply]; ring
  set g := hdiff_mem.toLp _
  have hsubT : (beurlingT4 (h₁ - h₂) : ℂ → ℂ) =ᵐ[volume]
      fun z ↦ (beurlingT4 h₁ : ℂ → ℂ) z - (beurlingT4 h₂ : ℂ → ℂ) z := by
    rw [map_sub]
    exact Lp.coeFn_sub (beurlingT4 h₁) (beurlingT4 h₂)
  have heq :
      (h₁ - h₂) - beltramiOpL4 μ₁ hμ₁m beltramiEps_pos.le hμ₁b (h₁ - h₂) = g := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_sub (h₁ - h₂)
        (beltramiOpL4 μ₁ hμ₁m beltramiEps_pos.le hμ₁b (h₁ - h₂)),
      Lp.coeFn_sub h₁ h₂,
      coeFn_mulLp4CLM μ₁ hμ₁m beltramiEps_pos.le hμ₁b (beurlingT4 (h₁ - h₂)),
      hsubT, hdiff_mem.coeFn_toLp,
      beltramiSource_ae_eq_beltramiSourceLp hμ₁m hμ₁b hsupp₁,
      beltramiSource_ae_eq_beltramiSourceLp hμ₂m hμ₂b hsupp₂] with z ha hb hc hd hg hs1 hs2
    simp only [Pi.sub_apply, beltramiOpL4, ContinuousLinearMap.comp_apply] at ha hb ⊢
    rw [ha, hb, hc, hd, hg, ← hs1, ← hs2]
    simp only [beltramiSource]
    ring
  have huniq := beltramiInvL4_unique μ₁ hμ₁m hμ₁b heq
  rw [huniq]
  calc ‖beltramiInvL4 μ₁ hμ₁m hμ₁b g‖
      ≤ 2 * ‖g‖ := norm_beltramiInvL4_apply_le μ₁ hμ₁m hμ₁b g
    _ = 2 * (eLpNorm (fun z ↦ (μ₁ z - μ₂ z) *
          (1 + (beurlingT4 h₂ : ℂ → ℂ) z)) 4 volume).toReal := by
        rw [Lp.norm_toLp]

/-- Holomorphic dependence of `beltramiMap` on a complex parameter when `t ↦ μ t` is
holomorphic in $L^\infty$ on an open set `Ω ⊆ ℂ` with uniform support in `closedBall 0 R`. -/
theorem differentiableOn_beltramiMap_param {Ω : Set ℂ} (hΩ : IsOpen Ω) {R : ℝ}
    {μ : ℂ → ℂ → ℂ} (hμm : ∀ t ∈ Ω, AEStronglyMeasurable (μ t) volume)
    (hμb : ∀ t ∈ Ω, ∀ᵐ z ∂volume, ‖μ t z‖ ≤ beltramiEps)
    (hsupp : ∀ t ∈ Ω, support (μ t) ⊆ closedBall (0 : ℂ) R)
    (hhol : ∀ t₀ ∈ Ω, ∃ dμ : ℂ → ℂ, AEStronglyMeasurable dμ volume ∧
      (∃ M : ℝ, ∀ᵐ z ∂volume, ‖dμ z‖ ≤ M) ∧
      (support dμ ⊆ closedBall (0 : ℂ) R) ∧
      ∀ ε > 0, ∃ δ > 0, ∀ t ∈ Ω, ‖t - t₀‖ < δ →
        ∀ᵐ z ∂volume, ‖μ t z - μ t₀ z - (t - t₀) * dμ z‖ ≤ ε * ‖t - t₀‖)
    {F : ℂ → ℂ} {w : ℂ}
    (hF : ∀ t (ht : t ∈ Ω), F t = beltramiMap (hμm t ht) (hμb t ht) (hsupp t ht) w) :
    DifferentiableOn ℂ F Ω := by
  classical
  intro t₀ ht₀
  obtain ⟨dμ, hdμm, ⟨M, hM⟩, hdμsupp, happrox⟩ := hhol t₀ ht₀
  have hM0 : 0 ≤ max M 0 := le_max_right M 0
  have hM' : ∀ᵐ z ∂volume, ‖dμ z‖ ≤ max M 0 :=
    hM.mono fun z hz ↦ hz.trans (le_max_left M 0)
  have hq : (4 / 3 : ℝ≥0∞) < 2 := four_thirds_lt_two
  set K_R : ℝ :=
    Real.pi⁻¹ * (eLpNorm (truncatedCauchyKernel (R + ‖w‖)) (4 / 3) volume).toReal
  have hmBall : NullMeasurableSet (closedBall (0 : ℂ) R) volume :=
    measurableSet_closedBall.nullMeasurableSet
  let evalCauchy : Lp ℂ (4 : ℝ≥0∞) volume →L[ℂ] ℂ :=
    LinearMap.mkContinuous
      { toFun := fun u ↦ cauchyTransform ((closedBall (0 : ℂ) R).indicator (u : ℂ → ℂ)) w
        map_add' := fun u v ↦ by
          have hu : Integrable
              (fun z ↦ (w - z)⁻¹ • (closedBall (0 : ℂ) R).indicator (u : ℂ → ℂ) z)
              volume :=
            integrable_sub_inv_smul_of_memLp (p := 4) (q := 4 / 3) hq
              ((Lp.memLp u).indicator hmBall) support_indicator_subset w
          have hv : Integrable
              (fun z ↦ (w - z)⁻¹ • (closedBall (0 : ℂ) R).indicator (v : ℂ → ℂ) z)
              volume :=
            integrable_sub_inv_smul_of_memLp (p := 4) (q := 4 / 3) hq
              ((Lp.memLp v).indicator hmBall) support_indicator_subset w
          simp only [cauchyTransform_apply]
          rw [← smul_add, ← integral_add hu hv]
          congr 1
          refine integral_congr_ae ?_
          filter_upwards [Lp.coeFn_add u v] with z hz
          by_cases hmem : z ∈ closedBall (0 : ℂ) R
          · simp only [indicator_of_mem hmem, hz, Pi.add_apply, smul_add]
          · simp [indicator_of_notMem hmem]
        map_smul' := fun c u ↦ by
          simp only [cauchyTransform_apply, RingHom.id_apply]
          rw [smul_comm c (Real.pi : ℂ)⁻¹]
          congr 1
          rw [← integral_smul]
          refine integral_congr_ae ?_
          filter_upwards [Lp.coeFn_smul c u] with z hz
          by_cases hmem : z ∈ closedBall (0 : ℂ) R
          · simp only [indicator_of_mem hmem, hz, Pi.smul_apply, smul_eq_mul]
            ring
          · simp [indicator_of_notMem hmem] }
      K_R fun u ↦ by
        have hw_mem : w ∈ closedBall (0 : ℂ) ‖w‖ := by simp
        have h1 := norm_cauchyTransform_le (p := 4) (q := 4 / 3) hq
          ((Lp.memLp u).indicator hmBall) support_indicator_subset hw_mem
        refine h1.trans ?_
        rw [Lp.norm_def]
        exact mul_le_mul_of_nonneg_left
          (ENNReal.toReal_mono (Lp.memLp u).eLpNorm_lt_top.ne
            (eLpNorm_indicator_le (u : ℂ → ℂ) hmBall))
          (by positivity)
  let A : ℂ → (Lp ℂ (4 : ℝ≥0∞) volume →L[ℂ]
      Lp ℂ (4 : ℝ≥0∞) volume) := fun t ↦
    if ht : t ∈ Ω then
      ContinuousLinearMap.id ℂ _ - beltramiOpL4 (μ t) (hμm t ht) beltramiEps_pos.le (hμb t ht)
    else ContinuousLinearMap.id ℂ _
  let dA : Lp ℂ (4 : ℝ≥0∞) volume →L[ℂ] Lp ℂ (4 : ℝ≥0∞) volume :=
    -(beltramiOpL4 dμ hdμm hM0 hM')
  have hA_deriv : HasDerivAt A dA t₀ := by
    rw [hasDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
    intro ε hε
    set ε' := ε / (‖beurlingT4‖ + 1)
    have hε' : 0 < ε' := div_pos hε (by linarith [norm_nonneg beurlingT4])
    obtain ⟨δ₁, hδ₁, hball⟩ := Metric.isOpen_iff.mp hΩ t₀ ht₀
    obtain ⟨δ₂, hδ₂, hδ₂_spec⟩ := happrox ε' hε'
    refine Metric.eventually_nhds_iff.mpr
      ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun s hs ↦ ?_⟩
    rw [dist_zero_right] at hs
    have hs1 : dist (t₀ + s) t₀ < δ₁ := by
      simpa [dist_eq_norm] using hs.trans_le (min_le_left _ _)
    have ht_mem : t₀ + s ∈ Ω := hball hs1
    have hbound := hδ₂_spec (t₀ + s) ht_mem (by simpa using hs.trans_le (min_le_right _ _))
    have hbound' : ∀ᵐ z ∂volume,
        ‖μ (t₀ + s) z - μ t₀ z - s * dμ z‖ ≤ ε' * ‖s‖ := by
      simpa using hbound
    have hnorm_op :
        ‖A (t₀ + s) - A t₀ - s • dA‖ ≤ ε' * ‖s‖ * ‖beurlingT4‖ := by
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u ↦ ?_
      have hdiff_eq : (A (t₀ + s) - A t₀ - s • dA) u =
          -(mulLp4CLM (fun z ↦ μ (t₀ + s) z - μ t₀ z - s * dμ z)
            (((hμm (t₀ + s) ht_mem).sub (hμm t₀ ht₀)).sub (hdμm.const_mul s))
            (by positivity) hbound' (beurlingT4 u)) := by
        apply Lp.ext
        filter_upwards [Lp.coeFn_sub ((A (t₀ + s) - A t₀) u) ((s • dA) u),
          Lp.coeFn_sub (A (t₀ + s) u) (A t₀ u),
          Lp.coeFn_sub u (beltramiOpL4 (μ (t₀ + s)) (hμm _ ht_mem) beltramiEps_pos.le
            (hμb _ ht_mem) u),
          Lp.coeFn_sub u (beltramiOpL4 (μ t₀) (hμm _ ht₀) beltramiEps_pos.le
            (hμb _ ht₀) u),
          coeFn_mulLp4CLM (μ (t₀ + s)) (hμm _ ht_mem) beltramiEps_pos.le (hμb _ ht_mem)
            (beurlingT4 u),
          coeFn_mulLp4CLM (μ t₀) (hμm _ ht₀) beltramiEps_pos.le (hμb _ ht₀) (beurlingT4 u),
          Lp.coeFn_smul s (dA u),
          Lp.coeFn_neg (beltramiOpL4 dμ hdμm hM0 hM' u),
          coeFn_mulLp4CLM dμ hdμm hM0 hM' (beurlingT4 u),
          Lp.coeFn_neg (mulLp4CLM (fun z ↦ μ (t₀ + s) z - μ t₀ z - s * dμ z)
            (((hμm (t₀ + s) ht_mem).sub (hμm t₀ ht₀)).sub (hdμm.const_mul s))
            (by positivity) hbound' (beurlingT4 u)),
          coeFn_mulLp4CLM (fun z ↦ μ (t₀ + s) z - μ t₀ z - s * dμ z)
            (((hμm (t₀ + s) ht_mem).sub (hμm t₀ ht₀)).sub (hdμm.const_mul s))
            (by positivity) hbound' (beurlingT4 u)]
          with z h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
        simp only [FunLike.coe_sub, FunLike.coe_smul, FunLike.coe_neg,
          ContinuousLinearMap.id_apply, A, ht_mem, ht₀, ↓reduceDIte,
          Pi.sub_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul, dA, beltramiOpL4,
          ContinuousLinearMap.comp_apply] at h1 h2 h3 h4 h7 h8 h10 ⊢
        rw [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]
        ring
      rw [hdiff_eq, norm_neg]
      calc ‖mulLp4CLM (fun z ↦ μ (t₀ + s) z - μ t₀ z - s * dμ z) _ _ _ (beurlingT4 u)‖
          ≤ (ε' * ‖s‖) * ‖beurlingT4 u‖ :=
            (ContinuousLinearMap.le_opNorm _ _).trans
              (mul_le_mul_of_nonneg_right (norm_mulLp4CLM_le _ _ _ _) (norm_nonneg _))
        _ ≤ (ε' * ‖s‖) * (‖beurlingT4‖ * ‖u‖) :=
            mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ u) (by positivity)
        _ = ε' * ‖s‖ * ‖beurlingT4‖ * ‖u‖ := by ring
    refine hnorm_op.trans ?_
    have hle1 : ‖beurlingT4‖ / (‖beurlingT4‖ + 1) ≤ 1 :=
      (div_le_one (by linarith [norm_nonneg beurlingT4])).mpr (by linarith)
    calc ε' * ‖s‖ * ‖beurlingT4‖
        = ε * (‖beurlingT4‖ / (‖beurlingT4‖ + 1)) * ‖s‖ := by simp only [ε']; ring
      _ ≤ ε * 1 * ‖s‖ := by gcongr
      _ = ε * ‖s‖ := by ring
  let rhs : ℂ → Lp ℂ (4 : ℝ≥0∞) volume := fun t ↦
    if ht : t ∈ Ω then
      (memLp4_of_support_subset_closedBall (hμm t ht) (hμb t ht) (hsupp t ht)).toLp (μ t)
    else 0
  let drhs : Lp ℂ (4 : ℝ≥0∞) volume :=
    (memLp4_of_support_subset_closedBall hdμm hM' hdμsupp).toLp dμ
  have hrhs_deriv : HasDerivAt rhs drhs t₀ := by
    rw [hasDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
    intro ε hε
    set V4 : ℝ := ((volume (closedBall (0 : ℂ) R)).toReal) ^ (1 / 4 : ℝ) + 1
    have hV4_pos : 0 < V4 := by positivity
    obtain ⟨δ₁, hδ₁, hball⟩ := Metric.isOpen_iff.mp hΩ t₀ ht₀
    obtain ⟨δ₂, hδ₂, hδ₂_spec⟩ := happrox (ε / V4) (div_pos hε hV4_pos)
    refine Metric.eventually_nhds_iff.mpr
      ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun s hs ↦ ?_⟩
    rw [dist_zero_right] at hs
    have hs1 : dist (t₀ + s) t₀ < δ₁ := by
      simpa [dist_eq_norm] using hs.trans_le (min_le_left _ _)
    have ht_mem : t₀ + s ∈ Ω := hball hs1
    have hbound := hδ₂_spec (t₀ + s) ht_mem (by simpa using hs.trans_le (min_le_right _ _))
    have hcoeff : ((rhs (t₀ + s) - rhs t₀ - s • drhs :
          Lp ℂ (4 : ℝ≥0∞) volume) : ℂ → ℂ) =ᵐ[volume]
        fun z ↦ μ (t₀ + s) z - μ t₀ z - s * dμ z := by
      filter_upwards [Lp.coeFn_sub (rhs (t₀ + s) - rhs t₀) (s • drhs),
        Lp.coeFn_sub (rhs (t₀ + s)) (rhs t₀),
        (memLp4_of_support_subset_closedBall (hμm _ ht_mem) (hμb _ ht_mem)
          (hsupp _ ht_mem)).coeFn_toLp,
        (memLp4_of_support_subset_closedBall (hμm _ ht₀) (hμb _ ht₀)
          (hsupp _ ht₀)).coeFn_toLp,
        Lp.coeFn_smul s drhs,
        (memLp4_of_support_subset_closedBall hdμm hM' hdμsupp).coeFn_toLp]
        with z h1 h2 h3 h4 h5 h6
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at h1 h2 h5
      rw [h1, h2, h5]
      simp only [rhs, ht_mem, ht₀, ↓reduceDIte, drhs]
      rw [h3, h4, h6]
    rw [Lp.norm_def, eLpNorm_congr_ae hcoeff]
    have hle_ind : eLpNorm (fun z ↦ μ (t₀ + s) z - μ t₀ z - s * dμ z) 4 volume ≤
        eLpNorm ((closedBall (0 : ℂ) R).indicator (fun _ ↦ (ε / V4) * ‖s‖)) 4 volume := by
      refine eLpNorm_mono_ae (((hμm _ ht_mem).sub (hμm _ ht₀)).sub (hdμm.const_mul s)) ?_
      filter_upwards [hbound] with z hz
      by_cases hmem : z ∈ closedBall (0 : ℂ) R
      · rw [indicator_of_mem hmem, Real.norm_of_nonneg (by positivity)]
        simpa using hz
      · have h1 : μ (t₀ + s) z = 0 := notMem_support.mp fun h ↦ hmem (hsupp _ ht_mem h)
        have h2 : μ t₀ z = 0 := notMem_support.mp fun h ↦ hmem (hsupp _ ht₀ h)
        have h3 : dμ z = 0 := notMem_support.mp fun h ↦ hmem (hdμsupp h)
        rw [h1, h2, h3, indicator_of_notMem hmem]; simp
    have hind_eq :
        eLpNorm ((closedBall (0 : ℂ) R).indicator (fun _ ↦ (ε / V4) * ‖s‖)) 4 volume =
        ENNReal.ofReal ((ε / V4) * ‖s‖) *
          (volume (closedBall (0 : ℂ) R)) ^ (1 / 4 : ℝ) := by
      rw [eLpNorm_indicator_const (p := (4 : ℝ≥0∞)) hmBall (by norm_num) ENNReal.ofNat_ne_top,
        Real.eNorm_eq_ofReal (by positivity)]
      norm_num
    have hfin : ENNReal.ofReal ((ε / V4) * ‖s‖) *
        (volume (closedBall (0 : ℂ) R)) ^ (1 / 4 : ℝ) ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (ENNReal.rpow_ne_top_of_nonneg (by positivity) measure_closedBall_lt_top.ne)
    calc (eLpNorm (fun z ↦ μ (t₀ + s) z - μ t₀ z - s * dμ z) 4 volume).toReal
        ≤ (ENNReal.ofReal ((ε / V4) * ‖s‖) *
            (volume (closedBall (0 : ℂ) R)) ^ (1 / 4 : ℝ)).toReal :=
          ENNReal.toReal_mono hfin (hle_ind.trans_eq hind_eq)
      _ = (ε / V4) * ‖s‖ * ((volume (closedBall (0 : ℂ) R)).toReal) ^ (1 / 4 : ℝ) := by
          rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_rpow]
      _ ≤ (ε / V4) * ‖s‖ * V4 := by
          gcongr
          dsimp only [V4]; linarith
      _ = ε * ‖s‖ := by field_simp
  have hA0_inv : (A t₀).IsInvertible := by
    simp only [A, ht₀, ↓reduceDIte]
    exact isInvertible_id_sub_beltramiOpL4 (μ t₀) (hμm t₀ ht₀) (hμb t₀ ht₀)
  have hsol_deriv : DifferentiableAt ℂ (fun t ↦ (A t).inverse (rhs t)) t₀ :=
    (hA_deriv.clm_inverse_apply_of_completeSpace hA0_inv hrhs_deriv).differentiableAt
  have heval_deriv : DifferentiableAt ℂ (fun t ↦ w + evalCauchy ((A t).inverse (rhs t))) t₀ :=
    (differentiableAt_const w).add (evalCauchy.differentiableAt.comp t₀ hsol_deriv)
  have hval_eq : ∀ t (ht : t ∈ Ω),
      F t = w + evalCauchy ((A t).inverse (rhs t)) := fun t ht ↦ by
    rw [hF t ht, beltramiMap]
    congr 1
    have hinv_eq :
        (A t).inverse (rhs t) = beltramiSourceLp (hμm t ht) (hμb t ht) (hsupp t ht) := by
      have hAt : A t = ((beltramiInvL4 (μ t) (hμm t ht) (hμb t ht)).symm :
          Lp ℂ (4 : ℝ≥0∞) volume →L[ℂ] _) := by
        simp only [A, ht, ↓reduceDIte, beltramiInvL4_spec]
      rw [hAt, ContinuousLinearMap.inverse_equiv]
      simp [rhs, ht, beltramiSourceLp]
    rw [hinv_eq]
    change cauchyTransform (beltramiSource (hμm t ht) (hμb t ht) (hsupp t ht)) w =
      cauchyTransform ((closedBall (0 : ℂ) R).indicator
        (beltramiSourceLp (hμm t ht) (hμb t ht) (hsupp t ht) : ℂ → ℂ)) w
    simp only [cauchyTransform_apply]
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [beltramiSource_ae_eq_beltramiSourceLp (hμm t ht) (hμb t ht) (hsupp t ht)]
      with z hz
    by_cases hmem : z ∈ closedBall (0 : ℂ) R
    · rw [indicator_of_mem hmem, hz]
    · have hz0 : beltramiSource (hμm t ht) (hμb t ht) (hsupp t ht) z = 0 :=
        notMem_support.mp fun h ↦ hmem (support_beltramiSource_subset (hμm t ht) (hμb t ht)
          (hsupp t ht) h)
      rw [hz0, indicator_of_notMem hmem]
  exact heval_deriv.differentiableWithinAt.congr_of_eventuallyEq
    (eventually_nhdsWithin_of_forall fun t ht ↦ hval_eq t ht) (hval_eq t₀ ht₀)

end LinearBeltramiL4

section HolderAndUniqueness

/-- Standard sequence of smooth normalized bump mollifiers of radii `1/(m+1)`. -/
private noncomputable def stdBump (m : ℕ) : ContDiffBump (0 : ℂ) :=
  ⟨1 / (2 * (m + 1 : ℝ)), 1 / (m + 1 : ℝ), by positivity, by
    have hm : (0 : ℝ) < m + 1 := by positivity
    exact div_lt_div_of_pos_left one_pos hm (by linarith)⟩

private theorem tendsto_stdBump_rOut : Tendsto (fun m ↦ (stdBump m).rOut) atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

private theorem support_stdBump_convolution_subset {h : ℂ → ℂ} {R : ℝ}
    (hsupp : support h ⊆ closedBall (0 : ℂ) R) (m : ℕ) :
    support ((stdBump m).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] h) ⊆
      closedBall (0 : ℂ) (max R 0 + 1) := by
  intro z hz
  by_contra hnot
  apply hz
  refine integral_eq_zero_of_ae (.of_forall fun t ↦ ?_)
  by_cases ht : t ∈ closedBall (0 : ℂ) (1 / (m + 1 : ℝ))
  · have hzt : z - t ∉ closedBall (0 : ℂ) R := by
      intro hmem; apply hnot
      rw [mem_closedBall_zero_iff] at ht hmem ⊢
      have hm1 : (1 : ℝ) / (m + 1 : ℝ) ≤ 1 :=
        div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) m]) (by positivity)
      have htri : ‖z‖ ≤ ‖z - t‖ + ‖t‖ := by simpa using norm_add_le (z - t) t
      linarith [le_max_left R 0]
    have hz0 : h (z - t) = 0 := notMem_support.mp fun h0 ↦ hzt (hsupp h0)
    simp [hz0]
  · have ht0 : (stdBump m).normed volume t = 0 := by
      rw [ContDiffBump.normed_def, div_eq_zero_iff]; left
      refine (stdBump m).zero_of_le_dist ?_
      rw [mem_closedBall_zero_iff, not_le] at ht
      simpa [dist_zero_right, stdBump] using ht.le
    simp [ht0]

/-- Universal $1/2$-Hölder constant for the Cauchy transform on compactly supported $L^4$ data. -/
theorem exists_holder_cauchyTransform_memLp4 :
    ∃ C : ℝ, 0 < C ∧ ∀ {h : ℂ → ℂ} {R : ℝ},
      MemLp h (4 : ℝ≥0∞) volume → support h ⊆ closedBall (0 : ℂ) R →
      ∀ x y : ℂ, ‖cauchyTransform h x - cauchyTransform h y‖ ≤
        C * (eLpNorm h 4 volume).toReal * ‖x - y‖ ^ (1 / 2 : ℝ) := by
  obtain ⟨Ccz, hCcz⟩ := exists_eLpNorm_fderiv_cauchyTransform_le (F := ℂ) (p := 4)
    (by norm_num) ENNReal.ofNat_ne_top
  have hn : Module.finrank ℝ ℂ = 2 := Complex.finrank_real_complex
  have hp : (Module.finrank ℝ ℂ : ℝ≥0) < 4 := by rw [hn]; norm_num
  set Cm : ℝ := 2 ^ (2 + 1) / ((2 : ℕ) * (volume : Measure ℂ).real (ball 0 1)) *
    ((2 : ℕ) * (volume : Measure ℂ).real (ball 0 1) * ((4 : ℝ≥0) - 1) /
      ((4 : ℝ≥0) - (2 : ℕ))) ^
      (1 - 1 / ((4 : ℝ≥0) : ℝ)) * (2 : ℝ) ^ (1 / 2 : ℝ)
  have hCm_nn : 0 ≤ Cm := by
    have hvol : 0 ≤ (volume : Measure ℂ).real (ball 0 1) := measureReal_nonneg
    have h1 : 0 ≤ ((2 : ℕ) : ℝ) * (volume : Measure ℂ).real (ball 0 1) *
        ((4 : ℝ≥0) - 1) / ((4 : ℝ≥0) - (2 : ℕ)) := by norm_num; positivity
    exact mul_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg h1 _)) (by positivity)
  refine ⟨Cm * Ccz + 1, by positivity, fun {h} {R} hh hsupp x y ↦ ?_⟩
  set hm : ℕ → ℂ → ℂ := fun m ↦
    (stdBump m).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] h
  have hlimL4 : Tendsto (fun m ↦ eLpNorm (hm m - h) 4 volume) atTop (𝓝 0) :=
    tendsto_eLpNorm_normed_convolution_sub ENNReal.ofNat_ne_top tendsto_stdBump_rOut hh
  have hsupp_m : ∀ m, support (hm m) ⊆ closedBall (0 : ℂ) (max R 0 + 1) :=
    support_stdBump_convolution_subset hsupp
  have hh_int : Integrable h volume := by
    have : IsFiniteMeasure (volume.restrict (closedBall (0 : ℂ) R)) :=
      isFiniteMeasure_restrict.2 measure_closedBall_lt_top.ne
    have h2 := (integrable_indicator_iff measurableSet_closedBall).2
      ((hh.restrict (closedBall (0 : ℂ) R)).integrable (by norm_num))
    rwa [indicator_eq_self.2 hsupp] at h2
  have hcm : ∀ m, ContDiff ℝ (∞ : ℕ∞ω) (hm m) := fun m ↦
    ((stdBump m).hasCompactSupport_normed).contDiff_convolution_left
      (ContinuousLinearMap.lsmul ℝ ℝ) ((stdBump m).contDiff_normed) hh_int.locallyIntegrable
  have hcomp_m : ∀ m, HasCompactSupport (hm m) := fun m ↦
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (max R 0 + 1)) (hsupp_m m)
  have hbound_m : ∀ m, ‖cauchyTransform (hm m) x - cauchyTransform (hm m) y‖ ≤
      Cm * Ccz * (eLpNorm (hm m) 4 volume).toReal * ‖x - y‖ ^ (1 / 2 : ℝ) := by
    intro m
    have hu : ContDiff ℝ 1 (cauchyTransform (hm m)) :=
      ((hcomp_m m).contDiff_cauchyTransform (hcm m)).of_le (by simp)
    have hmor := enorm_sub_le_of_contDiff_of_finrank_lt (μ := volume) hu x y hp
    have hcz := hCcz (hm m) (hcomp_m m) (hcm m)
    have hmul_rpow : (2 * ‖x - y‖) ^ (1 / 2 : ℝ) =
        (2 : ℝ) ^ (1 / 2 : ℝ) * ‖x - y‖ ^ (1 / 2 : ℝ) :=
      Real.mul_rpow zero_le_two (norm_nonneg _)
    have hfin_hm : eLpNorm (hm m) 4 volume ≠ ⊤ :=
      ((hcm m).continuous.memLp_of_hasCompactSupport (hcomp_m m)).eLpNorm_lt_top.ne
    have hfin_rhs : ENNReal.ofReal (Cm * ‖x - y‖ ^ (1 / 2 : ℝ)) *
        ((Ccz : ℝ≥0∞) * eLpNorm (hm m) 4 volume) ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top hfin_hm)
    have hstep : ‖cauchyTransform (hm m) x - cauchyTransform (hm m) y‖ₑ ≤
        ENNReal.ofReal (Cm * ‖x - y‖ ^ (1 / 2 : ℝ)) *
          ((Ccz : ℝ≥0∞) * eLpNorm (hm m) 4 volume) := by
      refine hmor.trans ?_
      have heq_const : 2 ^ (Module.finrank ℝ ℂ + 1) /
          ((Module.finrank ℝ ℂ : ℝ) * (volume : Measure ℂ).real (ball 0 1)) *
          ((Module.finrank ℝ ℂ : ℝ) * (volume : Measure ℂ).real (ball 0 1) *
            ((4 : ℝ≥0) - 1) /
            ((4 : ℝ≥0) - (Module.finrank ℝ ℂ : ℝ))) ^ (1 - 1 / ((4 : ℝ≥0) : ℝ)) *
          (2 * ‖x - y‖) ^ (1 - (Module.finrank ℝ ℂ : ℝ) / ((4 : ℝ≥0) : ℝ)) =
          Cm * ‖x - y‖ ^ (1 / 2 : ℝ) := by
        rw [hn]
        have hexp : (1 - ((2 : ℕ) : ℝ) / ((4 : ℝ≥0) : ℝ)) = 1 / 2 := by norm_num
        rw [hexp, hmul_rpow]
        dsimp only [Cm]
        ring
      rw [heq_const]
      gcongr
      simpa using hcz
    have hreal := ENNReal.toReal_mono hfin_rhs hstep
    rw [toReal_eNorm, ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (mul_nonneg hCm_nn (Real.rpow_nonneg (norm_nonneg _) _)),
      ENNReal.coe_toReal] at hreal
    linarith
  have hpt : ∀ w : ℂ,
      Tendsto (fun m ↦ cauchyTransform (hm m) w) atTop (𝓝 (cauchyTransform h w)) := by
    intro w
    rw [Metric.tendsto_nhds]
    intro ε hε
    set R' := max R 0 + 1
    have hsupp_sub : ∀ m, support (hm m - h) ⊆ closedBall (0 : ℂ) R' := by
      intro m z hz
      by_cases h1 : hm m z ≠ 0
      · exact hsupp_m m h1
      · push Not at h1
        have h2 : h z ≠ 0 := fun h0 ↦ hz (by simp [h1, h0])
        exact closedBall_subset_closedBall (by linarith [le_max_left R 0]) (hsupp h2)
    have hdiff_eq : ∀ m, cauchyTransform (hm m) w - cauchyTransform h w =
        cauchyTransform (hm m - h) w := fun m ↦ by
      have hi1 := integrable_sub_inv_smul_of_memLp (p := 4) (q := 4 / 3) four_thirds_lt_two
        ((hcm m).continuous.memLp_of_hasCompactSupport (hcomp_m m)) (hsupp_m m) w
      have hi2 := integrable_sub_inv_smul_of_memLp (p := 4) (q := 4 / 3) four_thirds_lt_two
        hh hsupp w
      simp only [cauchyTransform_apply]
      rw [← smul_sub, ← integral_sub hi1 hi2]
      congr 1
      refine integral_congr_ae (.of_forall fun z ↦ ?_)
      simp only [Pi.sub_apply, smul_eq_mul]; ring
    set Kw : ℝ :=
      Real.pi⁻¹ * (eLpNorm (truncatedCauchyKernel (R' + ‖w‖)) (4 / 3) volume).toReal
    have hlim_real :
        Tendsto (fun m ↦ Kw * (eLpNorm (hm m - h) 4 volume).toReal) atTop (𝓝 0) := by
      have h0 : Tendsto (fun m ↦ (eLpNorm (hm m - h) 4 volume).toReal) atTop (𝓝 0) := by
        simpa only [Function.comp_def, ENNReal.toReal_zero] using
          (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hlimL4
      simpa using h0.const_mul Kw
    filter_upwards [(Metric.tendsto_nhds.mp hlim_real) ε hε] with m hmε
    rw [dist_eq_norm, hdiff_eq m]
    have hmem_sub : MemLp (hm m - h) 4 volume :=
      ((hcm m).continuous.memLp_of_hasCompactSupport (hcomp_m m)).sub hh
    have hnb := norm_cauchyTransform_le (p := 4) (q := 4 / 3) four_thirds_lt_two
      hmem_sub (hsupp_sub m) (by simp : w ∈ closedBall (0 : ℂ) ‖w‖)
    have hKw_lt : Kw * (eLpNorm (hm m - h) 4 volume).toReal < ε := by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hmε
      exact hmε
    exact hnb.trans_lt hKw_lt
  have hnorm_lim : Tendsto (fun m ↦ (eLpNorm (hm m) 4 volume).toReal) atTop
      (𝓝 (eLpNorm h 4 volume).toReal) := by
    have hnormLp : Tendsto (fun m ↦
        ‖((hcm m).continuous.memLp_of_hasCompactSupport (hcomp_m m)
          (p := (4 : ℝ≥0∞)) (μ := volume)).toLp (hm m)‖)
        atTop (𝓝 ‖hh.toLp h‖) := by
      refine Tendsto.norm ?_
      rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm']
      refine hlimL4.congr fun m ↦ eLpNorm_congr_ae ?_
      filter_upwards [((hcm m).continuous.memLp_of_hasCompactSupport (hcomp_m m)).coeFn_toLp,
        hh.coeFn_toLp] with z h1 h2
      simp only [Pi.sub_apply]
      rw [h1, h2]
    simpa [Lp.norm_toLp] using hnormLp
  have hlim_lhs :
      Tendsto (fun m ↦ ‖cauchyTransform (hm m) x - cauchyTransform (hm m) y‖) atTop
      (𝓝 ‖cauchyTransform h x - cauchyTransform h y‖) :=
    ((hpt x).sub (hpt y)).norm
  have hlim_rhs : Tendsto (fun m ↦
      Cm * Ccz * (eLpNorm (hm m) 4 volume).toReal * ‖x - y‖ ^ (1 / 2 : ℝ))
      atTop (𝓝 (Cm * Ccz * (eLpNorm h 4 volume).toReal * ‖x - y‖ ^ (1 / 2 : ℝ))) :=
    ((hnorm_lim.const_mul (Cm * Ccz)).mul_const _)
  have hfinal : ‖cauchyTransform h x - cauchyTransform h y‖ ≤
      Cm * Ccz * (eLpNorm h 4 volume).toReal * ‖x - y‖ ^ (1 / 2 : ℝ) :=
    le_of_tendsto_of_tendsto hlim_lhs hlim_rhs (.of_forall hbound_m)
  refine hfinal.trans ?_
  have hnn : 0 ≤ (eLpNorm h 4 volume).toReal * ‖x - y‖ ^ (1 / 2 : ℝ) := by positivity
  nlinarith

/-- Any `C¹` function `u : ℂ → ℂ` with compactly supported `bar∂ u` and `u → 0` at `∞`
equals `cauchyTransform (bar∂ u)` everywhere, and `∂ u = beurlingT4 (bar∂ u)` a.e. -/
theorem eq_cauchyTransform_of_contDiff_tendsto_zero {u : ℂ → ℂ} (hu : ContDiff ℝ 1 u)
    (hsupp : HasCompactSupport (fun z ↦ conjWirtingerDeriv u z 1))
    (hf_mem : MemLp (fun z ↦ conjWirtingerDeriv u z 1) (4 : ℝ≥0∞) volume)
    (hinf : Tendsto u (cobounded ℂ) (𝓝 0)) :
    (∀ w : ℂ, u w = cauchyTransform (fun z ↦ conjWirtingerDeriv u z 1) w) ∧
    (fun z ↦ wirtingerDeriv u z 1) =ᵐ[volume] beurlingT4 (hf_mem.toLp _) := by
  set f : ℂ → ℂ := fun z ↦ conjWirtingerDeriv u z 1
  have hf_cont : Continuous f := by
    have hd := hu.continuous_fderiv one_ne_zero
    simp only [f, conjWirtingerDeriv_apply, smul_eq_mul, mul_one]
    fun_prop
  have hf_int : Integrable f volume := hf_cont.integrable_of_hasCompactSupport hsupp
  have hw_u : HasWeakConjWirtingerDerivOn volume ⊤ u f :=
    hasWeakConjWirtingerDerivOn_of_contDiffOn hu.contDiffOn
  have hw_Pf : HasWeakConjWirtingerDerivOn volume ⊤ (cauchyTransform f) f :=
    hasWeakConjWirtingerDerivOn_cauchyTransform hf_int ⊤
  have hw_diff : HasWeakConjWirtingerDerivOn volume ⊤ (u - cauchyTransform f) 0 := by
    simpa [sub_self] using hw_u.sub hw_Pf
  have hPf_cont : Continuous (cauchyTransform f) := by
    obtain ⟨C, _, hC⟩ := exists_holder_cauchyTransform_memLp4
    obtain ⟨R, hR⟩ := hsupp.isCompact.isBounded.subset_closedBall 0
    have hsub : support f ⊆ closedBall 0 R := (subset_tsupport f).trans hR
    rw [continuous_iff_continuousAt]
    intro w
    rw [Metric.continuousAt_iff]
    intro ε hε
    set M := C * (eLpNorm f 4 volume).toReal + 1
    have hM : 0 < M := by positivity
    refine ⟨(ε / M) ^ 2, by positivity, fun z hz ↦ ?_⟩
    rw [dist_eq_norm] at hz ⊢
    calc ‖cauchyTransform f z - cauchyTransform f w‖
        ≤ C * (eLpNorm f 4 volume).toReal * ‖z - w‖ ^ (1 / 2 : ℝ) := hC hf_mem hsub z w
      _ ≤ M * ‖z - w‖ ^ (1 / 2 : ℝ) := by
          gcongr; dsimp only [M]; linarith
      _ < M * ((ε / M) ^ 2) ^ (1 / 2 : ℝ) := by
          gcongr
      _ = ε := by
          rw [← Real.rpow_natCast (ε / M) 2, ← Real.rpow_mul (by positivity)]
          norm_num
          field_simp
  have hdiff_hol : Differentiable ℂ (u - cauchyTransform f) := by
    rw [← differentiableOn_univ]
    exact hw_diff.differentiableOn (hu.continuous.sub hPf_cont).continuousOn
  have hdiff_inf : Tendsto (u - cauchyTransform f) (cobounded ℂ) (𝓝 0) := by
    have h0 : Tendsto (u - cauchyTransform f) (cobounded ℂ) (𝓝 (0 - 0)) :=
      hinf.sub (hsupp.tendsto_cauchyTransform_cobounded hf_int)
    simpa only [sub_zero] using h0
  have hdiff_bdd : Bornology.IsBounded (range (u - cauchyTransform f)) := by
    have hev : ∀ᶠ w in cobounded ℂ, ‖(u - cauchyTransform f) w‖ < 1 := by
      filter_upwards [(Metric.tendsto_nhds.mp hdiff_inf) 1 one_pos] with w hw
      simpa [dist_zero_right] using hw
    obtain ⟨R₀, _, hR₀⟩ :=
      (Metric.hasBasis_cobounded_compl_closedBall (0 : ℂ)).eventually_iff.mp hev
    obtain ⟨M₀, hM₀⟩ := (isCompact_closedBall (0 : ℂ) R₀).exists_bound_of_continuousOn
      hdiff_hol.continuous.continuousOn
    rw [Metric.isBounded_iff_subset_closedBall (0 : ℂ)]
    refine ⟨max M₀ 1, ?_⟩
    rintro _ ⟨w, rfl⟩
    rw [mem_closedBall_zero_iff]
    by_cases hw : w ∈ closedBall (0 : ℂ) R₀
    · exact (hM₀ w hw).trans (le_max_left _ _)
    · exact (hR₀ hw).le.trans (le_max_right _ _)
  obtain ⟨c, hc⟩ := hdiff_hol.exists_const_forall_eq_of_bounded hdiff_bdd
  have hc0 : c = 0 := by
    have hlim : Tendsto (fun _ : ℂ ↦ c) (cobounded ℂ) (𝓝 0) :=
      hdiff_inf.congr fun w ↦ hc w
    exact tendsto_nhds_unique tendsto_const_nhds hlim
  have hu_eq : ∀ w : ℂ, u w = cauchyTransform f w := fun w ↦ by
    have h0 := hc w
    rw [hc0, Pi.sub_apply] at h0
    exact sub_eq_zero.mp h0
  refine ⟨hu_eq, ?_⟩
  set fm : ℕ → ℂ → ℂ := fun m ↦
    (stdBump m).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f
  have hfm_cont : ∀ m, ContDiff ℝ (∞ : ℕ∞ω) (fm m) := fun m ↦
    ((stdBump m).hasCompactSupport_normed).contDiff_convolution_left
      (ContinuousLinearMap.lsmul ℝ ℝ) ((stdBump m).contDiff_normed) hf_int.locallyIntegrable
  obtain ⟨R₀, hR₀⟩ := hsupp.isCompact.isBounded.subset_closedBall 0
  have hfm_supp : ∀ m, support (fm m) ⊆ closedBall (0 : ℂ) (max R₀ 0 + 1) :=
    support_stdBump_convolution_subset ((subset_tsupport f).trans hR₀)
  have hfm_comp : ∀ m, HasCompactSupport (fm m) := fun m ↦
    HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall 0 (max R₀ 0 + 1)) (hfm_supp m)
  have hfm_L4 : Tendsto (fun m ↦ ((hfm_cont m).continuous.memLp_of_hasCompactSupport
      (hfm_comp m)).toLp (fm m)) atTop (𝓝 (hf_mem.toLp f)) := by
    rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm']
    refine (tendsto_eLpNorm_normed_convolution_sub ENNReal.ofNat_ne_top
      tendsto_stdBump_rOut hf_mem).congr fun m ↦ eLpNorm_congr_ae ?_
    filter_upwards [((hfm_cont m).continuous.memLp_of_hasCompactSupport (hfm_comp m)).coeFn_toLp,
      hf_mem.coeFn_toLp] with z h1 h2
    simp only [Pi.sub_apply]
    rw [h1, h2]
  have hB_lim : Tendsto (fun m ↦ beurlingT4 (((hfm_cont m).continuous.memLp_of_hasCompactSupport
      (hfm_comp m)).toLp (fm m))) atTop (𝓝 (beurlingT4 (hf_mem.toLp f))) :=
    (beurlingT4.continuous.tendsto _).comp hfm_L4
  have hdu_cont : Continuous (fun z ↦ wirtingerDeriv u z 1) := by
    have hd := hu.continuous_fderiv one_ne_zero
    simp only [wirtingerDeriv_apply, smul_eq_mul, mul_one]
    fun_prop
  set g : ℂ → ℂ := fun z ↦
    wirtingerDeriv u z 1 - (beurlingT4 (hf_mem.toLp f) : ℂ → ℂ) z
  have hT_loc : LocallyIntegrable (beurlingT4 (hf_mem.toLp f) : ℂ → ℂ) volume :=
    (Lp.memLp (beurlingT4 (hf_mem.toLp f))).locallyIntegrable (by norm_num)
  have hg_loc : LocallyIntegrableOn g univ volume :=
    (hdu_cont.locallyIntegrable.sub hT_loc).locallyIntegrableOn _
  have hint_zero : ∀ ψ : ℂ → ℝ, ContDiff ℝ (∞ : ℕ∞ω) ψ →
      HasCompactSupport ψ → tsupport ψ ⊆ univ → ∫ z, ψ z • g z ∂volume = 0 := by
    intro ψ hψ hψc _
    let φ : 𝓓((⊤ : TopologicalSpace.Opens ℂ), ℝ) := ⟨ψ, hψ, hψc, subset_univ _⟩
    have hibp : ∀ v : ℂ → ℂ, ContDiff ℝ 1 v →
        ∫ z, ψ z • wirtingerDeriv v z 1 =
          -((2 : ℂ)⁻¹ • (∫ z, lineDeriv ℝ ψ z 1 • v z) -
            (2 : ℂ)⁻¹ • (I • ∫ z, lineDeriv ℝ ψ z I • v z)) := by
      intro v hv
      have hwf : HasWeakFDerivOn volume ⊤ v (fderiv ℝ v) :=
        hasWeakFDerivOn_of_differentiableOn
          ((hv.continuous_fderiv one_ne_zero).locallyIntegrable.locallyIntegrableOn _)
          (fun z _ ↦ hv.differentiable one_ne_zero z)
      have h1 := (hwf.hasWeakLineDerivOn 1).integral_lineDeriv_smul_eq_neg_integral_smul φ
      have hI := (hwf.hasWeakLineDerivOn I).integral_lineDeriv_smul_eq_neg_integral_smul φ
      have hi1 : Integrable (fun z ↦ ψ z • fderiv ℝ v z 1) volume :=
        φ.integrable_smul (hwf.hasWeakLineDerivOn 1).locallyIntegrableOn_deriv
      have hiI : Integrable (fun z ↦ ψ z • fderiv ℝ v z I) volume :=
        φ.integrable_smul (hwf.hasWeakLineDerivOn I).locallyIntegrableOn_deriv
      have hi1' : Integrable (fun z ↦ (2 : ℂ)⁻¹ • ψ z • fderiv ℝ v z 1) volume :=
        hi1.smul (2 : ℂ)⁻¹
      have hiI' :
          Integrable (fun z ↦ (2 : ℂ)⁻¹ • I • ψ z • fderiv ℝ v z I) volume :=
        (hiI.smul I).smul (2 : ℂ)⁻¹
      have hlhs : ∫ z, ψ z • wirtingerDeriv v z 1 =
          (2 : ℂ)⁻¹ • (∫ z, ψ z • fderiv ℝ v z 1) -
            (2 : ℂ)⁻¹ • (I • ∫ z, ψ z • fderiv ℝ v z I) := by
        rw [← integral_smul, ← integral_smul, ← integral_smul, ← integral_sub hi1' hiI']
        congr 1; funext z
        rw [wirtingerDeriv_apply]
        simp only [Complex.real_smul, smul_eq_mul, mul_one]; ring
      rw [hlhs]
      have h1' : ∫ z, ψ z • fderiv ℝ v z 1 = -(∫ z, lineDeriv ℝ ψ z 1 • v z) := by
        simpa [φ] using neg_eq_iff_eq_neg.mp h1.symm
      have hI' : ∫ z, ψ z • fderiv ℝ v z I = -(∫ z, lineDeriv ℝ ψ z I • v z) := by
        simpa [φ] using neg_eq_iff_eq_neg.mp hI.symm
      rw [h1', hI']; module
    have hibp_u := hibp u hu
    have hibp_m : ∀ m, ∫ z, ψ z • (beurlingT4
        (((hfm_cont m).continuous.memLp_of_hasCompactSupport (hfm_comp m)).toLp (fm m)) :
          ℂ → ℂ) z =
        -((2 : ℂ)⁻¹ • (∫ z, lineDeriv ℝ ψ z 1 • cauchyTransform (fm m) z) -
          (2 : ℂ)⁻¹ •
            (I • ∫ z, lineDeriv ℝ ψ z I • cauchyTransform (fm m) z)) := fun m ↦ by
      have hae := (hfm_comp m).wirtingerDeriv_cauchyTransform_ae_eq_beurlingLp (hfm_cont m)
        (p := 4) (by norm_num) ENNReal.ofNat_ne_top
      rw [← hibp (cauchyTransform (fm m))
        (((hfm_comp m).contDiff_cauchyTransform (hfm_cont m)).of_le (by simp))]
      refine integral_congr_ae ?_
      filter_upwards [hae] with z hz
      rw [hz, beurlingT4_def]
    have hψ_mem : MemLp ψ (4 / 3 : ℝ≥0∞) volume :=
      hψ.continuous.memLp_of_hasCompactSupport hψc
    have hL_lim : Tendsto (fun m ↦ ∫ z, ψ z • (beurlingT4
        (((hfm_cont m).continuous.memLp_of_hasCompactSupport (hfm_comp m)).toLp (fm m)) :
          ℂ → ℂ) z) atTop
        (𝓝 (∫ z, ψ z • (beurlingT4 (hf_mem.toLp f) : ℂ → ℂ) z)) := by
      let pairψ := (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℂ →L[ℝ] ℂ).lpPairing
        volume (4 / 3) 4 (hψ_mem.toLp ψ)
      have hpair : ∀ g' : Lp ℂ (4 : ℝ≥0∞) volume,
          pairψ g' = ∫ z, ψ z • (g' : ℂ → ℂ) z := fun g' ↦ by
        rw [ContinuousLinearMap.lpPairing_eq_integral]
        refine integral_congr_ae ?_
        filter_upwards [hψ_mem.coeFn_toLp] with z hz
        simp [hz]
      have hc := (pairψ.continuous.tendsto (beurlingT4 (hf_mem.toLp f))).comp hB_lim
      simpa only [Function.comp_def, hpair] using hc
    have hdir_lim : ∀ (χ : ℂ → ℝ), Continuous χ → HasCompactSupport χ →
        Tendsto (fun m ↦ ∫ z, χ z • cauchyTransform (fm m) z) atTop
          (𝓝 (∫ z, χ z • u z)) := by
      intro χ hχ hχc
      obtain ⟨Rχ, hRχ⟩ := hχc.isCompact.isBounded.subset_closedBall 0
      set R' := max R₀ 0 + 1
      have hlimL4 : Tendsto (fun m ↦ eLpNorm (fm m - f) 4 volume) atTop (𝓝 0) :=
        tendsto_eLpNorm_normed_convolution_sub ENNReal.ofNat_ne_top tendsto_stdBump_rOut hf_mem
      obtain ⟨Mχ, hMχ⟩ := hχ.bounded_above_of_compact_support hχc
      rw [Metric.tendsto_nhds]
      intro ε hε
      set K := Real.pi⁻¹ *
        (eLpNorm (truncatedCauchyKernel (R' + max Rχ 0)) (4 / 3) volume).toReal
      set Ctot := (max Mχ 0) * (volume (closedBall (0 : ℂ) Rχ)).toReal * K + 1
      have hCtot : 0 < Ctot := by positivity
      have h0 : Tendsto (fun m ↦ (eLpNorm (fm m - f) 4 volume).toReal) atTop (𝓝 0) := by
        simpa only [Function.comp_def, ENNReal.toReal_zero] using
          (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hlimL4
      filter_upwards [(Metric.tendsto_nhds.mp h0) (ε / Ctot) (div_pos hε hCtot)] with m hmε
      have hnorm_lt : (eLpNorm (fm m - f) 4 volume).toReal < ε / Ctot := by
        rw [Real.dist_eq, sub_zero, abs_of_nonneg ENNReal.toReal_nonneg] at hmε; exact hmε
      have hdiff_int : (∫ z, χ z • cauchyTransform (fm m) z) - (∫ z, χ z • u z) =
          ∫ z in closedBall 0 Rχ, χ z • cauchyTransform (fm m - f) z := by
        have hPf_m_cont : Continuous (cauchyTransform (fm m)) :=
          ((hfm_comp m).contDiff_cauchyTransform (hfm_cont m)).continuous
        have hi1 : Integrable (fun z ↦ χ z • cauchyTransform (fm m) z) volume :=
          (hχ.smul hPf_m_cont).integrable_of_hasCompactSupport hχc.smul_right
        have hi2 : Integrable (fun z ↦ χ z • u z) volume :=
          (hχ.smul hu.continuous).integrable_of_hasCompactSupport hχc.smul_right
        rw [← integral_sub hi1 hi2]
        have heq_sub : ∀ z, χ z • cauchyTransform (fm m) z - χ z • u z =
            χ z • cauchyTransform (fm m - f) z := fun z ↦ by
          rw [← smul_sub, hu_eq z]
          congr 1
          have hiA := integrable_sub_inv_smul_of_memLp (p := 4) (q := 4 / 3) four_thirds_lt_two
            ((hfm_cont m).continuous.memLp_of_hasCompactSupport (hfm_comp m)) (hfm_supp m) z
          have hiB := integrable_sub_inv_smul_of_memLp (p := 4) (q := 4 / 3) four_thirds_lt_two
            hf_mem ((subset_tsupport f).trans hR₀) z
          simp only [cauchyTransform_apply]
          rw [← smul_sub, ← integral_sub hiA hiB]
          congr 1
          refine integral_congr_ae (.of_forall fun w ↦ ?_)
          simp only [Pi.sub_apply, smul_eq_mul]; ring
        simp_rw [heq_sub]
        refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz ↦ ?_).symm
        have hχ0 : χ z = 0 := notMem_support.mp fun h0 ↦ hz (hRχ (subset_tsupport χ h0))
        rw [hχ0, zero_smul]
      rw [dist_eq_norm, hdiff_int]
      have hsupp_sub : support (fm m - f) ⊆ closedBall 0 R' := by
        intro z hz
        by_cases h1 : fm m z ≠ 0
        · exact hfm_supp m h1
        · push Not at h1
          have h2 : f z ≠ 0 := fun h0 ↦ hz (by simp [h1, h0])
          exact closedBall_subset_closedBall (by linarith [le_max_left R₀ 0])
            (hR₀ (subset_tsupport f h2))
      have hmem_sub : MemLp (fm m - f) 4 volume :=
        ((hfm_cont m).continuous.memLp_of_hasCompactSupport (hfm_comp m)).sub hf_mem
      have hpt_bnd : ∀ z ∈ closedBall (0 : ℂ) Rχ,
          ‖χ z • cauchyTransform (fm m - f) z‖ ≤
            (max Mχ 0) * (K * (eLpNorm (fm m - f) 4 volume).toReal) := fun z hz ↦ by
        rw [norm_smul]
        refine mul_le_mul ((hMχ z).trans (le_max_left Mχ 0)) ?_
          (norm_nonneg _) (le_max_right Mχ 0)
        exact norm_cauchyTransform_le (p := 4) (q := 4 / 3) four_thirds_lt_two
          hmem_sub hsupp_sub (closedBall_subset_closedBall (le_max_left Rχ 0) hz)
      have hvol_fin : volume (closedBall (0 : ℂ) Rχ) < ⊤ := measure_closedBall_lt_top
      have hbd := norm_setIntegral_le_of_norm_le_const (hs := hvol_fin)
        (f := fun z ↦ χ z • cauchyTransform (fm m - f) z)
        (C := (max Mχ 0) * (K * (eLpNorm (fm m - f) 4 volume).toReal))
        (fun z hz ↦ hpt_bnd z hz)
      refine hbd.trans_lt ?_
      have hle_tot : (max Mχ 0) * (K * (eLpNorm (fm m - f) 4 volume).toReal) *
          (volume (closedBall (0 : ℂ) Rχ)).toReal ≤
          Ctot * (eLpNorm (fm m - f) 4 volume).toReal := by
        dsimp only [Ctot]
        have hnn : 0 ≤ (eLpNorm (fm m - f) 4 volume).toReal := ENNReal.toReal_nonneg
        nlinarith
      calc (max Mχ 0) * (K * (eLpNorm (fm m - f) 4 volume).toReal) *
              (volume (closedBall (0 : ℂ) Rχ)).toReal
          ≤ Ctot * (eLpNorm (fm m - f) 4 volume).toReal := hle_tot
        _ < Ctot * (ε / Ctot) := mul_lt_mul_of_pos_left hnorm_lt hCtot
        _ = ε := mul_div_cancel₀ ε hCtot.ne'
    have hline_cont : ∀ e : ℂ, Continuous (fun z ↦ lineDeriv ℝ ψ z e) := fun e ↦ by
      have heq : (fun z ↦ lineDeriv ℝ ψ z e) = fun z ↦ fderiv ℝ ψ z e := funext fun z ↦
        ((hψ.of_le (by simp)).differentiable one_ne_zero z).lineDeriv_eq_fderiv
      rw [heq]
      exact (hψ.continuous_fderiv (by simp)).clm_apply continuous_const
    have hline_cs : ∀ e : ℂ, HasCompactSupport (fun z ↦ lineDeriv ℝ ψ z e) := fun e ↦ by
      have heq : (fun z ↦ lineDeriv ℝ ψ z e) = fun z ↦ fderiv ℝ ψ z e := funext fun z ↦
        ((hψ.of_le (by simp)).differentiable one_ne_zero z).lineDeriv_eq_fderiv
      rw [heq]
      exact (hψc.fderiv ℝ).comp_left (g := fun L : ℂ →L[ℝ] ℝ ↦ L e) rfl
    have hR_lim : Tendsto (fun m ↦
        -((2 : ℂ)⁻¹ • (∫ z, lineDeriv ℝ ψ z 1 • cauchyTransform (fm m) z) -
          (2 : ℂ)⁻¹ •
            (I • ∫ z, lineDeriv ℝ ψ z I • cauchyTransform (fm m) z))) atTop
        (𝓝 (-((2 : ℂ)⁻¹ • (∫ z, lineDeriv ℝ ψ z 1 • u z) -
          (2 : ℂ)⁻¹ • (I • ∫ z, lineDeriv ℝ ψ z I • u z)))) := by
      have h1 := hdir_lim (fun z ↦ lineDeriv ℝ ψ z 1) (hline_cont 1) (hline_cs 1)
      have hI := hdir_lim (fun z ↦ lineDeriv ℝ ψ z I) (hline_cont I) (hline_cs I)
      exact ((h1.const_smul _).sub ((hI.const_smul I).const_smul _)).neg
    have heq_int : ∫ z, ψ z • (beurlingT4 (hf_mem.toLp f) : ℂ → ℂ) z =
        ∫ z, ψ z • wirtingerDeriv u z 1 := by
      rw [hibp_u]
      exact tendsto_nhds_unique hL_lim (hR_lim.congr fun m ↦ (hibp_m m).symm)
    have hint_u : Integrable (fun z ↦ ψ z • wirtingerDeriv u z 1) volume :=
      (hψ.continuous.smul hdu_cont).integrable_of_hasCompactSupport hψc.smul_right
    have hint_T :
        Integrable (fun z ↦ ψ z • (beurlingT4 (hf_mem.toLp f) : ℂ → ℂ) z) volume :=
      φ.integrable_smul (hT_loc.locallyIntegrableOn _)
    simp_rw [g, smul_sub]
    rw [integral_sub hint_u hint_T, heq_int, sub_self]
  have hzero := isOpen_univ.ae_eq_zero_of_integral_contDiff_smul_eq_zero hg_loc hint_zero
  filter_upwards [hzero] with z hz
  exact sub_eq_zero.mp (hz (mem_univ z))

/-- Uniqueness of normalized `C¹` Beltrami solutions: any `C¹` map `φ : ℂ → ℂ` with
`φ(w) - w → 0` at `∞` solving `bar∂ φ = μ ∂ φ` (for `support μ ⊆ closedBall 0 R`,
`‖μ‖_∞ ≤ beltramiEps`) coincides with `beltramiMap μ` everywhere! -/
theorem beltramiMap_eq_of_contDiff {μ φ : ℂ → ℂ} {R : ℝ}
    (hμm : AEStronglyMeasurable μ volume) (hμb : ∀ᵐ z ∂volume, ‖μ z‖ ≤ beltramiEps)
    (hsupp : support μ ⊆ closedBall (0 : ℂ) R)
    (hφ : ContDiff ℝ 1 φ) (hinf : Tendsto (fun w ↦ φ w - w) (cobounded ℂ) (𝓝 0))
    (heq : ∀ z, conjWirtingerDeriv φ z 1 = μ z * wirtingerDeriv φ z 1) :
    ∀ w : ℂ, φ w = beltramiMap hμm hμb hsupp w := by
  set u : ℂ → ℂ := fun w ↦ φ w - w
  have hu : ContDiff ℝ 1 u := hφ.sub contDiff_id
  have hu_bar : ∀ z, conjWirtingerDeriv u z 1 = conjWirtingerDeriv φ z 1 := fun z ↦ by
    change conjWirtingerDeriv (φ - id) z 1 = conjWirtingerDeriv φ z 1
    simp [conjWirtingerDeriv_sub (hφ.differentiable one_ne_zero z) differentiableAt_id]
  have hu_del : ∀ z, wirtingerDeriv u z 1 = wirtingerDeriv φ z 1 - 1 := fun z ↦ by
    change wirtingerDeriv (φ - id) z 1 = wirtingerDeriv φ z 1 - 1
    simp [wirtingerDeriv_sub (hφ.differentiable one_ne_zero z) differentiableAt_id]
  have hu_supp : HasCompactSupport (fun z ↦ conjWirtingerDeriv u z 1) := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 R) fun z hz ↦ ?_
    refine hsupp fun h0 ↦ hz ?_
    dsimp only
    rw [hu_bar z, heq z, h0, zero_mul]
  have hf_cont : Continuous (fun z ↦ conjWirtingerDeriv u z 1) := by
    have hd := hu.continuous_fderiv one_ne_zero
    simp only [conjWirtingerDeriv_apply, smul_eq_mul, mul_one]; fun_prop
  have hf_mem4 : MemLp (fun z ↦ conjWirtingerDeriv u z 1) (4 : ℝ≥0∞) volume :=
    hf_cont.memLp_of_hasCompactSupport hu_supp
  obtain ⟨hu_cauchy, hu_del_ae⟩ :=
    eq_cauchyTransform_of_contDiff_tendsto_zero hu hu_supp hf_mem4 hinf
  have hfixed : hf_mem4.toLp _ -
      beltramiOpL4 μ hμm beltramiEps_pos.le hμb (hf_mem4.toLp _) =
      (memLp4_of_support_subset_closedBall hμm hμb hsupp).toLp μ := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_sub (hf_mem4.toLp _)
        (beltramiOpL4 μ hμm beltramiEps_pos.le hμb (hf_mem4.toLp _)),
      hf_mem4.coeFn_toLp,
      coeFn_mulLp4CLM μ hμm beltramiEps_pos.le hμb (beurlingT4 (hf_mem4.toLp _)),
      hu_del_ae,
      (memLp4_of_support_subset_closedBall hμm hμb hsupp).coeFn_toLp] with z h1 h2 h3 h4 h5
    simp only [Pi.sub_apply, beltramiOpL4, ContinuousLinearMap.comp_apply] at h1 ⊢
    rw [h1, h2, h3, ← h4, h5, hu_bar z, hu_del z, heq z]
    ring
  have huniq : hf_mem4.toLp _ = beltramiSourceLp hμm hμb hsupp :=
    beltramiInvL4_unique μ hμm hμb hfixed
  intro w
  rw [beltramiMap]
  have hsub : φ w = w + u w := by simp [u]
  rw [hsub, hu_cauchy w]
  congr 1
  simp only [cauchyTransform_apply]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [hf_mem4.coeFn_toLp,
    beltramiSource_ae_eq_beltramiSourceLp hμm hμb hsupp] with z h1 h2
  rw [← h1, huniq, ← h2]

end HolderAndUniqueness

end Dynamics
