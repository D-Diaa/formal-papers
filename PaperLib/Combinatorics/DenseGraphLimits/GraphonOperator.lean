module

public import PaperLib.Combinatorics.DenseGraphLimits.Spectrum.Basic
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import TauCeti.Combinatorics.DenseGraphLimits.Graphon.Basic
public import TauCeti.MeasureTheory.Constructions.UnitInterval

import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Function.LpOrder
import Mathlib.Topology.Instances.Rat
import TauCeti.MeasureTheory.Function.Lp.Iterated

/-!
# Graphon Integral Operators, Rayleigh Supremum, and Step-Matrix Kernels

This module builds on the Hilbert–Schmidt scalar integral operator
`TauCeti.DenseGraphLimits.SymmKernel.integralCLM` to establish uniform operator-norm bounds for
bounded kernels and graphons, the Rayleigh-quotient largest eigenvalue and Perron–Frobenius
operator-norm identity for nonnegative kernels, the Bochner Hilbert-space-valued integral operator
`TauCeti.DenseGraphLimits.SymmKernel.toVectorL2CLM` on $L^2(\mu; H)$ without separability
assumptions on $H$, and symmetric-matrix step kernels and graphons on the unit interval.

## Main declarations

- `TauCeti.DenseGraphLimits.SymmKernel.norm_integralCLM_le_of_abs_le`,
  `TauCeti.DenseGraphLimits.Graphon.norm_integralCLM_le_one`: uniform operator-norm bounds on
  probability spaces and contraction property of graphon integral operators.
- `TauCeti.DenseGraphLimits.SymmKernel.largestEigenvalue`,
  `TauCeti.DenseGraphLimits.SymmKernel.largestEigenvalue_def`,
  `TauCeti.DenseGraphLimits.SymmKernel.inner_integralCLM_le_largestEigenvalue_mul_norm_sq`,
  `TauCeti.DenseGraphLimits.SymmKernel.largestEigenvalue_eq_norm_integralCLM_of_nonneg`,
  `TauCeti.DenseGraphLimits.Graphon.largestEigenvalue_eq_norm_integralCLM`,
  `TauCeti.DenseGraphLimits.Graphon.largestEigenvalue_nonneg`,
  `TauCeti.DenseGraphLimits.Graphon.largestEigenvalue_le_one`: Rayleigh supremum and
  Perron–Frobenius operator-norm identity for nonnegative kernels and graphons.
- `TauCeti.DenseGraphLimits.SymmKernel.toVectorL2CLM`,
  `TauCeti.DenseGraphLimits.SymmKernel.coeFn_toVectorL2CLM`,
  `TauCeti.DenseGraphLimits.SymmKernel.norm_toVectorL2CLM_apply_le`,
  `TauCeti.DenseGraphLimits.SymmKernel.norm_toVectorL2CLM_le`: Bochner Hilbert-space-valued
  integral operator $T_K \otimes \mathrm{Id}_H$ on $L^2(\mu; H)$ and its sharp operator-norm
  domination by $\|T_K\|$.
- `TauCeti.DenseGraphLimits.SymmKernel.ofSymmMatrix`,
  `TauCeti.DenseGraphLimits.Graphon.ofSymmMatrix`,
  `TauCeti.DenseGraphLimits.Graphon.norm_integralCLM_const_one`,
  `TauCeti.DenseGraphLimits.Graphon.largestEigenvalue_const_one`: symmetric-matrix step kernels
  and graphons on the unit interval, together with non-degenerate operator-norm witnesses.
-/

public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal InnerProductSpace unitInterval

namespace TauCeti.DenseGraphLimits.SymmKernel

open TauCeti.DenseGraphLimits

/-! ### Uniform operator-norm bound on probability spaces -/

section UniformBound

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- On a probability space, a uniform pointwise bound $|K(x, y)| \le C$ yields $\|T_K\| \le C$. -/
theorem norm_integralCLM_le_of_abs_le [IsProbabilityMeasure μ] (K : SymmKernel Ω μ) {C : ℝ}
    (hC : 0 ≤ C) (hK : ∀ x y, |K x y| ≤ C) : ‖K.integralCLM‖ ≤ C := by
  have hsq : ‖K.toLp‖ ^ 2 ≤ C ^ 2 := by
    rw [norm_toLp_sq, l2sq_def]
    calc ∫ p, K p.1 p.2 ^ 2 ∂(μ.prod μ)
        ≤ ∫ _ : Ω × Ω, C ^ 2 ∂(μ.prod μ) := by
          refine integral_mono_of_nonneg (.of_forall fun p ↦ sq_nonneg _)
            (integrable_const _) (.of_forall fun p ↦ ?_)
          dsimp only
          rw [← sq_abs (K p.1 p.2)]
          exact pow_le_pow_left₀ (abs_nonneg _) (hK p.1 p.2) 2
      _ = C ^ 2 := by rw [integral_const, probReal_univ, one_smul]
  exact (norm_integralCLM_le K).trans (le_of_sq_le_sq hsq hC)

end UniformBound

/-! ### Rayleigh supremum and Perron–Frobenius operator-norm identity -/

section Rayleigh

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- The Rayleigh-quotient supremum $\sup_{\|f\|_2 = 1} \langle f, T_K f \rangle$ of the
integral operator associated with a symmetric kernel $K$. -/
def largestEigenvalue [IsFiniteMeasure μ] (K : SymmKernel Ω μ) : ℝ :=
  sSup ((fun f : Lp ℝ 2 μ ↦ ⟪f, K.integralCLM f⟫_ℝ) '' {f : Lp ℝ 2 μ | ‖f‖ = 1})

/-- Definitional unfolding of `SymmKernel.largestEigenvalue`. -/
theorem largestEigenvalue_def [IsFiniteMeasure μ] (K : SymmKernel Ω μ) :
    K.largestEigenvalue =
      sSup ((fun f : Lp ℝ 2 μ ↦ ⟪f, K.integralCLM f⟫_ℝ) '' {f : Lp ℝ 2 μ | ‖f‖ = 1}) := by rfl

private theorem bddAbove_rayleigh_image [IsFiniteMeasure μ] (K : SymmKernel Ω μ) :
    BddAbove ((fun f : Lp ℝ 2 μ ↦ ⟪f, K.integralCLM f⟫_ℝ) '' {f : Lp ℝ 2 μ | ‖f‖ = 1}) := by
  refine ⟨‖K.integralCLM‖, ?_⟩
  rintro _ ⟨f, hf, rfl⟩
  have h1 : ⟪f, K.integralCLM f⟫_ℝ ≤ ‖⟪f, K.integralCLM f⟫_ℝ‖ := le_abs_self _
  have h2 : ‖⟪f, K.integralCLM f⟫_ℝ‖ ≤ ‖f‖ * ‖K.integralCLM f‖ := norm_inner_le_norm _ _
  have h3 : ‖f‖ * ‖K.integralCLM f‖ ≤ ‖f‖ * (‖K.integralCLM‖ * ‖f‖) :=
    mul_le_mul_of_nonneg_left (K.integralCLM.le_opNorm f) (norm_nonneg f)
  have hf' : ‖f‖ = 1 := hf
  linarith [show ‖f‖ * (‖K.integralCLM‖ * ‖f‖) = ‖K.integralCLM‖ by rw [hf']; ring]

/-- The quadratic form $\langle f, T_K f \rangle$ is bounded above by
`K.largestEigenvalue * ‖f‖ ^ 2` for every $f \in L^2(\mu; \mathbb{R})$. -/
theorem inner_integralCLM_le_largestEigenvalue_mul_norm_sq [IsFiniteMeasure μ] (K : SymmKernel Ω μ)
    (f : Lp ℝ 2 μ) : ⟪f, K.integralCLM f⟫_ℝ ≤ K.largestEigenvalue * ‖f‖ ^ 2 := by
  rcases eq_or_ne f 0 with rfl | hf
  · simp
  · have hfn : 0 < ‖f‖ := norm_pos_iff.2 hf
    let u : Lp ℝ 2 μ := ‖f‖⁻¹ • f
    have hu : ‖u‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ hfn.ne']
    have hle : ⟪u, K.integralCLM u⟫_ℝ ≤ K.largestEigenvalue :=
      le_csSup (bddAbove_rayleigh_image K) ⟨u, hu, rfl⟩
    have hform : ⟪u, K.integralCLM u⟫_ℝ = ⟪f, K.integralCLM f⟫_ℝ / ‖f‖ ^ 2 := by
      simp only [u, map_smul, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
      field_simp [hfn.ne']
    rw [hform, div_le_iff₀ (sq_pos_of_pos hfn)] at hle
    exact hle

private theorem abs_inner_integralCLM_le_abs [IsFiniteMeasure μ] (K : SymmKernel Ω μ)
    (hK : ∀ x y, 0 ≤ K x y) (f : Lp ℝ 2 μ) :
    let g : Lp ℝ 2 μ := (Lp.memLp f).abs.toLp (fun x ↦ |f x|)
    ‖g‖ = ‖f‖ ∧ |⟪f, K.integralCLM f⟫_ℝ| ≤ ⟪g, K.integralCLM g⟫_ℝ := by
  let g : Lp ℝ 2 μ := (Lp.memLp f).abs.toLp (fun x ↦ |f x|)
  have hg_ae : (g : Ω → ℝ) =ᵐ[μ] fun x ↦ |f x| := MemLp.coeFn_toLp (Lp.memLp f).abs
  have hg_norm : ‖g‖ = ‖f‖ := by
    rw [Lp.norm_def, Lp.norm_def]
    congr 1
    calc eLpNorm (g : Ω → ℝ) 2 μ = eLpNorm (fun x ↦ ‖f x‖) 2 μ :=
          eLpNorm_congr_ae (hg_ae.mono fun x hx ↦ by rw [hx]; exact (Real.norm_eq_abs _).symm)
      _ = eLpNorm (f : Ω → ℝ) 2 μ := eLpNorm_norm (f : Ω → ℝ) (Lp.aestronglyMeasurable f)
  refine ⟨hg_norm, ?_⟩
  rw [inner_integralCLM_right, inner_integralCLM_right]
  calc |∫ p, f p.1 * K p.1 p.2 * f p.2 ∂(μ.prod μ)|
      = ‖∫ p, f p.1 * K p.1 p.2 * f p.2 ∂(μ.prod μ)‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∫ p, ‖f p.1 * K p.1 p.2 * f p.2‖ ∂(μ.prod μ) := norm_integral_le_integral_norm _
    _ = ∫ p, g p.1 * K p.1 p.2 * g p.2 ∂(μ.prod μ) := by
        refine integral_congr_ae ?_
        filter_upwards [QuasiMeasurePreserving.ae_eq_comp Measure.quasiMeasurePreserving_fst hg_ae,
          QuasiMeasurePreserving.ae_eq_comp Measure.quasiMeasurePreserving_snd hg_ae]
          with p hgfst hgsnd
        dsimp only [Function.comp_apply] at hgfst hgsnd
        rw [hgfst, hgsnd, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (hK p.1 p.2)]

/-- **Perron–Frobenius operator-norm identity**: for every pointwise nonnegative symmetric kernel
$K$, the Rayleigh supremum `K.largestEigenvalue` coincides with the operator norm
`‖K.integralCLM‖`. -/
theorem largestEigenvalue_eq_norm_integralCLM_of_nonneg [IsFiniteMeasure μ] (K : SymmKernel Ω μ)
    (hK : ∀ x y, 0 ≤ K x y) : K.largestEigenvalue = ‖K.integralCLM‖ := by
  rcases subsingleton_or_nontrivial (Lp ℝ 2 μ) with hsub | hnt
  · have hemp : {f : Lp ℝ 2 μ | ‖f‖ = 1} = ∅ := by
      ext f
      simp [Subsingleton.elim f 0]
    have hnorm0 : ‖K.integralCLM‖ = 0 := le_antisymm
      (ContinuousLinearMap.opNorm_le_bound _ le_rfl fun f ↦ by simp [Subsingleton.elim f 0])
      (norm_nonneg _)
    rw [largestEigenvalue_def, hemp, Set.image_empty, Real.sSup_empty, hnorm0]
  · obtain ⟨v₀, hv₀⟩ := exists_ne (0 : Lp ℝ 2 μ)
    let u₀ : Lp ℝ 2 μ := ‖v₀‖⁻¹ • v₀
    have hu₀ : ‖u₀‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.2 hv₀)]
    have hle : K.largestEigenvalue ≤ ‖K.integralCLM‖ := by
      refine csSup_le ⟨_, u₀, hu₀, rfl⟩ ?_
      rintro _ ⟨f, hf, rfl⟩
      have h1 : ⟪f, K.integralCLM f⟫_ℝ ≤ ‖⟪f, K.integralCLM f⟫_ℝ‖ := le_abs_self _
      have h2 : ‖⟪f, K.integralCLM f⟫_ℝ‖ ≤ ‖f‖ * ‖K.integralCLM f‖ := norm_inner_le_norm _ _
      have h3 : ‖f‖ * ‖K.integralCLM f‖ ≤ ‖f‖ * (‖K.integralCLM‖ * ‖f‖) :=
        mul_le_mul_of_nonneg_left (K.integralCLM.le_opNorm f) (norm_nonneg f)
      have hf' : ‖f‖ = 1 := hf
      linarith [show ‖f‖ * (‖K.integralCLM‖ * ‖f‖) = ‖K.integralCLM‖ by rw [hf']; ring]
    have hnonneg : 0 ≤ K.largestEigenvalue := by
      have ⟨hgn, hgle⟩ := abs_inner_integralCLM_le_abs K hK u₀
      exact (abs_nonneg _).trans <| hgle.trans <|
        le_csSup (bddAbove_rayleigh_image K) ⟨_, hgn.trans hu₀, rfl⟩
    refine le_antisymm hle ?_
    rw [K.integralCLM.norm_eq_iSup_rayleighQuotient K.isSelfAdjoint_integralCLM.isSymmetric]
    refine ciSup_le fun f ↦ ?_
    rcases eq_or_ne f 0 with rfl | hf0
    · rw [ContinuousLinearMap.rayleighQuotient_apply_zero, abs_zero]
      exact hnonneg
    · have hfn : 0 < ‖f‖ := norm_pos_iff.2 hf0
      let u : Lp ℝ 2 μ := ‖f‖⁻¹ • f
      have hu : ‖u‖ = 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ hfn.ne']
      have hray : K.integralCLM.rayleighQuotient f = ⟪u, K.integralCLM u⟫_ℝ := by
        rw [← K.integralCLM.rayleigh_smul f (inv_ne_zero hfn.ne')]
        change ⟪K.integralCLM u, u⟫_ℝ / ‖u‖ ^ 2 = ⟪u, K.integralCLM u⟫_ℝ
        rw [hu, one_pow, div_one, real_inner_comm]
      rw [hray]
      have ⟨hgn, hgle⟩ := abs_inner_integralCLM_le_abs K hK u
      exact hgle.trans (le_csSup (bddAbove_rayleigh_image K) ⟨_, hgn.trans hu, rfl⟩)

end Rayleigh

/-! ### Bochner Hilbert-space-valued kernel integral operator -/

section VectorHelpers

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private theorem integrable_kernel_smul [IsFiniteMeasure μ] (K : SymmKernel Ω μ)
    (a : Lp H 2 μ) (x : Ω) : Integrable (fun y ↦ K x y • a y) μ := by
  obtain ⟨C, hC⟩ := K.exists_bound
  have hK_mem : MemLp (fun y ↦ K x y) 2 μ :=
    MemLp.of_bound (K.measurable.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      C (.of_forall fun y ↦ by simpa [Real.norm_eq_abs] using hC x y)
  exact memLp_one_iff_integrable.1 (hK_mem.smul (Lp.memLp a))

private theorem enorm_integral_smul_le_eLpNorm_two (f : Ω → ℝ) (a : Ω → H) :
    ‖∫ y, f y • a y ∂μ‖ₑ ≤ eLpNorm f 2 μ * eLpNorm a 2 μ :=
  ((eNorm_integral_le_lintegral_eNorm _).trans lintegral_eNorm_le_eLpNorm_one).trans
    (eLpNorm_smul_le_mul_eLpNorm_of_pos (φ := f) (f := a) (p := 2) (q := 2) zero_lt_one)

private theorem eLpNorm_integral_kernel_smul_le [IsFiniteMeasure μ] (K : SymmKernel Ω μ)
    (a : Lp H 2 μ) :
    eLpNorm (fun x ↦ ∫ y, K x y • a y ∂μ) 2 μ ≤
      eLpNorm (fun p : Ω × Ω ↦ K p.1 p.2) 2 (μ.prod μ) * eLpNorm a 2 μ := by
  have hmeas_p : AEStronglyMeasurable (Function.uncurry fun x y ↦ K x y • a y) (μ.prod μ) :=
    K.measurable.aestronglyMeasurable.smul (Lp.aestronglyMeasurable a).comp_snd
  have hsec : AEStronglyMeasurable (fun x ↦ eLpNorm (fun y ↦ K x y) 2 μ) μ :=
    K.measurable.aestronglyMeasurable.eLpNorm_prod_right
  calc eLpNorm (fun x ↦ ∫ y, K x y • a y ∂μ) 2 μ
      ≤ eLpNorm (fun x ↦ eLpNorm (fun y ↦ K x y) 2 μ * eLpNorm a 2 μ) 2 μ :=
        eLpNorm_mono_eNorm hmeas_p.integral_prod_right' fun x ↦ by
          simpa only [eNorm_eq_self] using enorm_integral_smul_le_eLpNorm_two (fun y ↦ K x y) a
    _ = eLpNorm (fun x ↦ eLpNorm (fun y ↦ K x y) 2 μ) 2 μ * eLpNorm a 2 μ := by
        simp_rw [mul_comm _ (eLpNorm a 2 μ)]
        rw [eLpNorm_const_mul_ennreal hsec, mul_comm]
    _ = eLpNorm (fun p : Ω × Ω ↦ K p.1 p.2) 2 (μ.prod μ) * eLpNorm a 2 μ :=
        congrArg (· * eLpNorm (a : Ω → H) 2 μ)
          (TauCeti.eLpNorm_prod_eq_eLpNorm_eLpNorm K.measurable.aestronglyMeasurable).symm

private theorem memLp_integral_kernel_smul [IsFiniteMeasure μ] (K : SymmKernel Ω μ)
    (a : Lp H 2 μ) : MemLp (fun x ↦ ∫ y, K x y • a y ∂μ) 2 μ :=
  (eLpNorm_integral_kernel_smul_le K a).trans_lt
    (ENNReal.mul_lt_top K.memLp_two.eLpNorm_lt_top (Lp.eLpNorm_lt_top a))

private abbrev toVectorApply [IsFiniteMeasure μ] (K : SymmKernel Ω μ) (a : Lp H 2 μ) :
    Lp H 2 μ :=
  (memLp_integral_kernel_smul K a).toLp (fun x ↦ ∫ y, K x y • a y ∂μ)

private theorem norm_toVectorApply_le [IsFiniteMeasure μ] (K : SymmKernel Ω μ) (a : Lp H 2 μ) :
    ‖toVectorApply K a‖ ≤ ‖K.toLp‖ * ‖a‖ := by
  rw [Lp.norm_toLp, Lp.norm_def, Lp.norm_def, ← ENNReal.toReal_mul]
  have hKeq : eLpNorm (fun p : Ω × Ω ↦ K p.1 p.2) 2 (μ.prod μ) = eLpNorm K.toLp 2 (μ.prod μ) :=
    eLpNorm_congr_ae K.coeFn_toLp.symm
  rw [← hKeq]
  exact ENNReal.toReal_mono
    (ENNReal.mul_ne_top K.memLp_two.eLpNorm_ne_top (Lp.eLpNorm_ne_top a))
    (eLpNorm_integral_kernel_smul_le K a)

end VectorHelpers

section VectorOperator

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- The Bochner Hilbert-space-valued kernel integral operator $T_K \otimes \mathrm{Id}_H \colon
L^2(\mu; H) \to L^2(\mu; H)$ sending $a$ to the class of
$x \mapsto \int K(x, y)\,a(y)\,d\mu(y)$. -/
def toVectorL2CLM (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [IsFiniteMeasure μ] (K : SymmKernel Ω μ) : Lp H 2 μ →L[ℝ] Lp H 2 μ :=
  LinearMap.mkContinuous
    { toFun := toVectorApply K
      map_add' := fun a b ↦ by
        refine Lp.ext ?_
        filter_upwards [MemLp.coeFn_toLp (memLp_integral_kernel_smul K (a + b)),
          Lp.coeFn_add (toVectorApply K a) (toVectorApply K b),
          MemLp.coeFn_toLp (memLp_integral_kernel_smul K a),
          MemLp.coeFn_toLp (memLp_integral_kernel_smul K b)] with x h1 h2 h3 h4
        rw [h1, h2, Pi.add_apply, h3, h4, ← integral_add (integrable_kernel_smul K a x)
          (integrable_kernel_smul K b x)]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_add a b] with y hy
        rw [hy, Pi.add_apply, smul_add]
      map_smul' := fun c a ↦ by
        refine Lp.ext ?_
        filter_upwards [MemLp.coeFn_toLp (memLp_integral_kernel_smul K (c • a)),
          Lp.coeFn_smul c (toVectorApply K a),
          MemLp.coeFn_toLp (memLp_integral_kernel_smul K a)] with x h1 h2 h3
        rw [RingHom.id_apply, h1, h2, Pi.smul_apply, h3, ← integral_smul]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_smul c a] with y hy
        rw [hy, Pi.smul_apply, smul_comm] }
    ‖K.toLp‖ fun a ↦ norm_toVectorApply_le K a

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Almost-everywhere Bochner integral formula for `K.toVectorL2CLM H a`. -/
theorem coeFn_toVectorL2CLM [IsFiniteMeasure μ] (K : SymmKernel Ω μ)
    (a : Lp H 2 μ) :
    (K.toVectorL2CLM H a : Ω → H) =ᵐ[μ] fun x ↦ ∫ y, K x y • a y ∂μ :=
  MemLp.coeFn_toLp (memLp_integral_kernel_smul K a)

/-- The vector-valued integral operator of the zero kernel is zero. -/
@[simp]
theorem toVectorL2CLM_zero [IsFiniteMeasure μ] :
    (0 : SymmKernel Ω μ).toVectorL2CLM H = 0 := by
  refine ContinuousLinearMap.ext fun a ↦ Lp.ext ?_
  change (((0 : SymmKernel Ω μ).toVectorL2CLM H a : Lp H 2 μ) : Ω → H) =ᵐ[μ]
    ((0 : Lp H 2 μ) : Ω → H)
  filter_upwards [coeFn_toVectorL2CLM (0 : SymmKernel Ω μ) a, Lp.coeFn_zero H 2 μ] with x h1 h2
  rw [h1, h2, Pi.zero_apply]
  simp

/-- The vector-valued integral operator commutes with kernel addition. -/
@[simp]
theorem toVectorL2CLM_add [IsFiniteMeasure μ] (K L : SymmKernel Ω μ) :
    (K + L).toVectorL2CLM H = K.toVectorL2CLM H + L.toVectorL2CLM H := by
  refine ContinuousLinearMap.ext fun a ↦ Lp.ext ?_
  change (((K + L).toVectorL2CLM H a : Lp H 2 μ) : Ω → H) =ᵐ[μ]
    ((K.toVectorL2CLM H a + L.toVectorL2CLM H a : Lp H 2 μ) : Ω → H)
  filter_upwards [coeFn_toVectorL2CLM (K + L) a,
    Lp.coeFn_add (K.toVectorL2CLM H a) (L.toVectorL2CLM H a),
    coeFn_toVectorL2CLM K a, coeFn_toVectorL2CLM L a] with x h1 h2 h3 h4
  rw [h1, h2, Pi.add_apply, h3, h4,
    ← integral_add (integrable_kernel_smul K a x) (integrable_kernel_smul L a x)]
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  dsimp only
  rw [SymmKernel.coe_add, Pi.add_apply, Pi.add_apply, add_smul]

/-- The vector-valued integral operator commutes with kernel subtraction. -/
@[simp]
theorem toVectorL2CLM_sub [IsFiniteMeasure μ] (K L : SymmKernel Ω μ) :
    (K - L).toVectorL2CLM H = K.toVectorL2CLM H - L.toVectorL2CLM H := by
  refine ContinuousLinearMap.ext fun a ↦ Lp.ext ?_
  change (((K - L).toVectorL2CLM H a : Lp H 2 μ) : Ω → H) =ᵐ[μ]
    ((K.toVectorL2CLM H a - L.toVectorL2CLM H a : Lp H 2 μ) : Ω → H)
  filter_upwards [coeFn_toVectorL2CLM (K - L) a,
    Lp.coeFn_sub (K.toVectorL2CLM H a) (L.toVectorL2CLM H a),
    coeFn_toVectorL2CLM K a, coeFn_toVectorL2CLM L a] with x h1 h2 h3 h4
  rw [h1, h2, Pi.sub_apply, h3, h4,
    ← integral_sub (integrable_kernel_smul K a x) (integrable_kernel_smul L a x)]
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  dsimp only
  rw [SymmKernel.coe_sub, Pi.sub_apply, Pi.sub_apply, sub_smul]

/-- The vector-valued integral operator commutes with kernel negation. -/
@[simp]
theorem toVectorL2CLM_neg [IsFiniteMeasure μ] (K : SymmKernel Ω μ) :
    (-K).toVectorL2CLM H = -(K.toVectorL2CLM H) := by
  refine ContinuousLinearMap.ext fun a ↦ Lp.ext ?_
  change (((-K).toVectorL2CLM H a : Lp H 2 μ) : Ω → H) =ᵐ[μ]
    ((-(K.toVectorL2CLM H a) : Lp H 2 μ) : Ω → H)
  filter_upwards [coeFn_toVectorL2CLM (-K) a, Lp.coeFn_neg (K.toVectorL2CLM H a),
    coeFn_toVectorL2CLM K a] with x h1 h2 h3
  rw [h1, h2, Pi.neg_apply, h3, ← integral_neg]
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  dsimp only
  rw [SymmKernel.coe_neg, Pi.neg_apply, Pi.neg_apply, neg_smul]

/-- The vector-valued integral operator commutes with scalar multiplication of kernels. -/
@[simp]
theorem toVectorL2CLM_smul [IsFiniteMeasure μ] (c : ℝ) (K : SymmKernel Ω μ) :
    (c • K).toVectorL2CLM H = c • K.toVectorL2CLM H := by
  refine ContinuousLinearMap.ext fun a ↦ Lp.ext ?_
  change (((c • K).toVectorL2CLM H a : Lp H 2 μ) : Ω → H) =ᵐ[μ]
    ((c • (K.toVectorL2CLM H a) : Lp H 2 μ) : Ω → H)
  filter_upwards [coeFn_toVectorL2CLM (c • K) a, Lp.coeFn_smul c (K.toVectorL2CLM H a),
    coeFn_toVectorL2CLM K a] with x h1 h2 h3
  rw [h1, h2, Pi.smul_apply, h3, ← integral_smul]
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  dsimp only
  rw [SymmKernel.coe_smul, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, mul_smul]

private theorem isSeparable_topologicalClosure_span_countable {D : Set H} (hD : D.Countable) :
    TopologicalSpace.IsSeparable ((Submodule.span ℝ D).topologicalClosure : Set H) := by
  have : Countable D := hD.to_subtype
  let φ : List (D × ℚ) → H := fun l ↦ (l.map fun p ↦ (p.2 : ℝ) • (p.1 : H)).sum
  refine ⟨Set.range φ, Set.countable_range φ, ?_⟩
  have hspan : (Submodule.span ℝ D : Set H) ⊆ closure (Set.range φ) := by
    intro v hv
    change v ∈ Submodule.span ℝ D at hv
    rw [Submodule.mem_span_set'] at hv
    obtain ⟨n, r, d, rfl⟩ := hv
    rw [Metric.mem_closure_iff]
    intro ε hε
    have hε' : 0 < ε / ((n : ℝ) + 1) := div_pos hε (by positivity)
    have hex : ∀ i : Fin n, ∃ q : ℚ,
        ‖((q : ℝ) - r i) • (d i : H)‖ < ε / ((n : ℝ) + 1) := fun i ↦ by
      by_cases hdi : (d i : H) = 0
      · exact ⟨0, by simp [hdi, hε']⟩
      · have hpos : 0 < ‖(d i : H)‖ := norm_pos_iff.2 hdi
        have hmem : r i ∈ closure (Set.range ((↑) : ℚ → ℝ)) := by
          rw [Rat.denseRange_cast.closure_eq]
          trivial
        obtain ⟨_, ⟨q, rfl⟩, hq⟩ := Metric.mem_closure_iff.1 hmem
          (ε / ((n : ℝ) + 1) / ‖(d i : H)‖) (div_pos hε' hpos)
        refine ⟨q, ?_⟩
        rw [norm_smul, Real.norm_eq_abs, ← Real.dist_eq, dist_comm]
        rwa [lt_div_iff₀ hpos] at hq
    choose q hq using hex
    let l : List (D × ℚ) := List.ofFn fun i : Fin n ↦ (d i, q i)
    refine ⟨φ l, ⟨l, rfl⟩, ?_⟩
    have hφl : φ l = ∑ i : Fin n, (q i : ℝ) • (d i : H) := by
      simp only [φ, l, List.map_ofFn, Function.comp_def, List.sum_ofFn]
    rw [dist_eq_norm, hφl, ← Finset.sum_sub_distrib]
    have hsum : ‖∑ i : Fin n, (r i • (d i : H) - (q i : ℝ) • (d i : H))‖ ≤
        ∑ i : Fin n, ‖((q i : ℝ) - r i) • (d i : H)‖ := by
      refine (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun i _ ↦ ?_)
      rw [← sub_smul, ← norm_neg, ← neg_smul, neg_sub]
    calc ‖∑ i : Fin n, (r i • (d i : H) - (q i : ℝ) • (d i : H))‖
        ≤ ∑ i : Fin n, ‖((q i : ℝ) - r i) • (d i : H)‖ := hsum
      _ ≤ ∑ _i : Fin n, (ε / ((n : ℝ) + 1)) := Finset.sum_le_sum fun i _ ↦ (hq i).le
      _ = (n : ℝ) * (ε / ((n : ℝ) + 1)) := by simp
      _ < ε := by
          rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
          nlinarith
  exact closure_minimal hspan isClosed_closure

private theorem countable_of_orthonormal_separable {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [TopologicalSpace.SeparableSpace E] {ι : Type*}
    {v : ι → E} (hv : Orthonormal ℝ v) : Countable ι := by
  obtain ⟨D, hD_count, hD_dense⟩ := TopologicalSpace.exists_countable_dense E
  have hex : ∀ i : ι, ∃ d : D, dist (v i) (d : E) < 1 / 2 := fun i ↦ by
    obtain ⟨x, hxD, hxd⟩ := Metric.mem_closure_iff.1 (hD_dense (v i)) (1 / 2) (by norm_num)
    exact ⟨⟨x, hxD⟩, hxd⟩
  choose f hf using hex
  have hinj : Function.Injective f := by
    intro i j hij
    by_contra hne
    have hdist : dist (v i) (v j) = √2 := by
      rw [dist_eq_norm, ← Real.sqrt_sq (norm_nonneg _), norm_sub_sq_real, hv.1 i, hv.1 j,
        hv.2 hne]
      norm_num
    have htri : dist (v i) (v j) < 1 := by
      calc dist (v i) (v j) ≤ dist (v i) (f i : E) + dist (f i : E) (v j) := dist_triangle _ _ _
        _ = dist (v i) (f i : E) + dist (v j) (f j : E) := by
            rw [hij, dist_comm (f j : E) (v j)]
        _ < 1 / 2 + 1 / 2 := add_lt_add (hf i) (hf j)
        _ = 1 := by norm_num
    have h1 : (1 : ℝ) < √2 := by
      rw [Real.lt_sqrt zero_le_one]
      norm_num
    linarith
  have : Countable D := hD_count.to_subtype
  exact hinj.countable

private theorem enorm_sq_eq_lintegral_enorm_sq {E : Type*} [NormedAddCommGroup E]
    (f : Lp E 2 μ) : ‖f‖ₑ ^ 2 = ∫⁻ x, ‖f x‖ₑ ^ 2 ∂μ := by
  have h : ‖f‖ₑ = eLpNorm f 2 μ := by
    rw [← ofReal_norm, Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top f)]
  rw [h, eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
    (Lp.aestronglyMeasurable f)]
  simp only [ENNReal.toReal_ofNat, one_div, ENNReal.rpow_two]
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, Nat.cast_ofNat, inv_mul_cancel₀ two_ne_zero,
    ENNReal.rpow_one]

private theorem enorm_sq_eq_tsum_inner_basis {S : Submodule ℝ H}
    {ι : Type*} (b : HilbertBasis ι ℝ S) (v : S) :
    ‖(v : H)‖ₑ ^ 2 = ∑' i : ι, ‖⟪(b i : H), (v : H)⟫_ℝ‖ₑ ^ 2 := by
  have hnorm : ‖(v : H)‖ = ‖b.repr v‖ := by
    change ‖v‖ = ‖b.repr v‖
    exact (b.repr.norm_map v).symm
  have hsum : HasSum (fun i : ι ↦ ‖b.repr v i‖ ^ 2) (‖b.repr v‖ ^ 2) := by
    have hp : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
    simpa [ENNReal.toReal_ofNat] using lp.hasSum_norm hp (b.repr v)
  have htsum_real : ‖(v : H)‖ ^ 2 = ∑' i : ι, ‖⟪(b i : H), (v : H)⟫_ℝ‖ ^ 2 := by
    rw [hnorm, ← hsum.tsum_eq]
    refine tsum_congr fun i ↦ ?_
    rw [b.repr_apply_apply]
    rfl
  rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), htsum_real,
    ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _)
      (by simpa [b.repr_apply_apply] using hsum.summable)]
  refine tsum_congr fun i ↦ ?_
  rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

/-- Pointwise operator-norm domination for the Bochner Hilbert-space-valued kernel integral
operator: $\|T_K a\|_{L^2(\mu; H)} \le \|T_K\|\,\|a\|_{L^2(\mu; H)}$ for every Hilbert space $H$
(not necessarily separable) and every $a \in L^2(\mu; H)$. -/
theorem norm_toVectorL2CLM_apply_le [CompleteSpace H] [IsFiniteMeasure μ] (K : SymmKernel Ω μ)
    (a : Lp H 2 μ) : ‖K.toVectorL2CLM H a‖ ≤ ‖K.integralCLM‖ * ‖a‖ := by
  let f : Ω → H := (Lp.aestronglyMeasurable a).mk a
  have hf_sm : StronglyMeasurable f := (Lp.aestronglyMeasurable a).stronglyMeasurable_mk
  have hf_ae : (a : Ω → H) =ᵐ[μ] f := (Lp.aestronglyMeasurable a).ae_eq_mk
  obtain ⟨D, hD_count, hD_sub⟩ := hf_sm.isSeparable_range
  let S : Submodule ℝ H := (Submodule.span ℝ D).topologicalClosure
  have hS_closed : IsClosed (S : Set H) := Submodule.isClosed_topologicalClosure _
  have : CompleteSpace S := hS_closed.completeSpace_coe
  have hS_sep : TopologicalSpace.IsSeparable (S : Set H) :=
    isSeparable_topologicalClosure_span_countable hD_count
  have : TopologicalSpace.SeparableSpace S := hS_sep.separableSpace
  have hf_mem : ∀ x : Ω, f x ∈ S := fun x ↦
    closure_mono Submodule.subset_span (hD_sub ⟨x, rfl⟩)
  have hint_mem : ∀ x : Ω, (∫ y, K x y • a y ∂μ) ∈ S := fun x ↦ by
    have heq : (∫ y, K x y • a y ∂μ) = ∫ y, K x y • f y ∂μ :=
      integral_congr_ae (hf_ae.mono fun y hy ↦ by dsimp only; rw [hy])
    have hint_f : Integrable (fun y ↦ K x y • f y) μ :=
      (integrable_kernel_smul K a x).congr (hf_ae.mono fun y hy ↦ by dsimp only; rw [hy])
    rw [heq, ← Submodule.starProjection_eq_self_iff]
    rw [← S.starProjection.integral_comp_comm hint_f]
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    exact Submodule.starProjection_eq_self_iff.2 (S.smul_mem (K x y) (hf_mem y))
  obtain ⟨w, b, _⟩ := exists_hilbertBasis ℝ S
  have : Countable w := countable_of_orthonormal_separable b.orthonormal
  let coord : w → Lp ℝ 2 μ := fun i ↦ (innerSL ℝ (b i : H)).compLp a
  have hcoord_ae : ∀ i : w, (coord i : Ω → ℝ) =ᵐ[μ] fun x ↦ ⟪(b i : H), a x⟫_ℝ := fun i ↦
    ContinuousLinearMap.coeFn_compLp (innerSL ℝ (b i : H)) a
  have hTcoord_ae : ∀ i : w,
      (K.integralCLM (coord i) : Ω → ℝ) =ᵐ[μ] fun x ↦ ⟪(b i : H), (K.toVectorL2CLM H a) x⟫_ℝ := by
    intro i
    filter_upwards [K.coeFn_integralCLM (coord i), K.coeFn_toVectorL2CLM a] with x hTx hTa
    rw [hTx, hTa]
    have hcomm := (innerSL ℝ (b i : H)).integral_comp_comm (integrable_kernel_smul K a x)
    rw [innerSL_apply_apply] at hcomm
    rw [← hcomm]
    refine integral_congr_ae ?_
    filter_upwards [hcoord_ae i] with y hy
    rw [hy, innerSL_apply_apply, inner_smul_right]
  have hLHS : ‖K.toVectorL2CLM H a‖ₑ ^ 2 = ∑' i : w, ‖K.integralCLM (coord i)‖ₑ ^ 2 := by
    calc ‖K.toVectorL2CLM H a‖ₑ ^ 2
        = ∫⁻ x, ‖(K.toVectorL2CLM H a) x‖ₑ ^ 2 ∂μ := enorm_sq_eq_lintegral_enorm_sq _
      _ = ∫⁻ x, (∑' i : w, ‖(K.integralCLM (coord i)) x‖ₑ ^ 2) ∂μ := by
          refine lintegral_congr_ae ?_
          filter_upwards [K.coeFn_toVectorL2CLM a, ae_all_iff.2 hTcoord_ae] with x hTa hTc
          have hmem : (K.toVectorL2CLM H a) x ∈ S := hTa.symm ▸ hint_mem x
          rw [enorm_sq_eq_tsum_inner_basis b ⟨(K.toVectorL2CLM H a) x, hmem⟩]
          refine tsum_congr fun i ↦ ?_
          rw [hTc i]
      _ = ∑' i : w, ∫⁻ x, ‖(K.integralCLM (coord i)) x‖ₑ ^ 2 ∂μ :=
          lintegral_tsum fun i ↦ (Lp.aestronglyMeasurable _).eNorm.pow_const 2
      _ = ∑' i : w, ‖K.integralCLM (coord i)‖ₑ ^ 2 :=
          tsum_congr fun i ↦ (enorm_sq_eq_lintegral_enorm_sq _).symm
  have hRHS : ‖a‖ₑ ^ 2 = ∑' i : w, ‖coord i‖ₑ ^ 2 := by
    calc ‖a‖ₑ ^ 2
        = ∫⁻ x, ‖a x‖ₑ ^ 2 ∂μ := enorm_sq_eq_lintegral_enorm_sq _
      _ = ∫⁻ x, (∑' i : w, ‖(coord i) x‖ₑ ^ 2) ∂μ := by
          refine lintegral_congr_ae ?_
          filter_upwards [hf_ae, ae_all_iff.2 hcoord_ae] with x hfx hc
          have hmem : a x ∈ S := hfx.symm ▸ hf_mem x
          rw [enorm_sq_eq_tsum_inner_basis b ⟨a x, hmem⟩]
          refine tsum_congr fun i ↦ ?_
          rw [hc i]
      _ = ∑' i : w, ∫⁻ x, ‖(coord i) x‖ₑ ^ 2 ∂μ :=
          lintegral_tsum fun i ↦ (Lp.aestronglyMeasurable _).eNorm.pow_const 2
      _ = ∑' i : w, ‖coord i‖ₑ ^ 2 :=
          tsum_congr fun i ↦ (enorm_sq_eq_lintegral_enorm_sq _).symm
  have hsq_enorm : ‖K.toVectorL2CLM H a‖ₑ ^ 2 ≤ (‖K.integralCLM‖ₑ * ‖a‖ₑ) ^ 2 := by
    calc ‖K.toVectorL2CLM H a‖ₑ ^ 2
        = ∑' i : w, ‖K.integralCLM (coord i)‖ₑ ^ 2 := hLHS
      _ ≤ ∑' i : w, (‖K.integralCLM‖ₑ * ‖coord i‖ₑ) ^ 2 := by
          refine tsum_le_tsum (fun i ↦ pow_le_pow_left' ?_ 2)
          rw [← ofReal_norm, ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _)]
          exact ENNReal.ofReal_le_ofReal (K.integralCLM.le_opNorm (coord i))
      _ = ‖K.integralCLM‖ₑ ^ 2 * ∑' i : w, ‖coord i‖ₑ ^ 2 := by
          simp_rw [mul_pow]
          rw [ENNReal.tsum_mul_left]
      _ = ‖K.integralCLM‖ₑ ^ 2 * ‖a‖ₑ ^ 2 := by rw [hRHS]
      _ = (‖K.integralCLM‖ₑ * ‖a‖ₑ) ^ 2 := (mul_pow _ _ 2).symm
  have hsq_real : ‖K.toVectorL2CLM H a‖ ^ 2 ≤ (‖K.integralCLM‖ * ‖a‖) ^ 2 := by
    rw [← ENNReal.ofReal_le_ofReal_iff (sq_nonneg _),
      ENNReal.ofReal_pow (norm_nonneg _),
      ENNReal.ofReal_pow (mul_nonneg (norm_nonneg _) (norm_nonneg _)),
      ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm, ofReal_norm, ofReal_norm]
    exact hsq_enorm
  exact le_of_sq_le_sq hsq_real (mul_nonneg (norm_nonneg _) (norm_nonneg _))

/-- The operator norm of the Bochner Hilbert-space-valued kernel integral operator is at most
the scalar operator norm `‖K.integralCLM‖`. -/
theorem norm_toVectorL2CLM_le [CompleteSpace H] [IsFiniteMeasure μ] (K : SymmKernel Ω μ) :
    ‖K.toVectorL2CLM H‖ ≤ ‖K.integralCLM‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg K.integralCLM) (norm_toVectorL2CLM_apply_le K)

end VectorOperator

/-! ### Symmetric-matrix step kernels on the unit interval -/

section StepMatrix

/-- The piecewise-constant symmetric kernel on the unit interval $[0, 1]$ induced by an
$N \times N$ real symmetric matrix $G$ via the uniform cell partition `cellFin N`. -/
def ofSymmMatrix {N : ℕ} [NeZero N] (G : Matrix (Fin N) (Fin N) ℝ) (hG : G.IsSymm) :
    SymmKernel unitInterval (volume : Measure unitInterval) where
  toFun x y := G (TauCeti.unitInterval.cellFin N x) (TauCeti.unitInterval.cellFin N y)
  symm' x y := (Matrix.IsSymm.apply hG (TauCeti.unitInterval.cellFin N x)
    (TauCeti.unitInterval.cellFin N y)).symm
  meas' := by
    have hpair : Measurable fun p : unitInterval × unitInterval ↦
        (TauCeti.unitInterval.cellFin N p.1, TauCeti.unitInterval.cellFin N p.2) :=
      (TauCeti.unitInterval.measurable_cellFin.comp measurable_fst).prodMk
        (TauCeti.unitInterval.measurable_cellFin.comp measurable_snd)
    exact (measurable_of_countable (fun ij : Fin N × Fin N ↦ G ij.1 ij.2)).comp hpair
  bdd' := by
    refine ⟨∑ i : Fin N, ∑ j : Fin N, |G i j|, fun x y ↦ ?_⟩
    have hinner : |G (TauCeti.unitInterval.cellFin N x) (TauCeti.unitInterval.cellFin N y)| ≤
        ∑ j : Fin N, |G (TauCeti.unitInterval.cellFin N x) j| :=
      Finset.single_le_sum (f := fun j ↦ |G (TauCeti.unitInterval.cellFin N x) j|)
        (fun j _ ↦ abs_nonneg _) (Finset.mem_univ _)
    exact hinner.trans (Finset.single_le_sum
      (f := fun i ↦ ∑ j : Fin N, |G i j|)
      (fun i _ ↦ Finset.sum_nonneg fun j _ ↦ abs_nonneg _) (Finset.mem_univ _))

/-- Underlying-function characterization of `SymmKernel.ofSymmMatrix`. -/
theorem ofSymmMatrix_def {N : ℕ} [NeZero N] (G : Matrix (Fin N) (Fin N) ℝ) (hG : G.IsSymm) :
    ⇑(ofSymmMatrix G hG) =
      fun x y ↦ G (TauCeti.unitInterval.cellFin N x) (TauCeti.unitInterval.cellFin N y) := by rfl

/-- Pointwise evaluation of `SymmKernel.ofSymmMatrix`. -/
@[simp, grind =]
theorem ofSymmMatrix_apply {N : ℕ} [NeZero N] (G : Matrix (Fin N) (Fin N) ℝ) (hG : G.IsSymm)
    (x y : unitInterval) :
    ofSymmMatrix G hG x y =
      G (TauCeti.unitInterval.cellFin N x) (TauCeti.unitInterval.cellFin N y) := by rfl

/-- Scalar multiplication commutes with `SymmKernel.ofSymmMatrix`. -/
@[simp]
theorem ofSymmMatrix_smul {N : ℕ} [NeZero N] (c : ℝ) {G : Matrix (Fin N) (Fin N) ℝ}
    (hG : G.IsSymm) :
    ofSymmMatrix (c • G) (hG.smul c) = c • ofSymmMatrix G hG := by
  ext x y
  simp [Matrix.smul_apply]

/-- Addition commutes with `SymmKernel.ofSymmMatrix`. -/
@[simp]
theorem ofSymmMatrix_add {N : ℕ} [NeZero N] {G H : Matrix (Fin N) (Fin N) ℝ}
    (hG : G.IsSymm) (hH : H.IsSymm) :
    ofSymmMatrix (G + H) (hG.add hH) = ofSymmMatrix G hG + ofSymmMatrix H hH := by
  ext x y
  simp [Matrix.add_apply]

/-- Subtraction commutes with `SymmKernel.ofSymmMatrix`. -/
@[simp]
theorem ofSymmMatrix_sub {N : ℕ} [NeZero N] {G H : Matrix (Fin N) (Fin N) ℝ}
    (hG : G.IsSymm) (hH : H.IsSymm) :
    ofSymmMatrix (G - H) (hG.sub hH) = ofSymmMatrix G hG - ofSymmMatrix H hH := by
  ext x y
  simp [Matrix.sub_apply]

end StepMatrix

end TauCeti.DenseGraphLimits.SymmKernel

namespace TauCeti.DenseGraphLimits.Graphon

open TauCeti.DenseGraphLimits

/-! ### Graphon operator norms, Rayleigh supremum, step graphons, and witnesses -/

section GraphonOperator

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Every graphon integral operator is a contraction on $L^2(\mu; \mathbb{R})$. -/
theorem norm_integralCLM_le_one (W : Graphon Ω μ) : ‖W.toSymmKernel.integralCLM‖ ≤ 1 :=
  W.toSymmKernel.norm_integralCLM_le_of_abs_le zero_le_one fun x y ↦ by
    rw [Graphon.coe_toSymmKernel]
    exact abs_le.2 ⟨by linarith [W.nonneg x y], W.le_one x y⟩

/-- For every graphon $W$, the Rayleigh supremum equals the operator norm of $T_W$. -/
theorem largestEigenvalue_eq_norm_integralCLM (W : Graphon Ω μ) :
    W.toSymmKernel.largestEigenvalue = ‖W.toSymmKernel.integralCLM‖ :=
  W.toSymmKernel.largestEigenvalue_eq_norm_integralCLM_of_nonneg fun x y ↦ W.nonneg x y

/-- The largest eigenvalue (Rayleigh supremum) of a graphon is nonnegative. -/
theorem largestEigenvalue_nonneg (W : Graphon Ω μ) :
    0 ≤ W.toSymmKernel.largestEigenvalue := by
  rw [largestEigenvalue_eq_norm_integralCLM]
  exact norm_nonneg _

/-- The largest eigenvalue (Rayleigh supremum) of a graphon is at most $1$. -/
theorem largestEigenvalue_le_one (W : Graphon Ω μ) :
    W.toSymmKernel.largestEigenvalue ≤ 1 := by
  rw [largestEigenvalue_eq_norm_integralCLM]
  exact norm_integralCLM_le_one W

/-- The piecewise-constant step graphon on $[0, 1]$ induced by a symmetric $[0, 1]$-valued
$N \times N$ matrix $G$. -/
def ofSymmMatrix {N : ℕ} [NeZero N] (G : Matrix (Fin N) (Fin N) ℝ) (hG : G.IsSymm)
    (h01 : ∀ i j, G i j ∈ Set.Icc (0 : ℝ) 1) :
    Graphon unitInterval (volume : Measure unitInterval) where
  toSymmKernel := SymmKernel.ofSymmMatrix G hG
  mem01' _ _ := h01 _ _

/-- Underlying symmetric kernel of `Graphon.ofSymmMatrix`. -/
@[simp]
theorem toSymmKernel_ofSymmMatrix {N : ℕ} [NeZero N] (G : Matrix (Fin N) (Fin N) ℝ)
    (hG : G.IsSymm) (h01 : ∀ i j, G i j ∈ Set.Icc (0 : ℝ) 1) :
    (Graphon.ofSymmMatrix G hG h01).toSymmKernel = SymmKernel.ofSymmMatrix G hG := by rfl

/-- Underlying-function characterization of `Graphon.ofSymmMatrix`. -/
theorem ofSymmMatrix_def {N : ℕ} [NeZero N] (G : Matrix (Fin N) (Fin N) ℝ) (hG : G.IsSymm)
    (h01 : ∀ i j, G i j ∈ Set.Icc (0 : ℝ) 1) :
    ⇑(Graphon.ofSymmMatrix G hG h01) =
      fun x y ↦ G (TauCeti.unitInterval.cellFin N x) (TauCeti.unitInterval.cellFin N y) := by rfl

/-- Pointwise evaluation of `Graphon.ofSymmMatrix`. -/
@[simp, grind =]
theorem ofSymmMatrix_apply {N : ℕ} [NeZero N] (G : Matrix (Fin N) (Fin N) ℝ) (hG : G.IsSymm)
    (h01 : ∀ i j, G i j ∈ Set.Icc (0 : ℝ) 1) (x y : unitInterval) :
    Graphon.ofSymmMatrix G hG h01 x y =
      G (TauCeti.unitInterval.cellFin N x) (TauCeti.unitInterval.cellFin N y) := by rfl

end GraphonOperator

section GraphonWitnesses

variable {Ω : Type*} [MeasurableSpace Ω]

/-- On any probability space, the constant-$1$ graphon has operator norm $1$. -/
theorem norm_integralCLM_const_one (μ : Measure Ω) [IsProbabilityMeasure μ] :
    ‖(Graphon.const μ 1).toSymmKernel.integralCLM‖ = 1 := by
  refine le_antisymm (norm_integralCLM_le_one (Graphon.const μ 1)) ?_
  set u : Lp ℝ 2 μ := Lp.const 2 μ (1 : ℝ)
  have hu_norm : ‖u‖ = 1 := by
    rw [Lp.norm_const' 2 μ (1 : ℝ) two_ne_zero ENNReal.ofNat_ne_top]
    simp [Measure.real]
  have hTu : (Graphon.const μ 1).toSymmKernel.integralCLM u = u := by
    refine Lp.ext ?_
    filter_upwards [(Graphon.const μ 1).toSymmKernel.coeFn_integralCLM u,
      Lp.coeFn_const 2 μ (1 : ℝ)] with x hTx hux
    rw [hTx, hux, Function.const_apply]
    have hint : ∫ y, (Graphon.const μ 1).toSymmKernel x y * u y ∂μ = ∫ _ : Ω, (1 : ℝ) ∂μ := by
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_const 2 μ (1 : ℝ)] with y hy
      rw [hy, Function.const_apply, Graphon.coe_toSymmKernel, Graphon.const_apply]
      simp
    rw [hint, integral_const, probReal_univ, one_smul]
  have hle := (Graphon.const μ 1).toSymmKernel.integralCLM.le_opNorm u
  rw [hTu, hu_norm, mul_one] at hle
  exact hle

/-- On any probability space, the constant-$1$ graphon has largest eigenvalue $1$. -/
theorem largestEigenvalue_const_one (μ : Measure Ω) [IsProbabilityMeasure μ] :
    (Graphon.const μ 1).toSymmKernel.largestEigenvalue = 1 := by
  rw [largestEigenvalue_eq_norm_integralCLM, norm_integralCLM_const_one]

/-- Non-degenerate unit-interval witness: the constant-$1$ graphon on $[0, 1]$ has operator
norm $1$. -/
theorem norm_integralCLM_const_one_unitInterval :
    ‖(Graphon.const (volume : Measure unitInterval) 1).toSymmKernel.integralCLM‖ = 1 :=
  norm_integralCLM_const_one (volume : Measure unitInterval)

/-- Non-degenerate unit-interval witness: the constant-$1$ graphon on $[0, 1]$ has largest
eigenvalue $1$. -/
theorem largestEigenvalue_const_one_unitInterval :
    (Graphon.const (volume : Measure unitInterval) 1).toSymmKernel.largestEigenvalue = 1 :=
  largestEigenvalue_const_one (volume : Measure unitInterval)

end GraphonWitnesses

end TauCeti.DenseGraphLimits.Graphon
