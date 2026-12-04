/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.IntegralOperator.HilleTamarkinCompact
public import PaperLib.Analysis.IntegralOperator.RegularKernel
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Support
public import TauCeti.Analysis.InnerProductSpace.HilbertSchmidt.Basic

import PaperLib.Analysis.Spectral.SkewAdjointCompact
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import TauCeti.Analysis.InnerProductSpace.L2.Product
import TauCeti.Analysis.InnerProductSpace.OrthogonalFamily
import TauCeti.Analysis.InnerProductSpace.Parseval
import TauCeti.MeasureTheory.Function.Lp.Product

/-!
# Spectral Decomposition and Optimal Approximation of Skew-Symmetric `L²` Integral Kernels

Develops the Hilbert–Schmidt spectral theory for skew-symmetric integral kernels
$K \in L^2(\nu \otimes \nu)$ on $\sigma$-finite measure spaces: skew-adjointness of the induced
integral operator `regularKernelCLM K 2`, exact Hilbert–Schmidt norm identity
$\|T_K\|_{\mathrm{HS}}^2 = \int \|K\|^2\,d(\nu \otimes \nu)$, canonical countable antitone
`2`-plane spectral expansion in $L^2(\nu \otimes \nu)$ with pointwise canonical integral
eigenfunction representatives, best rank-at-most-$2r$ $L^2$ approximation among both finite-rank
integral operators and separable kernels, a Bessel-type row continuity bound, continuous/support
a.e.-to-everywhere uniqueness lemmas, and concrete examples on $(\mathbb{R}, \mathrm{volume})$.

## Main declarations

- `MeasureTheory.adjoint_regularKernelCLM_two_ae`,
  `MeasureTheory.adjoint_regularKernelCLM_two`,
  `MeasureTheory.hilbertSchmidtNorm_sq_regularKernelCLM_two`.
- `MeasureTheory.skewPairKernel`, `MeasureTheory.skewPairKernel_def`,
  `MeasureTheory.skewPairKernel_apply`, `MeasureTheory.memLp_skewPairKernel`,
  `MeasureTheory.exists_skewSymmetricKernel_spectralPairs`,
  `MeasureTheory.l2_sq_sub_evenRankTrunc_of_pairs`,
  `MeasureTheory.exists_evenRankTrunc_l2_bestApprox_of_skewSymmetric`.
- `MeasureTheory.skewSymmetricKernel_row_bessel_bound`,
  `MeasureTheory.eqOn_of_continuousOn_of_ae_eq_restrict`,
  `MeasureTheory.prod_support_subset_support_prod`.
- `MeasureTheory.unitIccSkewKernel`,
  `MeasureTheory.adjoint_regularKernelCLM_unitIccSkewKernel`,
  `MeasureTheory.hilbertSchmidtNorm_sq_regularKernelCLM_unitIccSkewKernel`,
  `MeasureTheory.not_adjoint_eq_neg_regularKernelCLM_indicator_unitIcc`.
-/

public section
noncomputable section

open Function Filter Topology InnerProductSpace
open scoped ENNReal NNReal ComplexConjugate

namespace MeasureTheory

/-! ### 1. Skew-Adjointness and Hilbert–Schmidt Norm of `L²` Integral Operators -/

section SkewAdjointAndHilbertSchmidt

private lemma memLp_conj {α 𝕜 : Type*} [MeasurableSpace α] {μ : Measure α} [RCLike 𝕜]
    {p : ℝ≥0∞} {f : α → 𝕜} (hf : MemLp f p μ) : MemLp (fun x ↦ conj (f x)) p μ :=
  hf.mono (RCLike.conjCLE.continuous.comp_aestronglyMeasurable hf.aestronglyMeasurable)
    (.of_forall fun _ ↦ (RCLike.norm_conj _).le)

private def conjLp {α 𝕜 : Type*} [MeasurableSpace α] {μ : Measure α} [RCLike 𝕜]
    (u : Lp 𝕜 2 μ) : Lp 𝕜 2 μ :=
  (memLp_conj (Lp.memLp u)).toLp (fun x ↦ conj (u x))

private lemma coeFn_conjLp {α 𝕜 : Type*} [MeasurableSpace α] {μ : Measure α} [RCLike 𝕜]
    (u : Lp 𝕜 2 μ) : (conjLp u : α → 𝕜) =ᵐ[μ] fun x ↦ conj (u x) :=
  (memLp_conj (Lp.memLp u)).coeFn_toLp

private lemma inner_conjLp_conjLp {α 𝕜 : Type*} [MeasurableSpace α] {μ : Measure α}
    [RCLike 𝕜] (u v : Lp 𝕜 2 μ) : ⟪conjLp u, conjLp v⟫_𝕜 = conj ⟪u, v⟫_𝕜 := by
  rw [L2.inner_def, L2.inner_def, ← integral_conj]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_conjLp u, coeFn_conjLp v] with x hx hy
  simp only [RCLike.inner_apply', hx, hy, starRingEnd_apply, star_star, map_mul]

private lemma conjLp_conjLp {α 𝕜 : Type*} [MeasurableSpace α] {μ : Measure α} [RCLike 𝕜]
    (u : Lp 𝕜 2 μ) : conjLp (conjLp u) = u :=
  Lp.ext <| by
    filter_upwards [coeFn_conjLp (conjLp u), coeFn_conjLp u] with x hx hy
    rw [hx, hy]
    exact star_star (u x)

private lemma hilbertBasis_conj {α 𝕜 ι : Type*} [MeasurableSpace α] {μ : Measure α} [RCLike 𝕜]
    (b : HilbertBasis ι 𝕜 (Lp 𝕜 2 μ)) :
    ∃ bc : HilbertBasis ι 𝕜 (Lp 𝕜 2 μ), ∀ i, (bc i : α → 𝕜) =ᵐ[μ] fun x ↦ conj (b i x) := by
  classical
  have horth : Orthonormal 𝕜 (fun i ↦ conjLp (b i)) := by
    rw [orthonormal_iff_ite]
    intro i j
    rw [inner_conjLp_conjLp, orthonormal_iff_ite.mp b.orthonormal i j]
    split_ifs <;> simp
  have hbot : (Submodule.span 𝕜 (Set.range (fun i ↦ conjLp (b i))))ᗮ = ⊥ := by
    refine (Submodule.eq_bot_iff _).mpr fun x hx ↦ ?_
    rw [Submodule.mem_orthogonal] at hx
    have hcx : conjLp x = 0 := by
      refine (Submodule.eq_bot_iff _).mp
        (Submodule.topologicalClosure_eq_top_iff.mp b.dense_span) (conjLp x) ?_
      rw [Submodule.mem_orthogonal]
      intro u hu
      refine Submodule.span_induction (fun _ ⟨i, hi⟩ ↦ ?_) (by simp)
        (fun _ _ _ _ ha hb ↦ by rw [inner_add_left, ha, hb, add_zero])
        (fun r _ _ ha ↦ by rw [inner_smul_left, ha, mul_zero]) hu
      rw [← hi]
      have h1 : ⟪conjLp (b i), conjLp (conjLp x)⟫_𝕜 = 0 := by
        rw [conjLp_conjLp]
        exact hx _ (Submodule.subset_span ⟨i, rfl⟩)
      rw [inner_conjLp_conjLp] at h1
      simpa using congrArg conj h1
    have hcz : conjLp (0 : Lp 𝕜 2 μ) = 0 := Lp.ext <| by
      filter_upwards [coeFn_conjLp (0 : Lp 𝕜 2 μ), Lp.coeFn_zero 𝕜 2 μ] with y hy hz
      rw [hy, hz, Pi.zero_apply, map_zero]
    calc x = conjLp (conjLp x) := (conjLp_conjLp x).symm
      _ = conjLp 0 := by rw [hcx]
      _ = 0 := hcz
  refine ⟨HilbertBasis.mkOfOrthogonalEqBot horth hbot, fun i ↦ ?_⟩
  rw [HilbertBasis.coe_mkOfOrthogonalEqBot]
  exact coeFn_conjLp (b i)

/-- **Skew-adjointness of skew-symmetric `L²` kernel operators (a.e. form)**: if `K ∈ L²(μ ⊗ μ)`
satisfies `star (K y x) = -K x y` a.e., then
`(regularKernelCLM K 2 hreg).adjoint = -(regularKernelCLM K 2 hreg)`. -/
theorem adjoint_regularKernelCLM_two_ae {Ω 𝕜 : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [SFinite μ] [RCLike 𝕜] {K : Ω → Ω → 𝕜} (hK : MemLp (uncurry K) 2 (μ.prod μ))
    (hreg : IsRegularKernelLp μ 2 K)
    (hSkew : ∀ᵐ z : Ω × Ω ∂(μ.prod μ), star (K z.2 z.1) = -K z.1 z.2) :
    (regularKernelCLM K 2 hreg).adjoint = -(regularKernelCLM K 2 hreg) := by
  let T := regularKernelCLM K 2 hreg
  rw [eq_comm, ContinuousLinearMap.eq_adjoint_iff]
  intro u v
  rw [neg_apply, inner_neg_left, neg_eq_iff_eq_neg]
  have hLHS : ⟪T u, v⟫_𝕜 = ∫ x, (∫ y, conj (K x y) * conj (u y) ∂μ) * v x ∂μ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_regularKernelCLM hreg u] with x hx
    rw [RCLike.inner_apply', hx, ← integral_conj]
    simp_rw [map_mul]
  have hRHS : ⟪u, T v⟫_𝕜 = ∫ y, conj (u y) * ∫ x, K y x * v x ∂μ ∂μ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_regularKernelCLM hreg v] with y hy
    rw [RCLike.inner_apply', hy]
  have hF_int : Integrable (uncurry fun x y ↦ (conj (K x y) * conj (u y)) * v x) (μ.prod μ) := by
    have hKc : MemLp (fun z : Ω × Ω ↦ conj (K z.1 z.2)) 2 (μ.prod μ) := memLp_conj hK
    have hvu : MemLp (fun z : Ω × Ω ↦ conj (u z.2) * v z.1) 2 (μ.prod μ) :=
      ((Lp.memLp v).mul_prod (memLp_conj (Lp.memLp u))).ae_eq
        (.of_forall fun _ ↦ mul_comm _ _)
    exact (hKc.integrable_mul hvu).congr (.of_forall fun z ↦ by
      simp only [Pi.mul_apply, uncurry]; ring)
  have hSkew_swap : ∀ᵐ z : Ω × Ω ∂(μ.prod μ), conj (K z.1 z.2) = -K z.2 z.1 :=
    (Measure.measurePreserving_swap.quasiMeasurePreserving.ae hSkew).mono fun z hz ↦ by
      simpa [RCLike.star_def] using hz
  rw [hLHS, hRHS, ← integral_neg]
  calc ∫ x, (∫ y, conj (K x y) * conj (u y) ∂μ) * v x ∂μ
      = ∫ x, ∫ y, (conj (K x y) * conj (u y)) * v x ∂μ ∂μ := by simp_rw [integral_mul_const]
    _ = ∫ y, ∫ x, (conj (K x y) * conj (u y)) * v x ∂μ ∂μ := integral_integral_swap hF_int
    _ = ∫ y, -(conj (u y) * ∫ x, K y x * v x ∂μ) ∂μ := by
        refine integral_congr_ae ?_
        filter_upwards [Measure.ae_ae_of_ae_prod
          (Measure.measurePreserving_swap.quasiMeasurePreserving.ae hSkew_swap)] with y hy
        rw [← integral_const_mul, ← integral_neg]
        refine integral_congr_ae (hy.mono fun x hx ↦ ?_)
        simp only [Prod.fst_swap, Prod.snd_swap] at hx
        dsimp only
        rw [hx]
        ring

/-- **Skew-adjointness of skew-symmetric `L²` kernel operators (pointwise form)**. -/
theorem adjoint_regularKernelCLM_two {Ω 𝕜 : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [SFinite μ] [RCLike 𝕜] {K : Ω → Ω → 𝕜} (hK : MemLp (uncurry K) 2 (μ.prod μ))
    (hreg : IsRegularKernelLp μ 2 K) (hSkew : ∀ x y, star (K y x) = -K x y) :
    (regularKernelCLM K 2 hreg).adjoint = -(regularKernelCLM K 2 hreg) :=
  adjoint_regularKernelCLM_two_ae hK hreg (.of_forall fun z ↦ hSkew z.1 z.2)

private lemma hilbertSchmidtEnergy_regularKernelCLM_two {Ω 𝕜 ι : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [SigmaFinite μ] [RCLike 𝕜] {K : Ω → Ω → 𝕜}
    (hK : MemLp (uncurry K) 2 (μ.prod μ)) (hreg : IsRegularKernelLp μ 2 K)
    (b : HilbertBasis ι 𝕜 (Lp 𝕜 2 μ)) :
    (regularKernelCLM K 2 hreg).hilbertSchmidtEnergy b = ‖hK.toLp (uncurry K)‖ₑ ^ 2 := by
  let T := regularKernelCLM K 2 hreg
  let k := hK.toLp (uncurry K)
  obtain ⟨bc, hbc⟩ := hilbertBasis_conj b
  have hinner (i j : ι) : ⟪b j, T (b i)⟫_𝕜 = ⟪(b.prod bc) (j, i), k⟫_𝕜 := by
    have h1 : ⟪b j, T (b i)⟫_𝕜 = ∫ x, star (b j x) * ∫ y, K x y * b i y ∂μ ∂μ := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [coeFn_regularKernelCLM hreg (b i)] with x hx
      rw [RCLike.inner_apply', hx, starRingEnd_apply]
    have hint : Integrable (fun z : Ω × Ω ↦ ⟪(b.prod bc) (j, i) z, k z⟫_𝕜) (μ.prod μ) :=
      L2.integrable_inner ((b.prod bc) (j, i)) k
    have hcoe : (fun z : Ω × Ω ↦ ⟪(b.prod bc) (j, i) z, k z⟫_𝕜) =ᵐ[μ.prod μ]
        fun z ↦ star (b j z.1) * (K z.1 z.2 * b i z.2) := by
      filter_upwards [HilbertBasis.coeFn_prod b bc (j, i), hK.coeFn_toLp,
        Measure.quasiMeasurePreserving_snd.ae (hbc i)] with z h1z h2z h3z
      rw [RCLike.inner_apply', h1z, h2z, h3z]
      simp only [uncurry, starRingEnd_apply, star_mul', star_star]
      ring
    have hint2 : Integrable (fun z : Ω × Ω ↦ star (b j z.1) * (K z.1 z.2 * b i z.2))
        (μ.prod μ) := hint.congr hcoe
    have h2 : ⟪(b.prod bc) (j, i), k⟫_𝕜 = ∫ x, star (b j x) * ∫ y, K x y * b i y ∂μ ∂μ := by
      rw [L2.inner_def, integral_congr_ae hcoe, integral_prod _ hint2]
      refine integral_congr_ae (.of_forall fun x ↦ ?_)
      dsimp only
      exact integral_const_mul (star (b j x)) _
    exact h1.trans h2.symm
  rw [T.hilbertSchmidtEnergy_eq_tsum_tsum b b]
  simp_rw [hinner]
  have hswap : (∑' p : ι × ι, ‖⟪(b.prod bc) (p.2, p.1), k⟫_𝕜‖ₑ ^ 2) =
      ∑' p : ι × ι, ‖⟪b.prod bc p, k⟫_𝕜‖ₑ ^ 2 :=
    (Equiv.prodComm ι ι).tsum_eq (fun p : ι × ι ↦ ‖⟪b.prod bc p, k⟫_𝕜‖ₑ ^ 2)
  rw [← tsum_prod' (f := fun p : ι × ι ↦ ‖⟪(b.prod bc) (p.2, p.1), k⟫_𝕜‖ₑ ^ 2),
    hswap, (b.prod bc).tsum_enorm_sq_inner k]

/-- **Hilbert–Schmidt norm of an `L²` integral operator**: for `K ∈ L²(μ ⊗ μ)` on a `σ`-finite
space, `‖regularKernelCLM K 2 hreg‖_HS ^ 2 = ∫ z, ‖uncurry K z‖ ^ 2 ∂(μ.prod μ)`. -/
theorem hilbertSchmidtNorm_sq_regularKernelCLM_two {Ω 𝕜 : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [SigmaFinite μ] [RCLike 𝕜] {K : Ω → Ω → 𝕜}
    (hK : MemLp (uncurry K) 2 (μ.prod μ)) (hreg : IsRegularKernelLp μ 2 K) :
    (regularKernelCLM K 2 hreg).hilbertSchmidtNorm ^ 2 =
      ∫ z : Ω × Ω, ‖uncurry K z‖ ^ 2 ∂(μ.prod μ) := by
  obtain ⟨_, b, -⟩ := exists_hilbertBasis 𝕜 (Lp 𝕜 2 μ)
  let k := hK.toLp (uncurry K)
  have hnorm : ‖k‖ ^ 2 = ∫ z : Ω × Ω, ‖uncurry K z‖ ^ 2 ∂(μ.prod μ) := by
    rw [norm_sq_eq_re_inner (𝕜 := 𝕜) k, L2.inner_def]
    change (RCLike.reCLM : 𝕜 →L[ℝ] ℝ) (∫ z, ⟪k z, k z⟫_𝕜 ∂(μ.prod μ)) = _
    rw [← (RCLike.reCLM : 𝕜 →L[ℝ] ℝ).integral_comp_comm (L2.integrable_inner k k)]
    refine integral_congr_ae (hK.coeFn_toLp.mono fun z hz ↦ ?_)
    change RCLike.re ⟪k z, k z⟫_𝕜 = ‖uncurry K z‖ ^ 2
    rw [← norm_sq_eq_re_inner (𝕜 := 𝕜), hz]
  rw [(regularKernelCLM K 2 hreg).sq_hilbertSchmidtNorm b,
    hilbertSchmidtEnergy_regularKernelCLM_two hK hreg b,
    ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), ENNReal.toReal_ofReal (sq_nonneg _),
    hnorm]

end SkewAdjointAndHilbertSchmidt

/-! ### 2. Skew-Pair Kernels, Spectral Decomposition, and Even-Rank Optimality -/

section SkewPairKernels

/-- Rank-two skew-symmetric kernel `(x, y) ↦ c * (u x * v y - v x * u y)` built from one pair
of scalar functions `(u, v)` and weight `c`. -/
@[expose]
def skewPairKernel {Ω : Type*} {𝕜 : Type*} [Ring 𝕜] (c : 𝕜) (u v : Ω → 𝕜) (x y : Ω) : 𝕜 :=
  c * (u x * v y - v x * u y)

/-- Definitional formula for `MeasureTheory.skewPairKernel`. -/
theorem skewPairKernel_def {Ω 𝕜 : Type*} [Ring 𝕜] (c : 𝕜) (u v : Ω → 𝕜) (x y : Ω) :
    skewPairKernel c u v x y = c * (u x * v y - v x * u y) := rfl

/-- Pointwise evaluation of `MeasureTheory.skewPairKernel`. -/
@[simp, grind =]
theorem skewPairKernel_apply {Ω 𝕜 : Type*} [Ring 𝕜] (c : 𝕜) (u v : Ω → 𝕜) (x y : Ω) :
    skewPairKernel c u v x y = c * (u x * v y - v x * u y) := rfl

/-- Every `skewPairKernel` with `L²(ν)` factors belongs to `L²(ν ⊗ ν)`. -/
theorem memLp_skewPairKernel {Ω 𝕜 : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    [RCLike 𝕜] (c : 𝕜) {u v : Ω → 𝕜} (hu : MemLp u 2 ν) (hv : MemLp v 2 ν) :
    MemLp (uncurry (skewPairKernel c u v)) 2 (ν.prod ν) := by
  change MemLp (fun z : Ω × Ω ↦ c • (u z.1 * v z.2 - v z.1 * u z.2)) 2 (ν.prod ν)
  exact ((hu.mul_prod hv).sub (hv.mul_prod hu)).const_smul c

private lemma memLp_finset_sum_uncurry {Ω 𝕜 ι : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    [NormedAddCommGroup 𝕜] (s : Finset ι) {K : ι → Ω → Ω → 𝕜}
    (hK : ∀ i ∈ s, MemLp (uncurry (K i)) 2 (ν.prod ν)) :
    MemLp (uncurry fun x y ↦ ∑ i ∈ s, K i x y) 2 (ν.prod ν) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact (MemLp.zero : MemLp (0 : Ω × Ω → 𝕜) 2 (ν.prod ν))
  | @insert a t ha ih =>
    have heq : (uncurry fun x y ↦ ∑ i ∈ insert a t, K i x y) =
        fun z ↦ uncurry (K a) z + (uncurry fun x y ↦ ∑ i ∈ t, K i x y) z := by
      ext ⟨x, y⟩; simp [uncurry, Finset.sum_insert ha]
    rw [heq]
    exact (hK a (Finset.mem_insert_self a t)).add
      (ih fun i hi ↦ hK i (Finset.mem_insert_of_mem hi))

private lemma regularKernelCLM_two_congr_ae {Ω 𝕜 : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    [SFinite ν] [RCLike 𝕜] {K₁ K₂ : Ω → Ω → 𝕜}
    (hK₁ : MemLp (uncurry K₁) 2 (ν.prod ν)) (hK₂ : MemLp (uncurry K₂) 2 (ν.prod ν))
    (hEq : uncurry K₁ =ᵐ[ν.prod ν] uncurry K₂) :
    regularKernelCLM K₁ 2 (isRegularKernelLp_two_of_memLp hK₁) =
      regularKernelCLM K₂ 2 (isRegularKernelLp_two_of_memLp hK₂) := by
  let h₁ := isHilleTamarkinKernel_two_iff_memLp.mp hK₁
  let h₂ := isHilleTamarkinKernel_two_iff_memLp.mp hK₂
  have aux : ∀ (q : ℝ≥0∞) (hq : q = ENNReal.ofReal 2) [Fact (1 ≤ q)]
      (h₁' : IsRegularKernelLp ν q K₁) (h₂' : IsRegularKernelLp ν q K₂),
      regularKernelCLM K₁ q h₁' = regularKernelCLM K₂ q h₂' := by
    intro q hq _ h₁' h₂'
    subst hq
    rw [regularKernelCLM_eq_hilleTamarkinCLM h₁, regularKernelCLM_eq_hilleTamarkinCLM h₂]
    exact hilleTamarkinCLM_congr_ae h₁ h₂ hEq
  exact aux 2 (by norm_num) (isRegularKernelLp_two_of_memLp hK₁)
    (isRegularKernelLp_two_of_memLp hK₂)

private lemma regularKernelCLM_two_sub {Ω 𝕜 : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    [SFinite ν] [RCLike 𝕜] {K₁ K₂ : Ω → Ω → 𝕜}
    (hK₁ : MemLp (uncurry K₁) 2 (ν.prod ν)) (hK₂ : MemLp (uncurry K₂) 2 (ν.prod ν)) :
    regularKernelCLM (fun x y ↦ K₁ x y - K₂ x y) 2 (isRegularKernelLp_two_of_memLp (hK₁.sub hK₂)) =
      regularKernelCLM K₁ 2 (isRegularKernelLp_two_of_memLp hK₁) -
        regularKernelCLM K₂ 2 (isRegularKernelLp_two_of_memLp hK₂) := by
  let h₁ := isHilleTamarkinKernel_two_iff_memLp.mp hK₁
  let h₂ := isHilleTamarkinKernel_two_iff_memLp.mp hK₂
  have aux : ∀ (q : ℝ≥0∞) (hq : q = ENNReal.ofReal 2) [Fact (1 ≤ q)]
      (h₁' : IsRegularKernelLp ν q K₁) (h₂' : IsRegularKernelLp ν q K₂)
      (hsub' : IsRegularKernelLp ν q fun x y ↦ K₁ x y - K₂ x y),
      regularKernelCLM (fun x y ↦ K₁ x y - K₂ x y) q hsub' =
        regularKernelCLM K₁ q h₁' - regularKernelCLM K₂ q h₂' := by
    intro q hq _ h₁' h₂' hsub'
    subst hq
    rw [regularKernelCLM_eq_hilleTamarkinCLM (h₁.sub h₂),
      regularKernelCLM_eq_hilleTamarkinCLM h₁, regularKernelCLM_eq_hilleTamarkinCLM h₂,
      ← hilleTamarkinCLM_sub h₁ h₂]
  exact aux 2 (by norm_num) _ _ _

private lemma regularKernelCLM_two_sum {Ω 𝕜 ι : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    [SFinite ν] [RCLike 𝕜] (s : Finset ι) {K : ι → Ω → Ω → 𝕜}
    (hK : ∀ i ∈ s, MemLp (uncurry (K i)) 2 (ν.prod ν)) :
    regularKernelCLM (fun x y ↦ ∑ i ∈ s, K i x y) 2
        (isRegularKernelLp_two_of_memLp (memLp_finset_sum_uncurry s hK)) =
      ∑ i ∈ s.attach, regularKernelCLM (K i.1) 2 (isRegularKernelLp_two_of_memLp (hK i.1 i.2)) := by
  have hpq : (2 : ℝ).HolderConjugate 2 := Real.holderConjugate_iff.2 (by norm_num)
  let hK' : ∀ i ∈ s, IsHilleTamarkinKernel ν ν 2 2 (K i) :=
    fun i hi ↦ isHilleTamarkinKernel_two_iff_memLp.mp (hK i hi)
  have aux : ∀ (q : ℝ≥0∞) (hq : q = ENNReal.ofReal 2) [Fact (1 ≤ q)]
      (hsum' : IsRegularKernelLp ν q fun x y ↦ ∑ i ∈ s, K i x y)
      (hi' : ∀ i ∈ s, IsRegularKernelLp ν q (K i)),
      regularKernelCLM (fun x y ↦ ∑ i ∈ s, K i x y) q hsum' =
        ∑ i ∈ s.attach, regularKernelCLM (K i.1) q (hi' i.1 i.2) := by
    intro q hq _ hsum' hi'
    subst hq
    rw [regularKernelCLM_eq_hilleTamarkinCLM (IsHilleTamarkinKernel.sum s hpq hK'),
      hilleTamarkinCLM_sum s hpq hK']
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact (regularKernelCLM_eq_hilleTamarkinCLM (hK' i.1 i.2) (hi' i.1 i.2)).symm
  exact aux 2 (by norm_num) (isRegularKernelLp_two_of_memLp (memLp_finset_sum_uncurry s hK))
    fun i hi ↦ isRegularKernelLp_two_of_memLp (hK i hi)

private lemma regularKernelCLM_two_mul {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    [SFinite ν] {a b : Ω → ℝ} (ha : MemLp a 2 ν) (hb : MemLp b 2 ν) :
    regularKernelCLM (fun x y ↦ a x * b y) 2 (isRegularKernelLp_two_of_memLp (ha.mul_prod hb)) =
      rankOne ℝ (ha.toLp a) (hb.toLp b) := by
  refine ContinuousLinearMap.ext fun u ↦ (regularKernelCLM_eq_iff _).2 ?_
  have h1 : ⟪hb.toLp b, u⟫_ℝ = ∫ y, b y * u y ∂ν := by
    rw [L2.inner_def]
    exact integral_congr_ae (hb.coeFn_toLp.mono fun y hy ↦ by
      simp [RCLike.inner_apply, hy, mul_comm])
  filter_upwards [Lp.coeFn_smul ⟪hb.toLp b, u⟫_ℝ (ha.toLp a), ha.coeFn_toLp] with x hx1 hx2
  rw [rankOne_apply, hx1, Pi.smul_apply, smul_eq_mul, hx2, h1, mul_comm, ← integral_const_mul]
  exact integral_congr_ae (.of_forall fun _ ↦ mul_assoc _ _ _)

private lemma regularKernelCLM_skewPairKernel {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    [SFinite ν] (c : ℝ) {u v : Ω → ℝ} (hu : MemLp u 2 ν) (hv : MemLp v 2 ν) :
    regularKernelCLM (skewPairKernel c u v) 2
        (isRegularKernelLp_two_of_memLp (memLp_skewPairKernel c hu hv)) =
      c • (rankOne ℝ (hu.toLp u) (hv.toLp v) - rankOne ℝ (hv.toLp v) (hu.toLp u)) := by
  have hcu : MemLp (fun x ↦ c * u x) 2 ν := hu.const_smul c
  have hcv : MemLp (fun x ↦ c * v x) 2 ν := hv.const_smul c
  have hsub : MemLp (uncurry fun x y ↦ (c * u x) * v y - (c * v x) * u y) 2 (ν.prod ν) :=
    (hcu.mul_prod hv).sub (hcv.mul_prod hu)
  have heq : uncurry (skewPairKernel c u v) =ᵐ[ν.prod ν]
      uncurry (fun x y ↦ (c * u x) * v y - (c * v x) * u y) :=
    .of_forall fun z ↦ by simp [uncurry, skewPairKernel_apply]; ring
  rw [regularKernelCLM_two_congr_ae (memLp_skewPairKernel c hu hv) hsub heq,
    regularKernelCLM_two_sub (hcu.mul_prod hv) (hcv.mul_prod hu),
    regularKernelCLM_two_mul hcu hv, regularKernelCLM_two_mul hcv hu]
  have hto1 : hcu.toLp (fun x ↦ c * u x) = c • hu.toLp u := by
    rw [← MemLp.toLp_const_smul c hu]; rfl
  have hto2 : hcv.toLp (fun x ↦ c * v x) = c • hv.toLp v := by
    rw [← MemLp.toLp_const_smul c hv]; rfl
  refine ContinuousLinearMap.ext fun w ↦ ?_
  simp only [sub_apply, smul_apply, rankOne_apply, hto1, hto2, smul_smul]
  module

private lemma rank_rankOne_le_one_real {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u v : E) : ((rankOne ℝ u v : E →L[ℝ] E) : E →ₗ[ℝ] E).rank ≤ 1 := by
  refine (Submodule.rank_mono ?_).trans (by simpa using rank_span_le ({u} : Set E))
  rintro _ ⟨_, rfl⟩
  exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton u))

private lemma summable_of_pairwise_inner_eq_zero {E ι : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {f : ι → E}
    (horth : Pairwise fun i j ↦ ⟪f i, f j⟫_ℝ = 0)
    (hsum : Summable fun i ↦ ‖f i‖ ^ 2) : Summable f := by
  rw [summable_iff_vanishing_norm]
  intro ε hε
  obtain ⟨s, hs⟩ := summable_iff_vanishing_norm.mp hsum (ε ^ 2) (sq_pos_of_pos hε)
  refine ⟨s, fun t ht ↦ ?_⟩
  have hnorm_sq : ‖∑ i ∈ t, f i‖ ^ 2 < ε ^ 2 := by
    rw [TauCeti.norm_sum_sq_eq_sum_norm_sq_of_pairwise_inner_eq_zero (horth.set_pairwise _)]
    exact (le_abs_self _).trans_lt (by simpa [Real.norm_eq_abs] using hs t ht)
  nlinarith [norm_nonneg (∑ i ∈ t, f i), hε]

private lemma inner_regularKernelCLM_two_eq_prodMul {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    [SFinite ν] {K : Ω → Ω → ℝ} (hK : MemLp (uncurry K) 2 (ν.prod ν))
    (u v : Lp ℝ 2 ν) :
    ⟪v, regularKernelCLM K 2 (isRegularKernelLp_two_of_memLp hK) u⟫_ℝ =
      ⟪Lp.prodMul v u, hK.toLp (uncurry K)⟫_ℝ := by
  let T := regularKernelCLM K 2 (isRegularKernelLp_two_of_memLp hK)
  have h1 : ⟪v, T u⟫_ℝ = ∫ x, v x * ∫ y, K x y * u y ∂ν ∂ν := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_regularKernelCLM (isRegularKernelLp_two_of_memLp hK) u] with x hx
    rw [RCLike.inner_apply', conj_trivial, hx]
  have hint : Integrable (fun z : Ω × Ω ↦ ⟪(Lp.prodMul v u) z, (hK.toLp (uncurry K)) z⟫_ℝ)
      (ν.prod ν) := L2.integrable_inner (Lp.prodMul v u) (hK.toLp (uncurry K))
  have hcoe : (fun z : Ω × Ω ↦ ⟪(Lp.prodMul v u) z, (hK.toLp (uncurry K)) z⟫_ℝ) =ᵐ[ν.prod ν]
      fun z ↦ v z.1 * (K z.1 z.2 * u z.2) := by
    filter_upwards [Lp.coeFn_prodMul v u, hK.coeFn_toLp] with z h1z h2z
    rw [RCLike.inner_apply', conj_trivial, h1z, h2z]
    simp only [uncurry]
    ring
  have h2 : ⟪Lp.prodMul v u, hK.toLp (uncurry K)⟫_ℝ = ∫ x, v x * ∫ y, K x y * u y ∂ν ∂ν := by
    rw [L2.inner_def, integral_congr_ae hcoe, integral_prod _ (hint.congr hcoe)]
    exact integral_congr_ae (.of_forall fun x ↦ integral_const_mul (v x) _)
  exact h1.trans h2.symm

/-- **Spectral two-plane decomposition of skew-symmetric `L²` kernels**: for any `σ`-finite
measure space `(Ω, ν)` and any skew-symmetric kernel `K ∈ L²(ν ⊗ ν)`, the integral operator
`T := regularKernelCLM K 2` admits a decreasing `ℕ`-indexed sequence of nonnegative frequencies
`ω` (with `ω n > 0 ↔ n < N`) and orthonormal real `L²(ν)` pairs `(q₁ n, q₂ n)` represented
pointwise everywhere for `n < N` by `q₁ n x = (ω n)⁻¹ ∫ y, K x y * q₂ n y ∂ν` and
`q₂ n x = -(ω n)⁻¹ ∫ y, K x y * q₁ n y ∂ν`, yielding unconditional `L²(ν ⊗ ν)` convergence
`∑ ω n (q₁ n ⊗ q₂ n - q₂ n ⊗ q₁ n) = K`, exact Hilbert–Schmidt energy `∫ K² = 2 ∑ ω n²`,
and the finite-rank criterion `FiniteDimensional ℝ (range T) ↔ N ≠ ⊤`. -/
theorem exists_skewSymmetricKernel_spectralPairs {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    [SigmaFinite ν] {K : Ω → Ω → ℝ} (hK : MemLp (uncurry K) 2 (ν.prod ν))
    (hSkew : ∀ᵐ z : Ω × Ω ∂(ν.prod ν), K z.2 z.1 = -K z.1 z.2) :
    let hreg := isRegularKernelLp_two_of_memLp hK
    let T := regularKernelCLM K 2 hreg
    ∃ (N : ℕ∞) (ω : ℕ → ℝ) (q₁ q₂ : ℕ → Ω → ℝ)
      (hq₁ : ∀ n, MemLp (q₁ n) 2 ν) (hq₂ : ∀ n, MemLp (q₂ n) 2 ν),
      (∀ n, 0 ≤ ω n) ∧ Antitone ω ∧ Tendsto ω atTop (𝓝 0) ∧
      (∀ n : ℕ, 0 < ω n ↔ (n : ℕ∞) < N) ∧ Summable (fun n ↦ ω n ^ 2) ∧
      (∀ n : ℕ, (N : ℕ∞) ≤ n → q₁ n = 0 ∧ q₂ n = 0) ∧
      Orthonormal ℝ (Sum.elim (fun i : {n : ℕ // (n : ℕ∞) < N} ↦ (hq₁ i.1).toLp (q₁ i.1))
        (fun i : {n : ℕ // (n : ℕ∞) < N} ↦ (hq₂ i.1).toLp (q₂ i.1))) ∧
      (∀ (n : ℕ) (x : Ω), (n : ℕ∞) < N →
        q₁ n x = (ω n)⁻¹ * ∫ y, K x y * q₂ n y ∂ν ∧
        q₂ n x = -((ω n)⁻¹ * ∫ y, K x y * q₁ n y ∂ν)) ∧
      (∀ n, T ((hq₁ n).toLp (q₁ n)) = -(ω n) • (hq₂ n).toLp (q₂ n) ∧
        T ((hq₂ n).toLp (q₂ n)) = (ω n) • (hq₁ n).toLp (q₁ n)) ∧
      (∀ u : Lp ℝ 2 ν, HasSum (fun n ↦ ω n • (⟪(hq₂ n).toLp (q₂ n), u⟫_ℝ • (hq₁ n).toLp (q₁ n) -
        ⟪(hq₁ n).toLp (q₁ n), u⟫_ℝ • (hq₂ n).toLp (q₂ n))) (T u)) ∧
      HasSum (fun n ↦ (memLp_skewPairKernel (ω n) (hq₁ n) (hq₂ n)).toLp
        (uncurry (skewPairKernel (ω n) (q₁ n) (q₂ n)))) (hK.toLp (uncurry K)) ∧
      (∫ z : Ω × Ω, uncurry K z ^ 2 ∂(ν.prod ν) = 2 * ∑' n, ω n ^ 2) ∧
      (FiniteDimensional ℝ (LinearMap.range (T : Lp ℝ 2 ν →ₗ[ℝ] Lp ℝ 2 ν)) ↔ N ≠ ⊤) := by
  classical
  dsimp only
  let hreg := isRegularKernelLp_two_of_memLp hK
  let T := regularKernelCLM K 2 hreg
  have hTc : IsCompactOperator T := isCompactOperator_regularKernelCLM_two hK hreg
  have hTadj : T.adjoint = -T :=
    adjoint_regularKernelCLM_two_ae hK hreg (by simpa only [star_trivial] using hSkew)
  obtain ⟨N, ω, Q₁, Q₂, hω0, hanti, htend, hpos_iff, hQ_zero, horth, hTQ, hrank, happly, _, hfin⟩ :=
    ContinuousLinearMap.exists_antitone_pairs_of_adjoint_eq_neg hTc hTadj
  obtain ⟨_, b, -⟩ := exists_hilbertBasis ℝ (Lp ℝ 2 ν)
  have h0 := (ContinuousLinearMap.exists_evenRankTrunc_bestApprox_of_pairs hTc hω0 hanti hpos_iff
    hQ_zero horth hTQ happly 0).2.2.2.2.1 b
  simp only [Finset.range_zero, Finset.sum_empty, sub_zero, zero_add] at h0
  have hT_energy_eq : T.hilbertSchmidtEnergy b = ‖hK.toLp (uncurry K)‖ₑ ^ 2 :=
    hilbertSchmidtEnergy_regularKernelCLM_two hK hreg b
  have hT_energy_lt : T.hilbertSchmidtEnergy b < ⊤ := by
    rw [hT_energy_eq]; exact ENNReal.pow_lt_top eNorm_lt_top
  have hsum_ω : Summable fun n ↦ ω n ^ 2 := by
    rw [h0.1, lt_top_iff_ne_top, ENNReal.tsum_mul_left] at hT_energy_lt
    have hne : (∑' n, ENNReal.ofReal (ω n ^ 2)) ≠ ⊤ := fun htop ↦ hT_energy_lt (by simp [htop])
    simp_rw [ENNReal.ofReal_eq_coe_nnreal (sq_nonneg _)] at hne
    have hs := ENNReal.tsum_coe_ne_top_iff_summable_coe.mp hne
    simpa [Real.coe_toNNReal _ (sq_nonneg _)] using hs
  let q₁ : ℕ → Ω → ℝ := fun n x ↦
    if (n : ℕ∞) < N then (ω n)⁻¹ * ∫ y, K x y * Q₂ n y ∂ν else 0
  let q₂ : ℕ → Ω → ℝ := fun n x ↦
    if (n : ℕ∞) < N then -((ω n)⁻¹ * ∫ y, K x y * Q₁ n y ∂ν) else 0
  have hq₁_ae (n : ℕ) : q₁ n =ᵐ[ν] Q₁ n := by
    by_cases hn : (n : ℕ∞) < N
    · have hωpos : 0 < ω n := (hpos_iff n).mpr hn
      filter_upwards [coeFn_regularKernelCLM hreg (Q₂ n), Lp.coeFn_smul (ω n) (Q₁ n)] with x hx hs
      have heq : (T (Q₂ n)) x = (ω n • Q₁ n) x := by rw [(hTQ n).2]
      change (regularKernelCLM K 2 hreg (Q₂ n)) x = _ at heq
      dsimp only [q₁]
      split_ifs
      rw [← hx, heq, hs, Pi.smul_apply, smul_eq_mul]
      field_simp [hωpos.ne']
    · have hQ1 : Q₁ n = 0 := (hQ_zero n (not_lt.mp hn)).1
      filter_upwards [Lp.coeFn_zero ℝ 2 ν] with x hx
      rw [hQ1, hx]
      simp [q₁, hn]
  have hq₂_ae (n : ℕ) : q₂ n =ᵐ[ν] Q₂ n := by
    by_cases hn : (n : ℕ∞) < N
    · have hωpos : 0 < ω n := (hpos_iff n).mpr hn
      filter_upwards [coeFn_regularKernelCLM hreg (Q₁ n),
        Lp.coeFn_smul (-(ω n)) (Q₂ n)] with x hx hs
      have heq : (T (Q₁ n)) x = ((-(ω n)) • Q₂ n) x := by rw [(hTQ n).1]
      change (regularKernelCLM K 2 hreg (Q₁ n)) x = _ at heq
      dsimp only [q₂]
      split_ifs
      rw [← hx, heq, hs, Pi.smul_apply, smul_eq_mul]
      field_simp [hωpos.ne']
    · have hQ2 : Q₂ n = 0 := (hQ_zero n (not_lt.mp hn)).2
      filter_upwards [Lp.coeFn_zero ℝ 2 ν] with x hx
      rw [hQ2, hx]
      simp [q₂, hn]
  have hq₁ (n : ℕ) : MemLp (q₁ n) 2 ν := (Lp.memLp (Q₁ n)).ae_eq (hq₁_ae n).symm
  have hq₂ (n : ℕ) : MemLp (q₂ n) 2 ν := (Lp.memLp (Q₂ n)).ae_eq (hq₂_ae n).symm
  have hto1 (n : ℕ) : (hq₁ n).toLp (q₁ n) = Q₁ n :=
    Lp.ext ((hq₁ n).coeFn_toLp.trans (hq₁_ae n))
  have hto2 (n : ℕ) : (hq₂ n).toLp (q₂ n) = Q₂ n :=
    Lp.ext ((hq₂ n).coeFn_toLp.trans (hq₂_ae n))
  let P : ℕ → Lp ℝ 2 (ν.prod ν) := fun n ↦
    (memLp_skewPairKernel (ω n) (hq₁ n) (hq₂ n)).toLp
      (uncurry (skewPairKernel (ω n) (q₁ n) (q₂ n)))
  have hP_eq (n : ℕ) : P n = ω n • (Lp.prodMul (Q₁ n) (Q₂ n) - Lp.prodMul (Q₂ n) (Q₁ n)) := by
    refine Lp.ext ?_
    filter_upwards [(memLp_skewPairKernel (ω n) (hq₁ n) (hq₂ n)).coeFn_toLp,
      Lp.coeFn_smul (ω n) (Lp.prodMul (Q₁ n) (Q₂ n) - Lp.prodMul (Q₂ n) (Q₁ n)),
      Lp.coeFn_sub (Lp.prodMul (Q₁ n) (Q₂ n)) (Lp.prodMul (Q₂ n) (Q₁ n)),
      Lp.coeFn_prodMul (Q₁ n) (Q₂ n), Lp.coeFn_prodMul (Q₂ n) (Q₁ n),
      Measure.quasiMeasurePreserving_fst.ae (hq₁_ae n),
      Measure.quasiMeasurePreserving_snd.ae (hq₂_ae n),
      Measure.quasiMeasurePreserving_fst.ae (hq₂_ae n),
      Measure.quasiMeasurePreserving_snd.ae (hq₁_ae n)]
      with z hP hsm hsub hp12 hp21 hx1 hy2 hx2 hy1
    rw [hP, hsm, Pi.smul_apply, smul_eq_mul, hsub, Pi.sub_apply, hp12, hp21]
    simp only [uncurry, skewPairKernel_apply]
    rw [hx1, hy2, hx2, hy1]
  have hP_orth : Pairwise fun m n ↦ ⟪P m, P n⟫_ℝ = 0 := by
    intro m n hne
    by_cases hm : (m : ℕ∞) < N; swap
    · have hωm : ω m = 0 := le_antisymm (not_lt.mp (fun h ↦ hm ((hpos_iff m).mp h))) (hω0 m)
      simp [hP_eq m, hωm]
    by_cases hn : (n : ℕ∞) < N; swap
    · have hωn : ω n = 0 := le_antisymm (not_lt.mp (fun h ↦ hn ((hpos_iff n).mp h))) (hω0 n)
      simp [hP_eq n, hωn]
    have hor := orthonormal_iff_ite.mp horth
    have h11 : ⟪Q₁ m, Q₁ n⟫_ℝ = 0 := by
      simpa [Subtype.ext_iff, hne] using hor (.inl ⟨m, hm⟩) (.inl ⟨n, hn⟩)
    have h12 : ⟪Q₁ m, Q₂ n⟫_ℝ = 0 := by
      simpa using hor (.inl ⟨m, hm⟩) (.inr ⟨n, hn⟩)
    have h21 : ⟪Q₂ m, Q₁ n⟫_ℝ = 0 := by
      simpa using hor (.inr ⟨m, hm⟩) (.inl ⟨n, hn⟩)
    have h22 : ⟪Q₂ m, Q₂ n⟫_ℝ = 0 := by
      simpa [Subtype.ext_iff, hne] using hor (.inr ⟨m, hm⟩) (.inr ⟨n, hn⟩)
    rw [hP_eq m, hP_eq n, inner_smul_left, inner_smul_right, inner_sub_left, inner_sub_right,
      inner_sub_right, Lp.inner_prodMul, Lp.inner_prodMul, Lp.inner_prodMul, Lp.inner_prodMul,
      h11, h12, h21, h22]
    ring
  have hP_norm_sq (n : ℕ) : ‖P n‖ ^ 2 = 2 * ω n ^ 2 := by
    by_cases hn : (n : ℕ∞) < N; swap
    · have hωn : ω n = 0 := le_antisymm (not_lt.mp (fun h ↦ hn ((hpos_iff n).mp h))) (hω0 n)
      simp [hP_eq n, hωn]
    have hor := orthonormal_iff_ite.mp horth
    have h11 : ⟪Q₁ n, Q₁ n⟫_ℝ = 1 := by simpa using hor (.inl ⟨n, hn⟩) (.inl ⟨n, hn⟩)
    have h22 : ⟪Q₂ n, Q₂ n⟫_ℝ = 1 := by simpa using hor (.inr ⟨n, hn⟩) (.inr ⟨n, hn⟩)
    have h12 : ⟪Q₁ n, Q₂ n⟫_ℝ = 0 := by simpa using hor (.inl ⟨n, hn⟩) (.inr ⟨n, hn⟩)
    have h21 : ⟪Q₂ n, Q₁ n⟫_ℝ = 0 := by simpa using hor (.inr ⟨n, hn⟩) (.inl ⟨n, hn⟩)
    rw [← real_inner_self_eq_norm_sq, hP_eq n, inner_smul_left, inner_smul_right, inner_sub_left,
      inner_sub_right, inner_sub_right, Lp.inner_prodMul, Lp.inner_prodMul, Lp.inner_prodMul,
      Lp.inner_prodMul, h11, h22, h12, h21]
    simp [sq]; ring
  have hP_sum : Summable P := summable_of_pairwise_inner_eq_zero hP_orth (by
    simpa [hP_norm_sq] using hsum_ω.mul_left 2)
  obtain ⟨K_lim, hK_lim⟩ := hP_sum
  have hK_eq : K_lim = hK.toLp (uncurry K) := by
    have hz : ∀ u v : Lp ℝ 2 ν, ⟪Lp.prodMul v u, hK.toLp (uncurry K) - K_lim⟫_ℝ = 0 := by
      intro u v
      have hterm (n : ℕ) :
          ⟪v, (ω n • (rankOne ℝ (Q₁ n) (Q₂ n) - rankOne ℝ (Q₂ n) (Q₁ n))) u⟫_ℝ =
            ⟪Lp.prodMul v u, P n⟫_ℝ := by
        rw [smul_apply, sub_apply, rankOne_apply, rankOne_apply, inner_smul_right, inner_sub_right,
          inner_smul_right, inner_smul_right, hP_eq n, inner_smul_right, inner_sub_right,
          Lp.inner_prodMul, Lp.inner_prodMul, real_inner_comm (Q₂ n) u, real_inner_comm (Q₁ n) u]
        ring
      have hL : Tendsto (fun r ↦ ∑ n ∈ Finset.range r, ⟪Lp.prodMul v u, P n⟫_ℝ) atTop
          (𝓝 ⟪Lp.prodMul v u, hK.toLp (uncurry K)⟫_ℝ) := by
        simp_rw [← hterm, ← inner_sum, ← sum_apply]
        have hTu := ((ContinuousLinearMap.apply ℝ (Lp ℝ 2 ν) u).hasSum hrank).tendsto_sum_nat
        have hlin : Tendsto (fun r ↦ ⟪v, ∑ n ∈ Finset.range r,
            (ω n • (rankOne ℝ (Q₁ n) (Q₂ n) - rankOne ℝ (Q₂ n) (Q₁ n))) u⟫_ℝ)
            atTop (𝓝 ⟪v, T u⟫_ℝ) := by
          simpa [Function.comp_def] using ((innerSL ℝ v).continuous.tendsto _).comp hTu
        dsimp only [T] at hlin
        rw [inner_regularKernelCLM_two_eq_prodMul hK u v] at hlin
        simpa [sum_apply] using hlin
      have hR : Tendsto (fun r ↦ ∑ n ∈ Finset.range r, ⟪Lp.prodMul v u, P n⟫_ℝ) atTop
          (𝓝 ⟪Lp.prodMul v u, K_lim⟫_ℝ) := by
        have hlim := ((innerSL ℝ (Lp.prodMul v u)).continuous.tendsto K_lim).comp
          hK_lim.tendsto_sum_nat
        simpa [Function.comp_def, inner_sum] using hlim
      have heq := tendsto_nhds_unique hL hR
      rw [inner_sub_right, heq, sub_self]
    have hbot := HilbertBasis.orthogonal_span_range_prodMul_eq_bot b b
    have hmem : hK.toLp (uncurry K) - K_lim ∈
        (Submodule.span ℝ (Set.range (fun ij : _ × _ ↦ Lp.prodMul (b ij.1) (b ij.2))))ᗮ := by
      rw [Submodule.mem_orthogonal]
      intro w hw
      refine Submodule.span_induction (fun _ ⟨ij, hij⟩ ↦ ?_) (by simp)
        (fun _ _ _ _ ha hb ↦ by rw [inner_add_left, ha, hb, add_zero])
        (fun r _ _ ha ↦ by rw [inner_smul_left, ha, mul_zero]) hw
      rw [← hij]
      exact hz (b ij.2) (b ij.1)
    rw [hbot] at hmem
    exact (sub_eq_zero.mp (by simpa using hmem)).symm
  have hHasSumK : HasSum P (hK.toLp (uncurry K)) := hK_eq ▸ hK_lim
  have hL2_sq : ∫ z : Ω × Ω, uncurry K z ^ 2 ∂(ν.prod ν) = 2 * ∑' n, ω n ^ 2 := by
    have h1 := hilbertSchmidtNorm_sq_regularKernelCLM_two hK hreg
    have h2 : T.hilbertSchmidtNorm ^ 2 = 2 * ∑' n, ω n ^ 2 := by
      rw [T.sq_hilbertSchmidtNorm b, h0.1, ENNReal.tsum_mul_left,
        ← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) hsum_ω,
        ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by positivity),
        ENNReal.toReal_ofReal (by positivity)]
    simpa [Real.norm_eq_abs, sq_abs] using h1.symm.trans h2
  have horth_out : Orthonormal ℝ
      (Sum.elim (fun i : {n : ℕ // (n : ℕ∞) < N} ↦ (hq₁ i.1).toLp (q₁ i.1))
        (fun i : {n : ℕ // (n : ℕ∞) < N} ↦ (hq₂ i.1).toLp (q₂ i.1))) := by
    have heq : Sum.elim (fun i : {n : ℕ // (n : ℕ∞) < N} ↦ (hq₁ i.1).toLp (q₁ i.1))
        (fun i : {n : ℕ // (n : ℕ∞) < N} ↦ (hq₂ i.1).toLp (q₂ i.1)) =
        Sum.elim (fun i : {n : ℕ // (n : ℕ∞) < N} ↦ Q₁ i.1)
          (fun i : {n : ℕ // (n : ℕ∞) < N} ↦ Q₂ i.1) := by
      ext (i | i) <;> simp [hto1, hto2]
    rw [heq]
    exact horth
  refine ⟨N, ω, q₁, q₂, hq₁, hq₂, hω0, hanti, htend, hpos_iff, hsum_ω,
    fun n hn ↦ ⟨funext fun x ↦ by simp [q₁, not_lt.mpr hn],
      funext fun x ↦ by simp [q₂, not_lt.mpr hn]⟩,
    horth_out, fun n x hn ↦ ?_, fun n ↦ ?_, fun u ↦ ?_, hHasSumK, hL2_sq, hfin⟩
  · refine ⟨?_, ?_⟩
    · dsimp only [q₁]
      split_ifs
      congr 1
      exact integral_congr_ae ((hq₂_ae n).symm.mono fun y hy ↦ by dsimp only; rw [hy])
    · dsimp only [q₂]
      split_ifs
      congr 2
      exact integral_congr_ae ((hq₁_ae n).symm.mono fun y hy ↦ by dsimp only; rw [hy])
  · simpa [hto1, hto2] using hTQ n
  · simpa [hto1, hto2] using happly u

/-- **Exact `L²` residual and best even-rank approximation from spectral pairs**: given any
spectral two-plane data `(N, ω, q₁, q₂)` for a skew-symmetric kernel `K ∈ L²(ν ⊗ ν)`, the
`r`-plane truncated kernel `K_r x y := ∑ n ∈ range r, skewPairKernel (ω n) (q₁ n) (q₂ n) x y`
is pointwise skew-symmetric, lies in `L²(ν ⊗ ν)`, has operator rank `≤ 2 * r`, attains exact
residual `∫ (K - K_r)² = 2 * ∑' k, ω (r + k)²`, minimizes `∫ (K - R)²` over all `L²(ν ⊗ ν)`
kernels `R` of operator rank `≤ 2 * r`, and in particular minimizes `∫ (K - S)²` over all finite
separable kernels `S x y = ∑ i : Fin m, a i x * b i y` with `m ≤ 2 * r` and `a i, b i ∈ L²(ν)`. -/
theorem l2_sq_sub_evenRankTrunc_of_pairs {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    [SigmaFinite ν] {K : Ω → Ω → ℝ} (hK : MemLp (uncurry K) 2 (ν.prod ν))
    {N : ℕ∞} {ω : ℕ → ℝ} (hω0 : ∀ n, 0 ≤ ω n) (hanti : Antitone ω)
    (hpos_iff : ∀ n : ℕ, 0 < ω n ↔ (n : ℕ∞) < N)
    {q₁ q₂ : ℕ → Ω → ℝ} (hq₁ : ∀ n, MemLp (q₁ n) 2 ν) (hq₂ : ∀ n, MemLp (q₂ n) 2 ν)
    (hzero : ∀ n : ℕ, (N : ℕ∞) ≤ n → q₁ n = 0 ∧ q₂ n = 0)
    (horth : Orthonormal ℝ (Sum.elim (fun i : {n : ℕ // (n : ℕ∞) < N} ↦ (hq₁ i.1).toLp (q₁ i.1))
      (fun i : {n : ℕ // (n : ℕ∞) < N} ↦ (hq₂ i.1).toLp (q₂ i.1))))
    (hTq : ∀ n,
      regularKernelCLM K 2 (isRegularKernelLp_two_of_memLp hK) ((hq₁ n).toLp (q₁ n)) =
        -(ω n) • (hq₂ n).toLp (q₂ n) ∧
      regularKernelCLM K 2 (isRegularKernelLp_two_of_memLp hK) ((hq₂ n).toLp (q₂ n)) =
        (ω n) • (hq₁ n).toLp (q₁ n))
    (happly : ∀ u : Lp ℝ 2 ν, HasSum (fun n ↦ ω n • (⟪(hq₂ n).toLp (q₂ n), u⟫_ℝ •
        (hq₁ n).toLp (q₁ n) - ⟪(hq₁ n).toLp (q₁ n), u⟫_ℝ • (hq₂ n).toLp (q₂ n)))
      (regularKernelCLM K 2 (isRegularKernelLp_two_of_memLp hK) u))
    (hsum : Summable fun n ↦ ω n ^ 2) (r : ℕ) :
    let K_r : Ω → Ω → ℝ := fun x y ↦ ∑ n ∈ Finset.range r, skewPairKernel (ω n) (q₁ n) (q₂ n) x y
    (∀ x y, K_r y x = -K_r x y) ∧
    ∃ hK_r : MemLp (uncurry K_r) 2 (ν.prod ν),
      (regularKernelCLM K_r 2 (isRegularKernelLp_two_of_memLp hK_r)).rank ≤ (2 * r : ℕ) ∧
      ∫ z : Ω × Ω, (uncurry K z - uncurry K_r z) ^ 2 ∂(ν.prod ν) = 2 * ∑' k, ω (r + k) ^ 2 ∧
      IsLeast ((fun R : Ω → Ω → ℝ ↦ ∫ z : Ω × Ω, (uncurry K z - uncurry R z) ^ 2 ∂(ν.prod ν)) ''
        {R | ∃ hR : MemLp (uncurry R) 2 (ν.prod ν),
          (regularKernelCLM R 2 (isRegularKernelLp_two_of_memLp hR)).rank ≤ (2 * r : ℕ)})
        (∫ z : Ω × Ω, (uncurry K z - uncurry K_r z) ^ 2 ∂(ν.prod ν)) ∧
      (∀ (m : ℕ) (_hm : m ≤ 2 * r) (a b : Fin m → Ω → ℝ),
        (∀ i, MemLp (a i) 2 ν) → (∀ i, MemLp (b i) 2 ν) →
        ∫ z : Ω × Ω, (uncurry K z - uncurry K_r z) ^ 2 ∂(ν.prod ν) ≤
          ∫ z : Ω × Ω, (uncurry K z - ∑ i : Fin m, a i z.1 * b i z.2) ^ 2 ∂(ν.prod ν)) := by
  intro K_r
  let Q₁ : ℕ → Lp ℝ 2 ν := fun n ↦ (hq₁ n).toLp (q₁ n)
  let Q₂ : ℕ → Lp ℝ 2 ν := fun n ↦ (hq₂ n).toLp (q₂ n)
  let hreg := isRegularKernelLp_two_of_memLp hK
  let T := regularKernelCLM K 2 hreg
  have hTc : IsCompactOperator T := isCompactOperator_regularKernelCLM_two hK hreg
  have hQ_zero (n : ℕ) (hn : (N : ℕ∞) ≤ n) : Q₁ n = 0 ∧ Q₂ n = 0 := by
    obtain ⟨h1, h2⟩ := hzero n hn
    refine ⟨Lp.ext ?_, Lp.ext ?_⟩
    · filter_upwards [(hq₁ n).coeFn_toLp, Lp.coeFn_zero ℝ 2 ν] with x hx hz
      rw [hx, hz, h1]
    · filter_upwards [(hq₂ n).coeFn_toLp, Lp.coeFn_zero ℝ 2 ν] with x hx hz
      rw [hx, hz, h2]
  have hskew : ∀ x y, K_r y x = -K_r x y := fun x y ↦ by
    simp only [K_r, skewPairKernel_apply, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun n _ ↦ by ring
  have hKr_mem : MemLp (uncurry K_r) 2 (ν.prod ν) :=
    memLp_finset_sum_uncurry (Finset.range r) fun n _ ↦ memLp_skewPairKernel (ω n) (hq₁ n) (hq₂ n)
  let T_r := ∑ n ∈ Finset.range r, ω n • (rankOne ℝ (Q₁ n) (Q₂ n) - rankOne ℝ (Q₂ n) (Q₁ n))
  have hTr_eq : regularKernelCLM K_r 2 (isRegularKernelLp_two_of_memLp hKr_mem) = T_r := by
    rw [regularKernelCLM_two_sum (Finset.range r)
      (fun n _ ↦ memLp_skewPairKernel _ (hq₁ n) (hq₂ n))]
    dsimp only [T_r]
    rw [← Finset.sum_attach (Finset.range r)
      (fun n ↦ ω n • (rankOne ℝ (Q₁ n) (Q₂ n) - rankOne ℝ (Q₂ n) (Q₁ n)))]
    exact Finset.sum_congr rfl fun n _ ↦
      regularKernelCLM_skewPairKernel (ω n.1) (hq₁ n.1) (hq₂ n.1)
  have hbest :=
    ContinuousLinearMap.exists_evenRankTrunc_bestApprox_of_pairs.{_, 0} hTc hω0 hanti
      hpos_iff hQ_zero horth hTq happly r
  obtain ⟨_, hTr_rank, _, _, _, hhs⟩ := hbest
  obtain ⟨hhs_tail, hhs_least⟩ := hhs hsum
  have hdiff_hs (R : Ω → Ω → ℝ) (hR : MemLp (uncurry R) 2 (ν.prod ν)) :
      (T - regularKernelCLM R 2 (isRegularKernelLp_two_of_memLp hR)).hilbertSchmidtNorm ^ 2 =
        ∫ z : Ω × Ω, (uncurry K z - uncurry R z) ^ 2 ∂(ν.prod ν) := by
    rw [← regularKernelCLM_two_sub hK hR,
      hilbertSchmidtNorm_sq_regularKernelCLM_two (hK.sub hR)]
    simp [uncurry, Real.norm_eq_abs, sq_abs]
  have herr : ∫ z : Ω × Ω, (uncurry K z - uncurry K_r z) ^ 2 ∂(ν.prod ν) =
      2 * ∑' k, ω (r + k) ^ 2 := by
    rw [← hdiff_hs K_r hKr_mem, hTr_eq, hhs_tail]
  have hleast : IsLeast
      ((fun R : Ω → Ω → ℝ ↦ ∫ z : Ω × Ω, (uncurry K z - uncurry R z) ^ 2 ∂(ν.prod ν)) ''
        {R | ∃ hR : MemLp (uncurry R) 2 (ν.prod ν),
          (regularKernelCLM R 2 (isRegularKernelLp_two_of_memLp hR)).rank ≤ (2 * r : ℕ)})
      (∫ z : Ω × Ω, (uncurry K z - uncurry K_r z) ^ 2 ∂(ν.prod ν)) := by
    refine ⟨⟨K_r, ⟨hKr_mem, hTr_eq ▸ hTr_rank⟩, rfl⟩, ?_⟩
    rintro _ ⟨R, ⟨hR, hR_rank⟩, rfl⟩
    dsimp only
    rw [← hdiff_hs K_r hKr_mem, ← hdiff_hs R hR, hTr_eq]
    have hle := hhs_least.2 ⟨regularKernelCLM R 2 (isRegularKernelLp_two_of_memLp hR), hR_rank, rfl⟩
    dsimp only at hle
    exact pow_le_pow_left₀ (ContinuousLinearMap.hilbertSchmidtNorm_nonneg _) hle 2
  refine ⟨hskew, hKr_mem, hTr_eq ▸ hTr_rank, herr, hleast, fun m hm a b ha hb ↦ ?_⟩
  let S : Ω → Ω → ℝ := fun x y ↦ ∑ i : Fin m, a i x * b i y
  have hS_mem : MemLp (uncurry S) 2 (ν.prod ν) :=
    memLp_finset_sum_uncurry Finset.univ fun i _ ↦ (ha i).mul_prod (hb i)
  have hS_op : regularKernelCLM S 2 (isRegularKernelLp_two_of_memLp hS_mem) =
      ∑ i : Fin m, rankOne ℝ ((ha i).toLp (a i)) ((hb i).toLp (b i)) := by
    rw [regularKernelCLM_two_sum Finset.univ (fun i _ ↦ (ha i).mul_prod (hb i)),
      ← Finset.sum_attach Finset.univ (fun i ↦ rankOne ℝ ((ha i).toLp (a i)) ((hb i).toLp (b i)))]
    exact Finset.sum_congr rfl fun i _ ↦ regularKernelCLM_two_mul (ha i.1) (hb i.1)
  have hS_rank : (regularKernelCLM S 2 (isRegularKernelLp_two_of_memLp hS_mem)).rank ≤
      (2 * r : ℕ) := by
    rw [hS_op]
    have hle : ((∑ i : Fin m, rankOne ℝ ((ha i).toLp (a i)) ((hb i).toLp (b i)) :
        Lp ℝ 2 ν →L[ℝ] Lp ℝ 2 ν) : Lp ℝ 2 ν →ₗ[ℝ] Lp ℝ 2 ν).rank ≤ (m : ℕ) := by
      have hcard : ∀ (t : Finset (Fin m)),
          ((∑ i ∈ t, rankOne ℝ ((ha i).toLp (a i)) ((hb i).toLp (b i)) :
            Lp ℝ 2 ν →L[ℝ] Lp ℝ 2 ν) : Lp ℝ 2 ν →ₗ[ℝ] Lp ℝ 2 ν).rank ≤ (t.card : ℕ) := by
        intro t
        induction t using Finset.induction_on with
        | empty => simp
        | @insert x t hx ih =>
          rw [Finset.sum_insert hx, ContinuousLinearMap.toLinearMap_add,
            Finset.card_insert_of_notMem hx, Nat.cast_add, Nat.cast_one,
            add_comm (t.card : Cardinal)]
          exact (LinearMap.rank_add_le _ _).trans (add_le_add (rank_rankOne_le_one_real _ _) ih)
      simpa using hcard Finset.univ
    exact hle.trans (Nat.cast_le.mpr hm)
  simpa [S, uncurry] using hleast.2 ⟨S, ⟨hS_mem, hS_rank⟩, rfl⟩

/-- **Global best rank-at-most-`2r` `L²` approximation for skew-symmetric kernels**:
every skew-symmetric kernel `K ∈ L²(ν ⊗ ν)` on a `σ`-finite measure space admits a rank-`≤ 2r`
skew-symmetric truncation `K_r` minimizing `∫ (K - R)² d(ν ⊗ ν)` over all `L²` kernels of
operator rank `≤ 2r` and all `m`-term separable kernels with `m ≤ 2r`. -/
theorem exists_evenRankTrunc_l2_bestApprox_of_skewSymmetric {Ω : Type*} [MeasurableSpace Ω]
    {ν : Measure Ω} [SigmaFinite ν] {K : Ω → Ω → ℝ} (hK : MemLp (uncurry K) 2 (ν.prod ν))
    (hSkew : ∀ᵐ z : Ω × Ω ∂(ν.prod ν), K z.2 z.1 = -K z.1 z.2) (r : ℕ) :
    ∃ (K_r : Ω → Ω → ℝ) (hK_r : MemLp (uncurry K_r) 2 (ν.prod ν)),
      (∀ x y, K_r y x = -K_r x y) ∧
      (regularKernelCLM K_r 2 (isRegularKernelLp_two_of_memLp hK_r)).rank ≤ (2 * r : ℕ) ∧
      IsLeast ((fun R : Ω → Ω → ℝ ↦ ∫ z : Ω × Ω, (uncurry K z - uncurry R z) ^ 2 ∂(ν.prod ν)) ''
        {R | ∃ hR : MemLp (uncurry R) 2 (ν.prod ν),
          (regularKernelCLM R 2 (isRegularKernelLp_two_of_memLp hR)).rank ≤ (2 * r : ℕ)})
        (∫ z : Ω × Ω, (uncurry K z - uncurry K_r z) ^ 2 ∂(ν.prod ν)) ∧
      (∀ (m : ℕ) (_hm : m ≤ 2 * r) (a b : Fin m → Ω → ℝ),
        (∀ i, MemLp (a i) 2 ν) → (∀ i, MemLp (b i) 2 ν) →
        ∫ z : Ω × Ω, (uncurry K z - uncurry K_r z) ^ 2 ∂(ν.prod ν) ≤
          ∫ z : Ω × Ω, (uncurry K z - ∑ i : Fin m, a i z.1 * b i z.2) ^ 2 ∂(ν.prod ν)) := by
  obtain ⟨N, ω, q₁, q₂, hq₁, hq₂, hω0, hanti, _, hpos_iff, hsum_ω, hzero, horth, _, hTq, happly,
    _, _, _⟩ := exists_skewSymmetricKernel_spectralPairs hK hSkew
  obtain ⟨hskew_r, hKr_mem, hrank_r, _, hleast_r, hsep_r⟩ := l2_sq_sub_evenRankTrunc_of_pairs
    hK hω0 hanti hpos_iff hq₁ hq₂ hzero horth hTq happly hsum_ω r
  exact ⟨_, hKr_mem, hskew_r, hrank_r, hleast_r, hsep_r⟩

end SkewPairKernels

/-! ### 3. Bessel Row Continuity and Support-to-Everywhere Uniqueness -/

section BesselAndContinuity

/-- **Bessel row continuity bound**: for an orthonormal `L²(ν)` pair `(u₁, u₂)` and `ω > 0`,
the canonical spectral pair projections
`ϕ₁ x := ω⁻¹ * ∫ y, K x y * u₂ y ∂ν` and `ϕ₂ x := -(ω⁻¹ * ∫ y, K x y * u₁ y ∂ν)` satisfy
`ω * ((ϕ₁ x - ϕ₁ x')^2 + (ϕ₂ x - ϕ₂ x')^2) ≤ ω⁻¹ * ∫ y, (K x y - K x' y)^2 ∂ν`
whenever both rows `K x` and `K x'` lie in `L²(ν)`. -/
theorem skewSymmetricKernel_row_bessel_bound {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    {K : Ω → Ω → ℝ} {ω : ℝ} (hω : 0 < ω) {u₁ u₂ : Ω → ℝ}
    (hu₁ : MemLp u₁ 2 ν) (hu₂ : MemLp u₂ 2 ν)
    (horth : ⟪hu₁.toLp u₁, hu₁.toLp u₁⟫_ℝ = 1 ∧ ⟪hu₂.toLp u₂, hu₂.toLp u₂⟫_ℝ = 1 ∧
      ⟪hu₁.toLp u₁, hu₂.toLp u₂⟫_ℝ = 0)
    {x x' : Ω} (hKx : MemLp (K x) 2 ν) (hKx' : MemLp (K x') 2 ν) :
    let ϕ₁ : Ω → ℝ := fun z ↦ ω⁻¹ * ∫ y, K z y * u₂ y ∂ν
    let ϕ₂ : Ω → ℝ := fun z ↦ -(ω⁻¹ * ∫ y, K z y * u₁ y ∂ν)
    ω * ((ϕ₁ x - ϕ₁ x') ^ 2 + (ϕ₂ x - ϕ₂ x') ^ 2) ≤ ω⁻¹ * ∫ y, (K x y - K x' y) ^ 2 ∂ν := by
  intro ϕ₁ ϕ₂
  let U₁ := hu₁.toLp u₁
  let U₂ := hu₂.toLp u₂
  let D := (hKx.sub hKx').toLp (K x - K x')
  have hU₁ : ⟪U₁, D⟫_ℝ = ∫ y, (K x y - K x' y) * u₁ y ∂ν := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hu₁.coeFn_toLp, (hKx.sub hKx').coeFn_toLp] with y h1 h2
    simp only [RCLike.inner_apply, conj_trivial]
    dsimp only [U₁, D]
    rw [h1, h2, Pi.sub_apply]
  have hU₂ : ⟪U₂, D⟫_ℝ = ∫ y, (K x y - K x' y) * u₂ y ∂ν := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hu₂.coeFn_toLp, (hKx.sub hKx').coeFn_toLp] with y h1 h2
    simp only [RCLike.inner_apply, conj_trivial]
    dsimp only [U₂, D]
    rw [h1, h2, Pi.sub_apply]
  have hi₁ (z : Ω) (hKz : MemLp (K z) 2 ν) : Integrable (fun y ↦ K z y * u₁ y) ν :=
    hKz.integrable_mul hu₁
  have hi₂ (z : Ω) (hKz : MemLp (K z) 2 ν) : Integrable (fun y ↦ K z y * u₂ y) ν :=
    hKz.integrable_mul hu₂
  have hdiff₁ : ϕ₁ x - ϕ₁ x' = ω⁻¹ * ⟪U₂, D⟫_ℝ := by
    dsimp only [ϕ₁]
    rw [← mul_sub, ← integral_sub (hi₂ x hKx) (hi₂ x' hKx'), hU₂]
    congr 2; ext y; ring
  have hdiff₂ : ϕ₂ x - ϕ₂ x' = -(ω⁻¹ * ⟪U₁, D⟫_ℝ) := by
    dsimp only [ϕ₂]
    rw [neg_sub_neg, ← mul_sub, ← neg_sub (∫ y, K x y * u₁ y ∂ν),
      ← integral_sub (hi₁ x hKx) (hi₁ x' hKx'), hU₁, mul_neg]
    congr 3; ext y; ring
  have hbessel : ⟪U₁, D⟫_ℝ ^ 2 + ⟪U₂, D⟫_ℝ ^ 2 ≤ ‖D‖ ^ 2 := by
    have hnn : 0 ≤ ‖D - ⟪U₁, D⟫_ℝ • U₁ - ⟪U₂, D⟫_ℝ • U₂‖ ^ 2 := sq_nonneg _
    have h1 : ⟪D, U₁⟫_ℝ = ⟪U₁, D⟫_ℝ := real_inner_comm _ _
    have h2 : ⟪D, U₂⟫_ℝ = ⟪U₂, D⟫_ℝ := real_inner_comm _ _
    have h12 : ⟪U₂, U₁⟫_ℝ = 0 := by rw [real_inner_comm, horth.2.2]
    have hU11 : ⟪U₁, U₁⟫_ℝ = 1 := horth.1
    have hU22 : ⟪U₂, U₂⟫_ℝ = 1 := horth.2.1
    have hU12 : ⟪U₁, U₂⟫_ℝ = 0 := horth.2.2
    rw [← real_inner_self_eq_norm_sq] at hnn
    simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
      starRingEnd_apply, star_trivial, h1, h2, h12, hU11, hU22, hU12] at hnn
    rw [real_inner_self_eq_norm_sq] at hnn
    linarith
  have hD_norm : ‖D‖ ^ 2 = ∫ y, (K x y - K x' y) ^ 2 ∂ν := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae ((hKx.sub hKx').coeFn_toLp.mono fun y hy ↦ ?_)
    simp only [RCLike.inner_apply, conj_trivial]
    dsimp only [D]
    rw [hy, Pi.sub_apply]
    exact (sq _).symm
  rw [hdiff₁, hdiff₂, ← hD_norm]
  calc ω * ((ω⁻¹ * ⟪U₂, D⟫_ℝ) ^ 2 + (-(ω⁻¹ * ⟪U₁, D⟫_ℝ)) ^ 2)
      = ω⁻¹ * (⟪U₁, D⟫_ℝ ^ 2 + ⟪U₂, D⟫_ℝ ^ 2) := by
        field_simp [hω.ne']
        ring
    _ ≤ ω⁻¹ * ‖D‖ ^ 2 := mul_le_mul_of_nonneg_left hbessel (inv_nonneg.mpr hω.le)

/-- **Continuous a.e.-to-everywhere uniqueness on a self-supported set**: if `f` and `g` are
continuous on `S`, satisfy `f =ᵐ[μ.restrict S] g`, and `S ⊆ (μ.restrict S).support`, then
`f x = g x` for every `x ∈ S`. -/
theorem eqOn_of_continuousOn_of_ae_eq_restrict {X E : Type*} [TopologicalSpace X]
    [TopologicalSpace E] [T2Space E] [MeasurableSpace X] [OpensMeasurableSpace X]
    {μ : Measure X} {S : Set X} {f g : X → E} (hf : ContinuousOn f S)
    (hg : ContinuousOn g S) (hae : f =ᵐ[μ.restrict S] g)
    (hS : S ⊆ (μ.restrict S).support) : Set.EqOn f g S := by
  intro x hx
  by_contra hne
  obtain ⟨U, V, hUo, hVo, hfU, hgV, hdisj⟩ := t2_separation hne
  have hU_mem : f ⁻¹' U ∈ 𝓝[S] x := hf.continuousWithinAt hx (hUo.mem_nhds hfU)
  have hV_mem : g ⁻¹' V ∈ 𝓝[S] x := hg.continuousWithinAt hx (hVo.mem_nhds hgV)
  obtain ⟨W, hW_nhds, hW_sub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp
    (Filter.inter_mem hU_mem hV_mem)
  obtain ⟨W₀, hW₀_sub, hW₀_open, hxW₀⟩ := mem_nhds_iff.mp hW_nhds
  have hpos : 0 < (μ.restrict S) W₀ :=
    (Measure.mem_support_iff_forall x).mp (hS hx) W₀ (hW₀_open.mem_nhds hxW₀)
  rw [Measure.restrict_apply hW₀_open.measurableSet] at hpos
  have hzero : μ ({y | f y ≠ g y} ∩ S) = 0 :=
    Measure.measure_inter_eq_zero_of_restrict (ae_iff.mp hae)
  have hsub : W₀ ∩ S ⊆ {y | f y ≠ g y} ∩ S := fun y ⟨hyW₀, hyS⟩ ↦ ⟨fun hfg ↦ by
    have hyUV := hW_sub ⟨hW₀_sub hyW₀, hyS⟩
    exact Set.disjoint_left.mp hdisj hyUV.1 (hfg ▸ hyUV.2), hyS⟩
  exact hpos.not_ge ((measure_mono hsub).trans_eq hzero)

/-- **Product support inclusion**: `μ.support ×ˢ ν.support ⊆ (μ.prod ν).support`. -/
theorem prod_support_subset_support_prod {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X} {ν : Measure Y} [SFinite ν] :
    μ.support ×ˢ ν.support ⊆ (μ.prod ν).support := by
  rintro ⟨x, y⟩ ⟨hx, hy⟩
  rw [Measure.mem_support_iff_forall] at hx hy ⊢
  intro U hU
  obtain ⟨A, hA, B, hB, hAB⟩ := mem_nhds_prod_iff.mp hU
  exact lt_of_lt_of_le (ENNReal.mul_pos (hx A hA).ne' (hy B hB).ne')
    ((Measure.prod_prod A B).symm.trans_le (measure_mono hAB))

end BesselAndContinuity

/-! ### 4. Concrete Examples on `(ℝ, volume)` -/

section Witnesses

/-- Skew-symmetric step kernel on `[0, 1]`:
`1_{[0, 1/2)}(x) 1_{[1/2, 1]}(y) - 1_{[1/2, 1]}(x) 1_{[0, 1/2)}(y)`. -/
def unitIccSkewKernel (x y : ℝ) : ℝ :=
  skewPairKernel (1 : ℝ) (Set.Ico (0 : ℝ) (1 / 2) |>.indicator 1)
    (Set.Icc (1 / 2 : ℝ) 1 |>.indicator 1) x y

/-- `L²(volume ⊗ volume)` membership of `MeasureTheory.unitIccSkewKernel`. -/
theorem unitIccSkewKernel_memLp :
    MemLp (uncurry unitIccSkewKernel) 2 (volume.prod volume) :=
  memLp_skewPairKernel (ν := (volume : Measure ℝ)) (1 : ℝ)
    (memLp_indicator_const 2 measurableSet_Ico.nullMeasurableSet (1 : ℝ)
      (.inr (by simp [Real.volume_Ico])))
    (memLp_indicator_const 2 measurableSet_Icc.nullMeasurableSet (1 : ℝ)
      (.inr (by simp [Real.volume_Icc])))

/-- The integral operator `regularKernelCLM unitIccSkewKernel 2` is skew-adjoint on
`L²(ℝ, volume)`. -/
theorem adjoint_regularKernelCLM_unitIccSkewKernel :
    (regularKernelCLM (μ := (volume : Measure ℝ)) unitIccSkewKernel 2
      (isRegularKernelLp_two_of_memLp unitIccSkewKernel_memLp)).adjoint =
    -(regularKernelCLM (μ := (volume : Measure ℝ)) unitIccSkewKernel 2
      (isRegularKernelLp_two_of_memLp unitIccSkewKernel_memLp)) :=
  adjoint_regularKernelCLM_two unitIccSkewKernel_memLp
    (isRegularKernelLp_two_of_memLp unitIccSkewKernel_memLp)
    fun x y ↦ by simp [unitIccSkewKernel, skewPairKernel_apply]; ring

/-- The integral operator `regularKernelCLM unitIccSkewKernel 2` has exact squared
Hilbert–Schmidt norm `1 / 2` (in particular, it is nonzero). -/
theorem hilbertSchmidtNorm_sq_regularKernelCLM_unitIccSkewKernel :
    (regularKernelCLM (μ := (volume : Measure ℝ)) unitIccSkewKernel 2
      (isRegularKernelLp_two_of_memLp unitIccSkewKernel_memLp)).hilbertSchmidtNorm ^ 2 =
    1 / 2 := by
  rw [hilbertSchmidtNorm_sq_regularKernelCLM_two unitIccSkewKernel_memLp]
  let A : Set ℝ := Set.Ico (0 : ℝ) (1 / 2)
  let B : Set ℝ := Set.Icc (1 / 2 : ℝ) 1
  have hsq : (fun z : ℝ × ℝ ↦ ‖uncurry unitIccSkewKernel z‖ ^ 2) =
      fun z : ℝ × ℝ ↦ A.indicator (1 : ℝ → ℝ) z.1 * B.indicator (1 : ℝ → ℝ) z.2 +
        B.indicator (1 : ℝ → ℝ) z.1 * A.indicator (1 : ℝ → ℝ) z.2 := by
    ext ⟨x, y⟩
    simp only [Real.norm_eq_abs, sq_abs, uncurry, unitIccSkewKernel, skewPairKernel_apply, one_mul,
      Set.indicator_apply, Pi.one_apply, Set.mem_Ico, Set.mem_Icc, A, B]
    split_ifs <;> linarith
  have hiA : Integrable (A.indicator (1 : ℝ → ℝ)) volume :=
    (integrable_indicator_iff measurableSet_Ico).mpr
      (integrableOn_const (by simp [Real.volume_Ico]))
  have hiB : Integrable (B.indicator (1 : ℝ → ℝ)) volume :=
    (integrable_indicator_iff measurableSet_Icc).mpr
      (integrableOn_const (by simp [Real.volume_Icc]))
  have hI1 : ∫ z : ℝ × ℝ, A.indicator (1 : ℝ → ℝ) z.1 * B.indicator (1 : ℝ → ℝ) z.2
      ∂(volume.prod volume) = (1 / 2 : ℝ) * (1 / 2 : ℝ) := by
    rw [integral_prod_mul]
    simp only [A, B, integral_indicator measurableSet_Ico, integral_indicator measurableSet_Icc,
      Pi.one_def, setIntegral_const, smul_eq_mul, mul_one, Real.volume_real_Ico,
      Real.volume_real_Icc]
    norm_num
  have hI2 : ∫ z : ℝ × ℝ, B.indicator (1 : ℝ → ℝ) z.1 * A.indicator (1 : ℝ → ℝ) z.2
      ∂(volume.prod volume) = (1 / 2 : ℝ) * (1 / 2 : ℝ) := by
    rw [integral_prod_mul]
    simp only [A, B, integral_indicator measurableSet_Ico, integral_indicator measurableSet_Icc,
      Pi.one_def, setIntegral_const, smul_eq_mul, mul_one, Real.volume_real_Ico,
      Real.volume_real_Icc]
    norm_num
  rw [hsq, integral_add (hiA.mul_prod hiB) (hiB.mul_prod hiA), hI1, hI2]
  norm_num

/-- Negative sharpness witness: the symmetric rank-one operator `1_{[0, 1]} ⊗ 1_{[0, 1]}` is not
skew-adjoint on `L²(ℝ, volume)`. -/
theorem not_adjoint_eq_neg_regularKernelCLM_indicator_unitIcc :
    (regularKernelCLM (μ := (volume : Measure ℝ))
      (fun t s ↦ (Set.Icc (0 : ℝ) 1).indicator (1 : ℝ → ℝ) t *
        (Set.Icc (0 : ℝ) 1).indicator (1 : ℝ → ℝ) s)
      2 (isRegularKernelLp_indicator_unitIcc one_le_two)).adjoint ≠
    -(regularKernelCLM (μ := (volume : Measure ℝ))
      (fun t s ↦ (Set.Icc (0 : ℝ) 1).indicator (1 : ℝ → ℝ) t *
        (Set.Icc (0 : ℝ) 1).indicator (1 : ℝ → ℝ) s)
      2 (isRegularKernelLp_indicator_unitIcc one_le_two)) := by
  intro h
  let T := regularKernelCLM (μ := (volume : Measure ℝ))
    (fun t s ↦ (Set.Icc (0 : ℝ) 1).indicator (1 : ℝ → ℝ) t *
      (Set.Icc (0 : ℝ) 1).indicator (1 : ℝ → ℝ) s)
    2 (isRegularKernelLp_indicator_unitIcc one_le_two)
  let u : Lp ℝ 2 (volume : Measure ℝ) :=
    indicatorConstLp 2 (measurableSet_Icc : MeasurableSet (Set.Icc (0 : ℝ) 1)) (by simp) (1 : ℝ)
  have h1 : ⟪T.adjoint u, u⟫_ℝ = ⟪u, T u⟫_ℝ := ContinuousLinearMap.adjoint_inner_left T u u
  have h2 : ⟪(-T) u, u⟫_ℝ = -⟪T u, u⟫_ℝ := by simp
  have hzero : ⟪T u, u⟫_ℝ = 0 := by
    have hEq := congrArg (fun A : Lp ℝ 2 (volume : Measure ℝ) →L[ℝ] Lp ℝ 2 (volume : Measure ℝ) ↦
      ⟪A u, u⟫_ℝ) h
    change ⟪T.adjoint u, u⟫_ℝ = ⟪(-T) u, u⟫_ℝ at hEq
    rw [h1, h2] at hEq
    have hcomm : ⟪u, T u⟫_ℝ = ⟪T u, u⟫_ℝ := real_inner_comm _ _
    linarith
  have hpos : ⟪T u, u⟫_ℝ = 1 := by
    have hTu : T u = u := by
      rw [regularKernelCLM_eq_iff]
      filter_upwards [indicatorConstLp_coeFn (p := 2) (μ := (volume : Measure ℝ))
        (hs := measurableSet_Icc) (hμs := by simp) (c := (1 : ℝ))] with t ht
      rw [ht]
      by_cases hmem : t ∈ Set.Icc (0 : ℝ) 1
      · rw [Set.indicator_of_mem hmem, Pi.one_apply]
        have hint : (fun s : ℝ ↦
            ((1 : ℝ) * (Set.Icc (0 : ℝ) 1).indicator (1 : ℝ → ℝ) s) * u s) =ᵐ[volume]
            (Set.Icc (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ)) := by
          filter_upwards [indicatorConstLp_coeFn (p := 2) (μ := (volume : Measure ℝ))
            (hs := measurableSet_Icc) (hμs := by simp) (c := (1 : ℝ))] with s hs
          rw [hs]
          by_cases hs' : s ∈ Set.Icc (0 : ℝ) 1 <;> simp [hs']
        rw [integral_congr_ae hint, integral_indicator measurableSet_Icc, setIntegral_const,
          smul_eq_mul, mul_one, Real.volume_real_Icc]
        simp [hmem]
      · simp [hmem]
    rw [hTu, real_inner_self_eq_norm_sq,
      norm_indicatorConstLp (by norm_num : (2 : ℝ≥0∞) ≠ 0) ENNReal.ofNat_ne_top]
    simp [Real.volume_real_Icc]
  linarith

end Witnesses

end MeasureTheory
