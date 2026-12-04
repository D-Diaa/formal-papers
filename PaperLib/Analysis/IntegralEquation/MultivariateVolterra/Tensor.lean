/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.IntegralEquation.MultivariateVolterra.Asymptotics
public import PaperLib.Analysis.IntegralEquation.MultivariateVolterra.Basic
public import TauCeti.Analysis.InnerProductSpace.L2.Pi

import PaperLib.Analysis.IntegralEquation.HilbertSchmidtNorm
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.HilbertSchmidt
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Schmidt

/-!
# Multivariate Tensor-Product Volterra Operator on $L^2((0, 1]^d)$ and Spectral Theory

This module constructs the $d$-dimensional tensor-product Volterra integration operator
`MeasureTheory.multiVolterraCLM` on $L^2((0, 1]^d, dx; \mathbb{R})$ (`unitCubeMeasure d`)
as the Hilbert--Schmidt integral operator with product kernel
$K_d(x, t) = \prod_{i=0}^{d-1} \mathbf{1}_{t_i \le x_i}$ (`multiVolterraKernelFun d`),
proves compactness, computes its exact Hilbert--Schmidt norm $\|V_d\|_{\mathrm{HS}} = 2^{-d/2}$
and operator norm $\|V_d\|_{\mathrm{op}} = (2/\pi)^d$, establishes the tensor-product
half-range cosine/sine Hilbert bases `multiCosHalfShiftBasis d` and `multiSinHalfShiftBasis d`
and Fubini factorization on elementary tensors, derives the unconditional norm-convergent
singular-value decomposition
$V_d f = \sum_{k \in \mathbb{N}^d} \sigma_{d, k} \langle e_{d, k}, f \rangle u_{d, k}$,
identifies the ordered singular values $s_n(V_d)$ with the decreasing rearrangement of
`halfShiftSingular d`, and transfers the hyperbolic divisor-counting asymptotics, unit
polynomial ill-posedness degree, and $\ell^2$-tail weak-tractability bounds to
`multiVolterraCLM d`.

## Main declarations

- `MeasureTheory.unitCubeMeasure`, `MeasureTheory.unitCubeMeasure_def`,
  `MeasureTheory.unitCubeMeasure_real_univ`: product Lebesgue measure on $(0, 1]^d$ and unit
  total mass.
- `MeasureTheory.multiVolterraKernelFun`, `MeasureTheory.multiVolterraKernelFun_def`,
  `MeasureTheory.multiVolterraKernelFun_apply`, `MeasureTheory.multiVolterraKernelFun_zero`,
  `MeasureTheory.multiVolterraKernelFun_nonneg`, `MeasureTheory.multiVolterraKernelFun_le_one`,
  `MeasureTheory.memLp_multiVolterraKernelFun`, `MeasureTheory.multiVolterraKernel`,
  `MeasureTheory.multiVolterraKernel_def`, `MeasureTheory.coeFn_multiVolterraKernel`: product
  Volterra kernel $K_d(x, t)$ and its $L^2((0, 1]^d \times (0, 1]^d)$ class.
- `MeasureTheory.multiVolterraCLM`, `MeasureTheory.multiVolterraCLM_def`,
  `MeasureTheory.coeFn_multiVolterraCLM`, `MeasureTheory.coeFn_adjoint_multiVolterraCLM`,
  `MeasureTheory.isCompactOperator_multiVolterraCLM`, `MeasureTheory.multiVolterraCLM_zero`,
  `MeasureTheory.hilbertSchmidtNorm_multiVolterraCLM`: bundled multivariate Volterra operator,
  almost-everywhere forward and adjoint integral actions, compactness, $d = 0$ identity law, and
  exact Hilbert--Schmidt norm $\sqrt{(1/2)^d}$.
- `MeasureTheory.multiCosHalfShiftBasis`, `MeasureTheory.multiSinHalfShiftBasis`,
  `MeasureTheory.multiCosHalfShiftBasis_apply`, `MeasureTheory.multiSinHalfShiftBasis_apply`,
  `MeasureTheory.coeFn_multiCosHalfShiftBasis`, `MeasureTheory.coeFn_multiSinHalfShiftBasis`,
  `MeasureTheory.multiVolterraCLM_L2piMul`, `MeasureTheory.adjoint_multiVolterraCLM_L2piMul`,
  `MeasureTheory.multiVolterraCLM_multiCosHalfShiftBasis`,
  `MeasureTheory.adjoint_multiVolterraCLM_multiSinHalfShiftBasis`,
  `MeasureTheory.adjoint_comp_multiVolterraCLM_multiCosHalfShiftBasis`,
  `MeasureTheory.hasSum_multiVolterraCLM`: tensor Hilbert bases, Fubini factorization on
  elementary tensors, singular-system diagonalization, and unconditional SVD expansion.
- `MeasureTheory.multiVolterraCLM_injective`,
  `MeasureTheory.not_finiteDimensional_lp_unitCubeMeasure`,
  `MeasureTheory.multiVolterraCLM_singularValue`,
  `MeasureTheory.forall_singularValue_pos_multiVolterraCLM`,
  `MeasureTheory.multiVolterraCLM_opNorm`, `MeasureTheory.tsum_singularValue_sq_multiVolterraCLM`,
  `MeasureTheory.multiVolterraCLM_singularValue_isEquivalent`,
  `MeasureTheory.multiVolterraCLM_degree_of_illPosedness`,
  `MeasureTheory.multiVolterraCLM_singularValue_sq_mul_le`,
  `MeasureTheory.multiVolterraCLM_superlevel_le`: injectivity, infinite-dimensionality for
  $d > 0$, decreasing-rearrangement identification, positivity, operator norm $(2/\pi)^d$,
  $\ell^2$-square sum $(1/2)^d$, logarithmic-correction asymptotics, decay degree $1$, and
  non-asymptotic $(5/9)^d$ weak-tractability bounds.
- `MeasureTheory.multiVolterraCLM_two_singularValue_zero`,
  `MeasureTheory.multiVolterraCLM_ne_zero`,
  `MeasureTheory.not_isCompactOperator_id_lp_unitCubeMeasure`: concrete 2D and general-$d$
  positive and negative witnesses on $L^2((0, 1]^d)$.
-/

@[expose] public section

open Filter Set
open scoped Asymptotics ENNReal InnerProductSpace Nat NNReal Real Topology

namespace MeasureTheory

/-! ### 1. Unit-cube measure and multivariate Volterra kernel -/

section Definitions

/-- Product Lebesgue measure on the `d`-dimensional half-open unit cube `(0, 1]^d ⊂ Fin d → ℝ`. -/
noncomputable abbrev unitCubeMeasure (d : ℕ) : Measure (Fin d → ℝ) :=
  Measure.pi (fun _ : Fin d ↦ unitIocMeasure)

/-- Definitional expansion of `MeasureTheory.unitCubeMeasure`. -/
theorem unitCubeMeasure_def (d : ℕ) :
    unitCubeMeasure d = Measure.pi (fun _ : Fin d ↦ unitIocMeasure) :=
  rfl

/-- The total mass of `MeasureTheory.unitCubeMeasure d` is `1`. -/
theorem unitCubeMeasure_real_univ (d : ℕ) : (unitCubeMeasure d).real Set.univ = 1 := by
  rw [unitCubeMeasure_def, Measure.real, Measure.pi_univ, ENNReal.toReal_prod,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have h1 : (unitIocMeasure Set.univ).toReal = 1 := unitIocMeasure_real_univ
  rw [h1, one_pow]

/-- Raw `d`-dimensional tensor-product Volterra kernel `K_d(x, t) = ∏ i, 1_{t i ≤ x i}`. -/
noncomputable def multiVolterraKernelFun (d : ℕ) (p : (Fin d → ℝ) × (Fin d → ℝ)) : ℝ :=
  ∏ i : Fin d, unitVolterraKernelFun (p.1 i, p.2 i)

/-- Function-level definitional equation for `MeasureTheory.multiVolterraKernelFun`. -/
theorem multiVolterraKernelFun_def (d : ℕ) :
    multiVolterraKernelFun d =
      fun p : (Fin d → ℝ) × (Fin d → ℝ) ↦ ∏ i : Fin d, unitVolterraKernelFun (p.1 i, p.2 i) :=
  rfl

/-- Pointwise evaluation equation for `MeasureTheory.multiVolterraKernelFun`. -/
theorem multiVolterraKernelFun_apply (d : ℕ) (p : (Fin d → ℝ) × (Fin d → ℝ)) :
    multiVolterraKernelFun d p = ∏ i : Fin d, unitVolterraKernelFun (p.1 i, p.2 i) :=
  rfl

/-- In dimension `0`, `MeasureTheory.multiVolterraKernelFun 0` is identically `1`. -/
@[simp, grind =]
theorem multiVolterraKernelFun_zero (p : (Fin 0 → ℝ) × (Fin 0 → ℝ)) :
    multiVolterraKernelFun 0 p = 1 := by
  simp [multiVolterraKernelFun_apply]

private theorem unitVolterraKernelFun_nonneg (q : ℝ × ℝ) : 0 ≤ unitVolterraKernelFun q := by
  rw [unitVolterraKernelFun_def]
  split_ifs <;> norm_num

private theorem unitVolterraKernelFun_le_one (q : ℝ × ℝ) : unitVolterraKernelFun q ≤ 1 := by
  rw [unitVolterraKernelFun_def]
  split_ifs <;> norm_num

/-- Nonnegativity of `MeasureTheory.multiVolterraKernelFun`. -/
theorem multiVolterraKernelFun_nonneg (d : ℕ) (p : (Fin d → ℝ) × (Fin d → ℝ)) :
    0 ≤ multiVolterraKernelFun d p := by
  rw [multiVolterraKernelFun_apply]
  exact Finset.prod_nonneg fun i _ ↦ unitVolterraKernelFun_nonneg (p.1 i, p.2 i)

/-- Pointwise upper bound `multiVolterraKernelFun d p ≤ 1`. -/
theorem multiVolterraKernelFun_le_one (d : ℕ) (p : (Fin d → ℝ) × (Fin d → ℝ)) :
    multiVolterraKernelFun d p ≤ 1 := by
  rw [multiVolterraKernelFun_apply]
  exact Finset.prod_le_one₀ (fun i _ ↦ unitVolterraKernelFun_nonneg (p.1 i, p.2 i))
    fun i _ ↦ unitVolterraKernelFun_le_one (p.1 i, p.2 i)

/-- The raw `d`-dimensional Volterra kernel belongs to `L²((0, 1]^d × (0, 1]^d)`. -/
theorem memLp_multiVolterraKernelFun (d : ℕ) :
    MemLp (multiVolterraKernelFun d) 2 ((unitCubeMeasure d).prod (unitCubeMeasure d)) := by
  have h1 : Measurable unitVolterraKernelFun := by
    have heq : unitVolterraKernelFun = fun q : ℝ × ℝ ↦ if q.2 ≤ q.1 then (1 : ℝ) else 0 := by
      ext q; exact unitVolterraKernelFun_def q
    rw [heq]
    exact Measurable.ite (measurableSet_le measurable_snd measurable_fst)
      measurable_const measurable_const
  have hmeas : Measurable (multiVolterraKernelFun d) := by
    rw [multiVolterraKernelFun_def]
    refine Finset.measurable_prod Finset.univ fun i _ ↦ h1.comp ?_
    exact ((measurable_pi_apply i).comp measurable_fst).prodMk
      ((measurable_pi_apply i).comp measurable_snd)
  refine MemLp.of_bound hmeas.aestronglyMeasurable 1 (.of_forall fun p ↦ ?_)
  rw [Real.norm_of_nonneg (multiVolterraKernelFun_nonneg d p)]
  exact multiVolterraKernelFun_le_one d p

/-- Square-integrable `d`-dimensional Volterra kernel in
`Lp ℝ 2 ((unitCubeMeasure d).prod (unitCubeMeasure d))`. -/
noncomputable def multiVolterraKernel (d : ℕ) :
    Lp ℝ 2 ((unitCubeMeasure d).prod (unitCubeMeasure d)) :=
  (memLp_multiVolterraKernelFun d).toLp (multiVolterraKernelFun d)

/-- Definitional expansion of `MeasureTheory.multiVolterraKernel`. -/
theorem multiVolterraKernel_def (d : ℕ) :
    multiVolterraKernel d = (memLp_multiVolterraKernelFun d).toLp (multiVolterraKernelFun d) :=
  rfl

/-- Almost-everywhere representative of `MeasureTheory.multiVolterraKernel`. -/
theorem coeFn_multiVolterraKernel (d : ℕ) :
    ⇑(multiVolterraKernel d) =ᵐ[(unitCubeMeasure d).prod (unitCubeMeasure d)]
      multiVolterraKernelFun d :=
  (memLp_multiVolterraKernelFun d).coeFn_toLp

/-- `d`-dimensional tensor-product Volterra integration operator on `Lp ℝ 2 (unitCubeMeasure d)`
induced by `MeasureTheory.multiVolterraKernel d`. -/
noncomputable def multiVolterraCLM (d : ℕ) :
    Lp ℝ 2 (unitCubeMeasure d) →L[ℝ] Lp ℝ 2 (unitCubeMeasure d) :=
  hilbertSchmidtIntegralCLM (multiVolterraKernel d)

/-- Definitional expansion of `MeasureTheory.multiVolterraCLM`. -/
theorem multiVolterraCLM_def (d : ℕ) :
    multiVolterraCLM d = hilbertSchmidtIntegralCLM (multiVolterraKernel d) :=
  rfl

end Definitions

/-! ### 2. Pointwise action, adjoint, compactness, $d = 0$ identity, and Hilbert--Schmidt norm -/

section ActionCompactAndNorm

/-- Pointwise almost-everywhere action of `MeasureTheory.multiVolterraCLM d`. -/
theorem coeFn_multiVolterraCLM (d : ℕ) (f : Lp ℝ 2 (unitCubeMeasure d)) :
    ⇑(multiVolterraCLM d f) =ᵐ[unitCubeMeasure d]
      fun x ↦ ∫ t, multiVolterraKernelFun d (x, t) * f t ∂unitCubeMeasure d := by
  filter_upwards [coeFn_hilbertSchmidtIntegralCLM (multiVolterraKernel d) f,
    Measure.ae_ae_of_ae_prod (coeFn_multiVolterraKernel d)] with x hx_int hx_k
  rw [multiVolterraCLM_def, hx_int]
  exact integral_congr_ae (hx_k.mono fun t ht ↦ by dsimp only; rw [ht])

/-- Pointwise almost-everywhere action of the Hilbert-space adjoint of
`MeasureTheory.multiVolterraCLM d`. -/
theorem coeFn_adjoint_multiVolterraCLM (d : ℕ) (g : Lp ℝ 2 (unitCubeMeasure d)) :
    ⇑(ContinuousLinearMap.adjoint (multiVolterraCLM d) g) =ᵐ[unitCubeMeasure d]
      fun t ↦ ∫ x, multiVolterraKernelFun d (x, t) * g x ∂unitCubeMeasure d := by
  have hswap : (fun q : (Fin d → ℝ) × (Fin d → ℝ) ↦ multiVolterraKernel d q.swap) =ᵐ[
      (unitCubeMeasure d).prod (unitCubeMeasure d)]
      fun q ↦ multiVolterraKernelFun d q.swap :=
    (Measure.measurePreserving_swap (μ := unitCubeMeasure d)
      (ν := unitCubeMeasure d)).quasiMeasurePreserving.ae_eq_comp (coeFn_multiVolterraKernel d)
  have hadj : ContinuousLinearMap.adjoint (multiVolterraCLM d) =
      hilbertSchmidtIntegralCLM (adjointKernelL2 (multiVolterraKernel d)) := by
    rw [multiVolterraCLM_def, adjoint_hilbertSchmidtIntegralCLM]
  filter_upwards [hadj ▸
      coeFn_hilbertSchmidtIntegralCLM (adjointKernelL2 (multiVolterraKernel d)) g,
    Measure.ae_ae_of_ae_prod (coeFn_adjointKernelL2 (multiVolterraKernel d)),
    Measure.ae_ae_of_ae_prod hswap] with t ht_int ht_adj ht_k
  rw [ht_int]
  refine integral_congr_ae ((ht_adj.and ht_k).mono fun x ⟨hx_adj, hx_k⟩ ↦ ?_)
  have hx_adj' :
      adjointKernelL2 (multiVolterraKernel d) (t, x) = multiVolterraKernel d (x, t) := by
    simpa only [Prod.swap_prod_mk, conj_trivial] using hx_adj
  have hx_k' : multiVolterraKernel d (x, t) = multiVolterraKernelFun d (x, t) := hx_k
  dsimp only
  rw [hx_adj', hx_k']

/-- `MeasureTheory.multiVolterraCLM d` is a compact linear operator on
`Lp ℝ 2 (unitCubeMeasure d)`. -/
theorem isCompactOperator_multiVolterraCLM (d : ℕ) :
    IsCompactOperator (multiVolterraCLM d) := by
  rw [multiVolterraCLM_def]
  exact isCompactOperator_hilbertSchmidtIntegralCLM (multiVolterraKernel d)

/-- In dimension `0`, `MeasureTheory.multiVolterraCLM 0` is the identity operator. -/
theorem multiVolterraCLM_zero :
    multiVolterraCLM 0 = ContinuousLinearMap.id ℝ (Lp ℝ 2 (unitCubeMeasure 0)) := by
  ext1 f
  refine Lp.ext ?_
  filter_upwards [coeFn_multiVolterraCLM 0 f] with x hx
  have hconst : (fun t : Fin 0 → ℝ ↦ multiVolterraKernelFun 0 (x, t) * f t) = fun _ ↦ f x := by
    ext t
    rw [multiVolterraKernelFun_zero, one_mul, Subsingleton.elim t x]
  rw [hx, ContinuousLinearMap.id_apply, hconst, integral_const, unitCubeMeasure_real_univ,
    one_smul]

private theorem norm_sq_eq_integral_sq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {K : Lp ℝ 2 μ} {k : α → ℝ} (hK : ⇑K =ᵐ[μ] k) :
    ‖K‖ ^ 2 = ∫ p, k p ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae (hK.mono fun p hp ↦ ?_)
  dsimp only
  rw [RCLike.inner_apply, conj_trivial, hp, sq]

/-- Exact Hilbert--Schmidt norm of `MeasureTheory.multiVolterraCLM d`:
`(multiVolterraCLM d).hilbertSchmidtNorm = √((1 / 2 : ℝ) ^ d)`. -/
theorem hilbertSchmidtNorm_multiVolterraCLM (d : ℕ) :
    (multiVolterraCLM d).hilbertSchmidtNorm = Real.sqrt ((1 / 2 : ℝ) ^ d) := by
  have : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨ENNReal.ofNat_ne_top⟩
  have h1 : ∫ p : ℝ × ℝ, unitVolterraKernelFun p ^ 2 ∂(unitIocMeasure.prod unitIocMeasure) =
      1 / 2 := by
    rw [← norm_sq_eq_integral_sq coeFn_unitVolterraKernel]
    have hnorm : ‖unitVolterraKernel‖ = Real.sqrt (1 / 2) := by
      rw [← hilbertSchmidtNorm_hilbertSchmidtIntegralCLM_eq unitVolterraKernel,
        ← unitVolterraCLM_def, hilbertSchmidtNorm_unitVolterraCLM]
    rw [hnorm, Real.sq_sqrt (by norm_num)]
  have hmp := measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin d)
    (fun _ ↦ unitIocMeasure) (fun _ ↦ unitIocMeasure)
  have hd_sq : ‖multiVolterraKernel d‖ ^ 2 = (1 / 2 : ℝ) ^ d := by
    rw [norm_sq_eq_integral_sq (coeFn_multiVolterraKernel d), unitCubeMeasure_def,
      ← hmp.integral_comp']
    have heq : (fun q : Fin d → ℝ × ℝ ↦
        multiVolterraKernelFun d (MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin d) q) ^ 2) =
        fun q ↦ ∏ i : Fin d, unitVolterraKernelFun (q i) ^ 2 := by
      ext q
      rw [multiVolterraKernelFun_apply, Finset.prod_pow]
      rfl
    rw [heq, integral_fintype_prod_eq_pow (fun p : ℝ × ℝ ↦ unitVolterraKernelFun p ^ 2),
      Fintype.card_fin, h1]
  rw [multiVolterraCLM_def, hilbertSchmidtNorm_hilbertSchmidtIntegralCLM_eq,
    ← Real.sqrt_sq (norm_nonneg (multiVolterraKernel d)), hd_sq]

end ActionCompactAndNorm

/-! ### 3. Tensor Hilbert bases, Fubini factorization, and SVD expansion -/

section TensorSVD

/-- Tensor-product half-range shifted cosine Hilbert basis of `Lp ℝ 2 (unitCubeMeasure d)`. -/
noncomputable def multiCosHalfShiftBasis (d : ℕ) :
    HilbertBasis (Fin d → ℕ) ℝ (Lp ℝ 2 (unitCubeMeasure d)) :=
  TauCeti.piHilbertBasis (fun _ : Fin d ↦ MeasureTheory.cosHalfShiftBasis zero_lt_one)

/-- Tensor-product half-range shifted sine Hilbert basis of `Lp ℝ 2 (unitCubeMeasure d)`. -/
noncomputable def multiSinHalfShiftBasis (d : ℕ) :
    HilbertBasis (Fin d → ℕ) ℝ (Lp ℝ 2 (unitCubeMeasure d)) :=
  TauCeti.piHilbertBasis (fun _ : Fin d ↦ MeasureTheory.sinHalfShiftBasis zero_lt_one)

/-- The `k`-th vector of `MeasureTheory.multiCosHalfShiftBasis d` is the tensor product of
1D half-range shifted cosine vectors. -/
@[simp, grind =]
theorem multiCosHalfShiftBasis_apply (d : ℕ) (k : Fin d → ℕ) :
    multiCosHalfShiftBasis d k =
      TauCeti.L2piMul fun i ↦ MeasureTheory.cosHalfShiftLp zero_lt_one (k i) := by
  rw [multiCosHalfShiftBasis, TauCeti.piHilbertBasis_apply]
  simp_rw [MeasureTheory.cosHalfShiftBasis_apply]

/-- The `k`-th vector of `MeasureTheory.multiSinHalfShiftBasis d` is the tensor product of
1D half-range shifted sine vectors. -/
@[simp, grind =]
theorem multiSinHalfShiftBasis_apply (d : ℕ) (k : Fin d → ℕ) :
    multiSinHalfShiftBasis d k =
      TauCeti.L2piMul fun i ↦ MeasureTheory.sinHalfShiftLp zero_lt_one (k i) := by
  rw [multiSinHalfShiftBasis, TauCeti.piHilbertBasis_apply]
  simp_rw [MeasureTheory.sinHalfShiftBasis_apply]

private theorem coeFn_l2piMul_sqrt_two {d : ℕ} {f : Fin d → Lp ℝ 2 unitIocMeasure}
    {g : Fin d → ℝ → ℝ}
    (hf : ∀ i, ⇑(f i) =ᵐ[unitIocMeasure] fun t ↦ Real.sqrt (2 / (1 - 0)) * g i t) :
    ⇑(TauCeti.L2piMul f) =ᵐ[unitCubeMeasure d]
      fun x ↦ ∏ i : Fin d, Real.sqrt 2 * g i (x i) := by
  have hcoord : ∀ᵐ x ∂unitCubeMeasure d, ∀ i : Fin d,
      f i (x i) = Real.sqrt 2 * g i (x i) := by
    rw [ae_all_iff]
    intro i
    have h1 : ∀ᵐ t ∂unitIocMeasure, f i t = Real.sqrt 2 * g i t := by
      filter_upwards [hf i] with t ht
      simpa [sub_zero, div_one] using ht
    exact (Measure.quasiMeasurePreserving_eval
      (fun _ : Fin d ↦ unitIocMeasure) i).tendsto_ae.eventually h1
  filter_upwards [TauCeti.coeFn_L2piMul f, hcoord] with x hx hxi
  rw [hx]
  exact Finset.prod_congr rfl fun i _ ↦ hxi i

/-- Almost-everywhere representative of `MeasureTheory.multiCosHalfShiftBasis d k`. -/
theorem coeFn_multiCosHalfShiftBasis (d : ℕ) (k : Fin d → ℕ) :
    ⇑(multiCosHalfShiftBasis d k) =ᵐ[unitCubeMeasure d]
      fun x ↦ ∏ i : Fin d, Real.sqrt 2 * MeasureTheory.cosHalfShift 0 1 (k i) (x i) := by
  rw [multiCosHalfShiftBasis_apply]
  exact coeFn_l2piMul_sqrt_two fun i ↦ MeasureTheory.coeFn_cosHalfShiftLp zero_lt_one (k i)

/-- Almost-everywhere representative of `MeasureTheory.multiSinHalfShiftBasis d k`. -/
theorem coeFn_multiSinHalfShiftBasis (d : ℕ) (k : Fin d → ℕ) :
    ⇑(multiSinHalfShiftBasis d k) =ᵐ[unitCubeMeasure d]
      fun x ↦ ∏ i : Fin d, Real.sqrt 2 * MeasureTheory.sinHalfShift 0 1 (k i) (x i) := by
  rw [multiSinHalfShiftBasis_apply]
  exact coeFn_l2piMul_sqrt_two fun i ↦ MeasureTheory.coeFn_sinHalfShiftLp zero_lt_one (k i)

private theorem l2piMul_eq_of_ae_integral_prod {d : ℕ}
    {T : Lp ℝ 2 (unitCubeMeasure d)} (k : ℝ × ℝ → ℝ)
    (F G : Fin d → Lp ℝ 2 unitIocMeasure)
    (hT : ⇑T =ᵐ[unitCubeMeasure d]
      fun x ↦ ∫ t, (∏ i : Fin d, k (x i, t i)) * (TauCeti.L2piMul F) t ∂unitCubeMeasure d)
    (hk : ∀ i : Fin d,
      ⇑(G i) =ᵐ[unitIocMeasure] fun s ↦ ∫ r, k (s, r) * F i r ∂unitIocMeasure) :
    T = TauCeti.L2piMul G := by
  refine Lp.ext ?_
  have hcoord : ∀ᵐ x ∂unitCubeMeasure d, ∀ i : Fin d,
      G i (x i) = ∫ r, k (x i, r) * F i r ∂unitIocMeasure := by
    rw [ae_all_iff]
    exact fun i ↦ (Measure.quasiMeasurePreserving_eval
      (fun _ : Fin d ↦ unitIocMeasure) i).tendsto_ae.eventually (hk i)
  filter_upwards [hT, TauCeti.coeFn_L2piMul G, hcoord] with x hxT hxG hxi
  have hint :
      ∫ t, (∏ i : Fin d, k (x i, t i)) * (TauCeti.L2piMul F) t ∂unitCubeMeasure d =
        ∫ t, ∏ i : Fin d, k (x i, t i) * F i (t i) ∂unitCubeMeasure d := by
    refine integral_congr_ae ?_
    filter_upwards [TauCeti.coeFn_L2piMul F] with t ht
    rw [ht, Finset.prod_mul_distrib]
  rw [hxT, hint, hxG, unitCubeMeasure_def,
    integral_fintype_prod_eq_prod (fun i r ↦ k (x i, r) * F i r)]
  exact Finset.prod_congr rfl fun i _ ↦ (hxi i).symm

private theorem ae_integral_unitVolterraKernelFun_mul (u : Lp ℝ 2 unitIocMeasure) :
    ⇑(unitVolterraCLM u) =ᵐ[unitIocMeasure]
      fun s ↦ ∫ t, unitVolterraKernelFun (s, t) * u t ∂unitIocMeasure := by
  filter_upwards [coeFn_hilbertSchmidtIntegralCLM unitVolterraKernel u,
    Measure.ae_ae_of_ae_prod coeFn_unitVolterraKernel] with s hs_int hs_k
  rw [unitVolterraCLM_def, hs_int]
  exact integral_congr_ae (hs_k.mono fun t ht ↦ by dsimp only; rw [ht])

private theorem ae_integral_unitVolterraKernelFun_swap_mul (v : Lp ℝ 2 unitIocMeasure) :
    ⇑(ContinuousLinearMap.adjoint unitVolterraCLM v) =ᵐ[unitIocMeasure]
      fun t ↦ ∫ s, unitVolterraKernelFun (s, t) * v s ∂unitIocMeasure := by
  have hswap : (fun q : ℝ × ℝ ↦ unitVolterraKernel q.swap) =ᵐ[unitIocMeasure.prod unitIocMeasure]
      fun q : ℝ × ℝ ↦ unitVolterraKernelFun q.swap :=
    (Measure.measurePreserving_swap (μ := unitIocMeasure)
      (ν := unitIocMeasure)).quasiMeasurePreserving.ae_eq_comp coeFn_unitVolterraKernel
  have hadj : ContinuousLinearMap.adjoint unitVolterraCLM =
      hilbertSchmidtIntegralCLM (adjointKernelL2 unitVolterraKernel) := by
    rw [unitVolterraCLM_def, adjoint_hilbertSchmidtIntegralCLM]
  filter_upwards [hadj ▸ coeFn_hilbertSchmidtIntegralCLM (adjointKernelL2 unitVolterraKernel) v,
    Measure.ae_ae_of_ae_prod (coeFn_adjointKernelL2 unitVolterraKernel),
    Measure.ae_ae_of_ae_prod hswap] with t ht_int ht_adj ht_k
  rw [ht_int]
  refine integral_congr_ae ((ht_adj.and ht_k).mono fun s ⟨hs_adj, hs_k⟩ ↦ ?_)
  have hs_adj' : adjointKernelL2 unitVolterraKernel (t, s) = unitVolterraKernel (s, t) := by
    simpa only [Prod.swap_prod_mk, conj_trivial] using hs_adj
  have hs_k' : unitVolterraKernel (s, t) = unitVolterraKernelFun (s, t) := hs_k
  dsimp only
  rw [hs_adj', hs_k']

/-- Fubini factorization of `MeasureTheory.multiVolterraCLM d` on elementary tensors
`TauCeti.L2piMul F`. -/
theorem multiVolterraCLM_L2piMul (d : ℕ) (F : Fin d → Lp ℝ 2 unitIocMeasure) :
    multiVolterraCLM d (TauCeti.L2piMul F) = TauCeti.L2piMul fun i ↦ unitVolterraCLM (F i) := by
  refine l2piMul_eq_of_ae_integral_prod unitVolterraKernelFun F _ ?_
    fun i ↦ ae_integral_unitVolterraKernelFun_mul (F i)
  filter_upwards [coeFn_multiVolterraCLM d (TauCeti.L2piMul F)] with x hx
  simpa only [multiVolterraKernelFun_apply] using hx

/-- Fubini factorization of the adjoint `(multiVolterraCLM d).adjoint` on elementary tensors
`TauCeti.L2piMul G`. -/
theorem adjoint_multiVolterraCLM_L2piMul (d : ℕ) (G : Fin d → Lp ℝ 2 unitIocMeasure) :
    (multiVolterraCLM d).adjoint (TauCeti.L2piMul G) =
      TauCeti.L2piMul fun i ↦ (ContinuousLinearMap.adjoint unitVolterraCLM) (G i) := by
  refine l2piMul_eq_of_ae_integral_prod (fun q : ℝ × ℝ ↦ unitVolterraKernelFun (q.2, q.1)) G _
    ?_ fun i ↦ ae_integral_unitVolterraKernelFun_swap_mul (G i)
  filter_upwards [coeFn_adjoint_multiVolterraCLM d (TauCeti.L2piMul G)] with t ht
  simpa only [multiVolterraKernelFun_apply] using ht

private theorem l2piMul_smul {d : ℕ} (c : Fin d → ℝ) (G : Fin d → Lp ℝ 2 unitIocMeasure) :
    TauCeti.L2piMul (fun i ↦ c i • G i) = (∏ i : Fin d, c i) • TauCeti.L2piMul G := by
  refine Lp.ext ?_
  have hcoord : ∀ᵐ x ∂unitCubeMeasure d, ∀ i : Fin d,
      (c i • G i) (x i) = c i * G i (x i) := by
    rw [ae_all_iff]
    exact fun i ↦ (Measure.quasiMeasurePreserving_eval
      (fun _ : Fin d ↦ unitIocMeasure) i).tendsto_ae.eventually (Lp.coeFn_smul (c i) (G i))
  filter_upwards [TauCeti.coeFn_L2piMul (fun i ↦ c i • G i),
    Lp.coeFn_smul (∏ i : Fin d, c i) (TauCeti.L2piMul G),
    TauCeti.coeFn_L2piMul G, hcoord] with x hx1 hx2 hx3 hxi
  rw [hx1, hx2, Pi.smul_apply, smul_eq_mul, hx3, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ ↦ hxi i

/-- `MeasureTheory.multiVolterraCLM d` maps the `k`-th tensor cosine basis vector to
`halfShiftSingular d k • multiSinHalfShiftBasis d k`. -/
theorem multiVolterraCLM_multiCosHalfShiftBasis (d : ℕ) (k : Fin d → ℕ) :
    multiVolterraCLM d (multiCosHalfShiftBasis d k) =
      halfShiftSingular d k • multiSinHalfShiftBasis d k := by
  rw [multiCosHalfShiftBasis_apply, multiVolterraCLM_L2piMul]
  simp_rw [unitVolterraCLM_cosHalfShiftLp, ← halfShiftAtom_apply, ← halfShiftInv_apply]
  rw [l2piMul_smul, ← halfShiftSingular_eq_prod_halfShiftInv, multiSinHalfShiftBasis_apply]

/-- The adjoint of `MeasureTheory.multiVolterraCLM d` maps the `k`-th tensor sine basis vector to
`halfShiftSingular d k • multiCosHalfShiftBasis d k`. -/
theorem adjoint_multiVolterraCLM_multiSinHalfShiftBasis (d : ℕ) (k : Fin d → ℕ) :
    ContinuousLinearMap.adjoint (multiVolterraCLM d) (multiSinHalfShiftBasis d k) =
      halfShiftSingular d k • multiCosHalfShiftBasis d k := by
  rw [multiSinHalfShiftBasis_apply, adjoint_multiVolterraCLM_L2piMul]
  simp_rw [adjoint_unitVolterraCLM_sinHalfShiftLp, ← halfShiftAtom_apply, ← halfShiftInv_apply]
  rw [l2piMul_smul, ← halfShiftSingular_eq_prod_halfShiftInv, multiCosHalfShiftBasis_apply]

/-- Eigenbasis diagonalization of `(multiVolterraCLM d)† ∘ multiVolterraCLM d` on
`MeasureTheory.multiCosHalfShiftBasis d`. -/
theorem adjoint_comp_multiVolterraCLM_multiCosHalfShiftBasis (d : ℕ) (k : Fin d → ℕ) :
    (ContinuousLinearMap.adjoint (multiVolterraCLM d) ∘L multiVolterraCLM d)
        (multiCosHalfShiftBasis d k) =
      halfShiftSingular d k ^ 2 • multiCosHalfShiftBasis d k := by
  rw [ContinuousLinearMap.comp_apply, multiVolterraCLM_multiCosHalfShiftBasis, map_smul,
    adjoint_multiVolterraCLM_multiSinHalfShiftBasis, smul_smul, sq]

/-- Unconditional norm-convergent SVD expansion of `MeasureTheory.multiVolterraCLM d`:
`multiVolterraCLM d f = ∑' k, (halfShiftSingular d k * ⟪multiCosHalfShiftBasis d k, f⟫_ℝ) •
multiSinHalfShiftBasis d k`. -/
theorem hasSum_multiVolterraCLM (d : ℕ) (f : Lp ℝ 2 (unitCubeMeasure d)) :
    HasSum (fun k : Fin d → ℕ ↦
      (halfShiftSingular d k * ⟪multiCosHalfShiftBasis d k, f⟫_ℝ) • multiSinHalfShiftBasis d k)
      (multiVolterraCLM d f) := by
  simpa only [multiVolterraCLM_multiCosHalfShiftBasis, smul_smul, mul_comm] using
    (multiCosHalfShiftBasis d).hasSum_inner_smul_apply (multiVolterraCLM d) f

end TensorSVD

/-! ### 4. Spectral, singular-value, asymptotic, and weak-tractability theorems -/

section SpectralAndAsymptotics

/-- `MeasureTheory.multiVolterraCLM d` is injective on `Lp ℝ 2 (unitCubeMeasure d)`. -/
theorem multiVolterraCLM_injective (d : ℕ) : Function.Injective (multiVolterraCLM d) := by
  refine (injective_iff_map_eq_zero (multiVolterraCLM d)).2 fun f hf ↦ ?_
  refine (multiCosHalfShiftBasis d).repr.injective (lp.ext (funext fun k ↦ ?_))
  rw [HilbertBasis.repr_apply_apply, map_zero, lp.coeFn_zero, Pi.zero_apply]
  have hk0 : halfShiftSingular d k ≠ 0 := halfShiftSingular_ne_zero d k
  have hinner : halfShiftSingular d k * ⟪multiCosHalfShiftBasis d k, f⟫_ℝ = 0 := by
    calc halfShiftSingular d k * ⟪multiCosHalfShiftBasis d k, f⟫_ℝ
        = ⟪halfShiftSingular d k • multiCosHalfShiftBasis d k, f⟫_ℝ := by
          rw [← real_inner_smul_left]
      _ = ⟪ContinuousLinearMap.adjoint (multiVolterraCLM d)
            (multiSinHalfShiftBasis d k), f⟫_ℝ := by
          rw [adjoint_multiVolterraCLM_multiSinHalfShiftBasis]
      _ = ⟪multiSinHalfShiftBasis d k, multiVolterraCLM d f⟫_ℝ :=
          ContinuousLinearMap.adjoint_inner_left _ _ _
      _ = 0 := by rw [hf, inner_zero_right]
  exact (mul_eq_zero.1 hinner).resolve_left hk0

/-- For `d > 0`, `Lp ℝ 2 (unitCubeMeasure d)` is infinite-dimensional over `ℝ`. -/
theorem not_finiteDimensional_lp_unitCubeMeasure {d : ℕ} (hd : 0 < d) :
    ¬ FiniteDimensional ℝ (Lp ℝ 2 (unitCubeMeasure d)) := by
  intro _
  have : Infinite (Fin d → ℕ) :=
    Infinite.of_injective (fun n : ℕ ↦ fun _ : Fin d ↦ n) fun _ _ h ↦ congrFun h ⟨0, hd⟩
  exact Module.Finite.not_linearIndependent_of_infinite (multiCosHalfShiftBasis d)
    (multiCosHalfShiftBasis d).orthonormal.linearIndependent

/-- Exact singular values (approximation numbers) of `MeasureTheory.multiVolterraCLM d`: for every
`d, n : ℕ`, `((multiVolterraCLM d).singularValue n : ℝ)` equals the `n`-th entry of the decreasing
rearrangement of `halfShiftSingular d`. -/
theorem multiVolterraCLM_singularValue (d n : ℕ) :
    ((multiVolterraCLM d).singularValue n : ℝ) =
      TauCeti.decreasingRearrangement (halfShiftSingular d) n := by
  let b := multiCosHalfShiftBasis d
  have hpair : Pairwise fun k m : Fin d → ℕ ↦
      ⟪multiVolterraCLM d (b k), multiVolterraCLM d (b m)⟫_ℝ = 0 := fun k m hkm ↦ by
    dsimp only [b]
    rw [multiVolterraCLM_multiCosHalfShiftBasis, multiVolterraCLM_multiCosHalfShiftBasis,
      inner_smul_left, inner_smul_right,
      (multiSinHalfShiftBasis d).orthonormal.inner_eq_zero hkm]
    ring
  have hnorm : ∀ k : Fin d → ℕ, ‖multiVolterraCLM d (b k)‖ = halfShiftSingular d k := fun k ↦ by
    dsimp only [b]
    rw [multiVolterraCLM_multiCosHalfShiftBasis, norm_smul,
      (multiSinHalfShiftBasis d).orthonormal.norm_eq_one k, mul_one,
      Real.norm_of_nonneg (halfShiftSingular_nonneg d k)]
  rw [b.singularValue_eq_decreasingRearrangement hpair n]
  simp_rw [hnorm]

/-- For `d > 0`, every singular value of `MeasureTheory.multiVolterraCLM d` is strictly positive. -/
theorem forall_singularValue_pos_multiVolterraCLM {d : ℕ} (hd : 0 < d) (n : ℕ) :
    0 < (multiVolterraCLM d).singularValue n := by
  rw [← NNReal.coe_lt_coe, NNReal.coe_zero, multiVolterraCLM_singularValue d n]
  have hbdd : BddAbove (Set.range (halfShiftSingular d)) :=
    ⟨(2 / π) ^ d, Set.forall_mem_range.mpr (halfShiftSingular_le d)⟩
  let f : Fin (n + 1) → (Fin d → ℕ) := fun m _ ↦ m.1
  have hf_inj : Function.Injective f := fun _ _ hab ↦ by
    ext; exact congrArg (fun g : Fin d → ℕ ↦ g ⟨0, hd⟩) hab
  let s : Finset (Fin d → ℕ) := Finset.univ.image f
  have hs_card : s.card = n + 1 := by rw [Finset.card_image_of_injective _ hf_inj, Finset.card_fin]
  have hs_ne : s.Nonempty := Finset.card_pos.mp (by omega)
  have ha_pos : 0 < s.inf' hs_ne (halfShiftSingular d) :=
    (Finset.lt_inf'_iff hs_ne).mpr fun k _ ↦ halfShiftSingular_pos d k
  exact ha_pos.trans_le (TauCeti.le_decreasingRearrangement hbdd hs_card fun k hk ↦
    Finset.inf'_le _ hk)

/-- Exact operator norm of `MeasureTheory.multiVolterraCLM d`:
`‖multiVolterraCLM d‖ = (2 / π) ^ d`. -/
theorem multiVolterraCLM_opNorm (d : ℕ) : ‖multiVolterraCLM d‖ = (2 / π) ^ d := by
  have h0 : ‖multiVolterraCLM d‖ = ((multiVolterraCLM d).singularValue 0 : ℝ) := by
    rw [ContinuousLinearMap.singularValue_zero, coe_nnNorm]
  rw [h0, multiVolterraCLM_singularValue d 0]
  have hbdd : BddAbove (Set.range (halfShiftSingular d)) :=
    ⟨(2 / π) ^ d, Set.forall_mem_range.mpr (halfShiftSingular_le d)⟩
  refine le_antisymm ?_ ?_
  · exact TauCeti.decreasingRearrangement_le_of_card_le (by positivity) (s := ∅) (by simp)
      fun k _ ↦ halfShiftSingular_le d k
  · refine TauCeti.le_decreasingRearrangement hbdd (s := {fun _ : Fin d ↦ 0}) (by simp) ?_
    intro k hk
    rw [Finset.mem_singleton.mp hk, halfShiftSingular_eq_prod_halfShiftInv]
    have hinv0 : halfShiftInv 0 = 2 / π := by
      rw [halfShiftInv_apply, halfShiftAtom_apply]
      norm_num
      ring
    simp [hinv0, div_pow]

/-- Exact sum of squared singular values of `MeasureTheory.multiVolterraCLM d`:
`∑' n, ((multiVolterraCLM d).singularValue n : ℝ) ^ 2 = (1 / 2 : ℝ) ^ d`. -/
theorem tsum_singularValue_sq_multiVolterraCLM (d : ℕ) :
    ∑' n : ℕ, ((multiVolterraCLM d).singularValue n : ℝ) ^ 2 = (1 / 2 : ℝ) ^ d := by
  rw [← ContinuousLinearMap.sq_hilbertSchmidtNorm_eq_tsum_singularValue_sq,
    hilbertSchmidtNorm_multiVolterraCLM, Real.sq_sqrt (by positivity)]

/-- Logarithmic-correction singular-value asymptotic: for every `d ≥ 1`,
`s_{j - 1}(multiVolterraCLM d) ~ ((d - 1)! * π ^ d)⁻¹ * (Real.log j) ^ (d - 1) / j` as
`j → ∞`. -/
theorem multiVolterraCLM_singularValue_isEquivalent (d : ℕ) (hd : 0 < d) :
    (fun j : ℕ ↦ ((multiVolterraCLM d).singularValue (j - 1) : ℝ)) ~[atTop]
      fun j : ℕ ↦ (((d - 1)! : ℝ) * π ^ d)⁻¹ * (Real.log j) ^ (d - 1) / j := by
  simpa only [multiVolterraCLM_singularValue] using
    decreasingRearrangement_halfShiftSingular_isEquivalent d hd

/-- Exact unit polynomial degree of ill-posedness: for every `d ≥ 1`,
`-Real.log (s_{j - 1}(multiVolterraCLM d)) / Real.log j → 1` as `j → ∞`. -/
theorem multiVolterraCLM_degree_of_illPosedness (d : ℕ) (hd : 0 < d) :
    Tendsto (fun j : ℕ ↦
      -Real.log ((multiVolterraCLM d).singularValue (j - 1) : ℝ) / Real.log j)
      atTop (𝓝 1) := by
  simpa only [multiVolterraCLM_singularValue] using
    decreasingRearrangement_halfShiftSingular_atTop_degree d hd

/-- Non-asymptotic $\ell^2$-tail bound:
`((n : ℝ) + 1) * ((multiVolterraCLM d).singularValue n : ℝ) ^ 2 ≤ (5 / 9 : ℝ) ^ d`. -/
theorem multiVolterraCLM_singularValue_sq_mul_le (d n : ℕ) :
    ((n : ℝ) + 1) * ((multiVolterraCLM d).singularValue n : ℝ) ^ 2 ≤ (5 / 9 : ℝ) ^ d := by
  rw [multiVolterraCLM_singularValue]
  exact decreasingRearrangement_halfShiftSingular_sq_mul_le d n

/-- Weak-tractability superlevel bound: for `0 < ε`,
`ε < (multiVolterraCLM d).singularValue n` implies `n + 1 ≤ (5 / 9) ^ d / ε ^ 2`. -/
theorem multiVolterraCLM_superlevel_le (d n : ℕ) {ε : ℝ} (hε : 0 < ε)
    (h : ε < (multiVolterraCLM d).singularValue n) :
    ((n : ℝ) + 1) ≤ (5 / 9 : ℝ) ^ d / ε ^ 2 := by
  rw [multiVolterraCLM_singularValue] at h
  exact halfShiftSingular_superlevel_le d n hε h

end SpectralAndAsymptotics

/-! ### 5. Concrete nontrivial witnesses on `(0, 1]^d` -/

section Witnesses

/-- Concrete 2D top singular value witness: `((multiVolterraCLM 2).singularValue 0 : ℝ) =
(2 / π) ^ 2`. -/
theorem multiVolterraCLM_two_singularValue_zero :
    ((multiVolterraCLM 2).singularValue 0 : ℝ) = (2 / π) ^ 2 := by
  rw [multiVolterraCLM_singularValue 2 0]
  exact decreasingRearrangement_halfShiftSingular_two_zero

/-- Non-degeneracy witness: `MeasureTheory.multiVolterraCLM d` is nonzero for every `d : ℕ`. -/
theorem multiVolterraCLM_ne_zero (d : ℕ) : multiVolterraCLM d ≠ 0 := by
  intro h0
  have hnorm : (multiVolterraCLM d).hilbertSchmidtNorm = 0 := by
    rw [h0, ContinuousLinearMap.hilbertSchmidtNorm_zero]
  rw [hilbertSchmidtNorm_multiVolterraCLM] at hnorm
  have hpos : 0 < Real.sqrt ((1 / 2 : ℝ) ^ d) := Real.sqrt_pos.mpr (by positivity)
  exact hpos.ne' hnorm

/-- Negative compactness witness: for `d > 0`, the identity operator on
`Lp ℝ 2 (unitCubeMeasure d)` is not compact. -/
theorem not_isCompactOperator_id_lp_unitCubeMeasure {d : ℕ} (hd : 0 < d) :
    ¬ IsCompactOperator (ContinuousLinearMap.id ℝ (Lp ℝ 2 (unitCubeMeasure d))) := fun h ↦
  not_finiteDimensional_lp_unitCubeMeasure hd (FiniteDimensional.of_isCompactOperator_id h)

end Witnesses

end MeasureTheory
