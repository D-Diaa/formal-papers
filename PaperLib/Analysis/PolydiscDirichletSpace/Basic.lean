/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.SeveralComplexVariables.MonomialSeries.CauchyTaylor
public import PaperLib.Analysis.UnconditionalBasisRigidity.PolydiscHardy
public import Mathlib.Analysis.InnerProductSpace.l2Space

import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Topology.Order.Lattice
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc

/-!
# Polydisc Dirichlet-Type Spaces $\mathcal{D}_{\overline{\alpha}}(\mathbb{D}^n)$

This module constructs and develops the multivariate Dirichlet-type reproducing kernel Hilbert
spaces `Complex.PolydiscDirichletSpace α` ($\mathcal{D}_{\overline{\alpha}}(\mathbb{D}^n)$ for
$\overline{\alpha} \in \mathbb{R}^n$) on the open unit polydisc `unitPolydisc n`:

1. **Weights and space structure**: `Complex.polydiscDirichletWeight`,
   `Complex.PolydiscDirichletSpace`, `Complex.IsotropicPolydiscDirichletSpace`, Taylor series
   expansion `Complex.PolydiscDirichletSpace.hasSum_taylorCoeff_mul_prod_pow`, and monomials.
2. **Hilbert space and $\ell^2$ isomorphism**: `Complex.PolydiscDirichletSpace.toLpEquiv`,
   `Complex.PolydiscDirichletSpace.instInnerProductSpace`,
   `Complex.PolydiscDirichletSpace.instCompleteSpace`, and the canonical orthonormal basis
   `Complex.PolydiscDirichletSpace.hilbertBasis`.
3. **Reproducing kernel, evaluation, radial dilation, and $\overline{\alpha}$-monotonicity**:
   `Complex.PolydiscDirichletSpace.reproducingKernel`, `Complex.PolydiscDirichletSpace.evalCLM`,
   `Complex.PolydiscDirichletSpace.taylorCoeffCLM`, `Complex.PolydiscDirichletSpace.radDil`, and
   `Complex.PolydiscDirichletSpace.inclusion`.

## Main declarations

* `Complex.polydiscDirichletWeight`, `Complex.PolydiscDirichletSpace`,
  `Complex.IsotropicPolydiscDirichletSpace`
* `Complex.PolydiscDirichletSpace.toLpEquiv`, `Complex.PolydiscDirichletSpace.instCompleteSpace`,
  `Complex.PolydiscDirichletSpace.hilbertBasis`, `Complex.PolydiscDirichletSpace.reproducingKernel`
* `Complex.PolydiscDirichletSpace.evalCLM`, `Complex.PolydiscDirichletSpace.taylorCoeffCLM`,
  `Complex.PolydiscDirichletSpace.radDil`, `Complex.PolydiscDirichletSpace.inclusion`
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Real ComplexConjugate InnerProductSpace

namespace Complex

/-! ### Section 1: Polydisc Domain Helpers and Dirichlet Weights -/

section DomainAndWeights

/-- The open unit polydisc `unitPolydisc n` coincides with `Metric.ball 0 1` in `Fin n → ℂ`. -/
theorem unitPolydisc_eq_ball (n : ℕ) :
    unitPolydisc n = ball (0 : Fin n → ℂ) 1 := by
  ext z
  rw [mem_unitPolydisc_iff, mem_ball_zero_iff]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · constructor
    · intro _; rw [Subsingleton.elim z 0, norm_zero]; exact zero_lt_one
    · intro _ i; exact Fin.elim0 i
  · have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
    rw [Pi.norm_def, NNReal.coe_lt_one, Finset.sup_lt_iff (zero_lt_one : (0 : ℝ≥0) < 1)]
    refine ⟨fun h i _ ↦ ?_, fun h i ↦ ?_⟩
    · exact by simpa only [← coe_nnNorm, NNReal.coe_lt_one] using h i
    · exact by simpa only [← coe_nnNorm, NNReal.coe_lt_one] using h i (Finset.mem_univ i)

/-- The open unit polydisc `unitPolydisc n` is a complete Reinhardt set in `Fin n → ℂ`. -/
theorem isCompleteReinhardt_unitPolydisc (n : ℕ) :
    IsCompleteReinhardt (unitPolydisc n) := by
  rw [isCompleteReinhardt_iff]
  intro z w hz hw
  rw [mem_unitPolydisc_iff] at hz ⊢
  intro i
  exact (hw i).trans_lt (hz i)

/-- The multivariate Dirichlet-type weight $\prod_{i=1}^n (1 + k_i)^{\alpha_i}$. -/
@[expose] def polydiscDirichletWeight {n : ℕ} (α : Fin n → ℝ) (k : Fin n → ℕ) : ℝ :=
  ∏ i : Fin n, ((k i : ℝ) + 1) ^ (α i)

/-- Definitional expansion of `Complex.polydiscDirichletWeight`. -/
theorem polydiscDirichletWeight_def {n : ℕ} (α : Fin n → ℝ) (k : Fin n → ℕ) :
    polydiscDirichletWeight α k = ∏ i : Fin n, ((k i : ℝ) + 1) ^ (α i) := rfl

/-- `Complex.polydiscDirichletWeight α k` is strictly positive. -/
theorem polydiscDirichletWeight_pos {n : ℕ} (α : Fin n → ℝ) (k : Fin n → ℕ) :
    0 < polydiscDirichletWeight α k :=
  Finset.prod_pos fun i _ ↦ Real.rpow_pos_of_pos (by positivity) (α i)

/-- `Complex.polydiscDirichletWeight α k` is nonnegative. -/
theorem polydiscDirichletWeight_nonneg {n : ℕ} (α : Fin n → ℝ) (k : Fin n → ℕ) :
    0 ≤ polydiscDirichletWeight α k :=
  (polydiscDirichletWeight_pos α k).le

/-- `Complex.polydiscDirichletWeight α k` is nonzero. -/
theorem polydiscDirichletWeight_ne_zero {n : ℕ} (α : Fin n → ℝ) (k : Fin n → ℕ) :
    polydiscDirichletWeight α k ≠ 0 :=
  (polydiscDirichletWeight_pos α k).ne'

/-- At multi-index `0`, `Complex.polydiscDirichletWeight α 0 = 1`. -/
@[simp, grind =]
theorem polydiscDirichletWeight_zero_mode {n : ℕ} (α : Fin n → ℝ) :
    polydiscDirichletWeight α 0 = 1 := by
  simp [polydiscDirichletWeight_def]

/-- At parameter `0`, `Complex.polydiscDirichletWeight 0 k = 1`. -/
@[simp, grind =]
theorem polydiscDirichletWeight_zero {n : ℕ} (k : Fin n → ℕ) :
    polydiscDirichletWeight (0 : Fin n → ℝ) k = 1 := by
  simp [polydiscDirichletWeight_def]

/-- Additivity of `Complex.polydiscDirichletWeight` in `α`. -/
theorem polydiscDirichletWeight_add {n : ℕ} (α β : Fin n → ℝ) (k : Fin n → ℕ) :
    polydiscDirichletWeight (α + β) k =
      polydiscDirichletWeight α k * polydiscDirichletWeight β k := by
  simp only [polydiscDirichletWeight_def, Pi.add_apply, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ ↦ Real.rpow_add (by positivity) (α i) (β i)

/-- Negating `α` inverts `Complex.polydiscDirichletWeight`. -/
theorem polydiscDirichletWeight_neg {n : ℕ} (α : Fin n → ℝ) (k : Fin n → ℕ) :
    polydiscDirichletWeight (-α) k = (polydiscDirichletWeight α k)⁻¹ := by
  simp only [polydiscDirichletWeight_def, Pi.neg_apply, ← Finset.prod_inv_distrib]
  exact Finset.prod_congr rfl fun i _ ↦ Real.rpow_neg (by positivity) (α i)

/-- Monotonicity of `Complex.polydiscDirichletWeight` in `α`. -/
theorem polydiscDirichletWeight_mono {n : ℕ} {α β : Fin n → ℝ} (h : ∀ i, α i ≤ β i)
    (k : Fin n → ℕ) :
    polydiscDirichletWeight α k ≤ polydiscDirichletWeight β k := by
  refine Finset.prod_le_prod₀ (fun i _ ↦ Real.rpow_nonneg (by positivity) _) fun i _ ↦ ?_
  exact Real.rpow_le_rpow_of_exponent_le (by linarith [Nat.cast_nonneg (α := ℝ) (k i)]) (h i)

/-- Splitting `Complex.polydiscDirichletWeight` in dimension `n + 1`. -/
theorem polydiscDirichletWeight_succ {n : ℕ} (α : Fin (n + 1) → ℝ) (k : Fin (n + 1) → ℕ) :
    polydiscDirichletWeight α k =
      ((k 0 : ℝ) + 1) ^ (α 0) * polydiscDirichletWeight (Fin.tail α) (Fin.tail k) := by
  simpa only [polydiscDirichletWeight_def, Fin.tail] using
    Fin.prod_univ_succ fun i : Fin (n + 1) ↦ ((k i : ℝ) + 1) ^ (α i)

end DomainAndWeights

/-! ### Section 2: Definition and Basic API of `PolydiscDirichletSpace` -/

/-- The multivariate Dirichlet-type Hilbert space $\mathcal{D}_{\overline{\alpha}}(\mathbb{D}^n)$
for parameter $\overline{\alpha} : \mathrm{Fin}\,n \to \mathbb{R}$, consisting of holomorphic
functions on `unitPolydisc n` (normalized to `0` outside) whose origin Taylor coefficients
satisfy $\sum_{k \in \mathbb{N}^n} \prod_{i=1}^n (1+k_i)^{\alpha_i} |c_k|^2 < \infty$. -/
structure PolydiscDirichletSpace {n : ℕ} (α : Fin n → ℝ) where
  /-- The underlying function `(Fin n → ℂ) → ℂ`, normalized to vanish outside `unitPolydisc n`. -/
  toFun : (Fin n → ℂ) → ℂ
  /-- Holomorphicity on `unitPolydisc n`. -/
  differentiableOn' : DifferentiableOn ℂ toFun (unitPolydisc n)
  /-- Weighted $\ell^2$ summability of origin Taylor coefficients. -/
  summable_weight_mul_sq' :
    Summable fun k : Fin n → ℕ ↦
      polydiscDirichletWeight α k * ‖holomorphicTaylorCoeff toFun 0 k‖ ^ 2
  /-- Normalization to `0` outside `unitPolydisc n`. -/
  eq_zero_of_notMem' : ∀ ⦃z : Fin n → ℂ⦄, z ∉ unitPolydisc n → toFun z = 0

/-- The isotropic polydisc Dirichlet-type space $\mathcal{D}_a(\mathbb{D}^n)$. -/
abbrev IsotropicPolydiscDirichletSpace (n : ℕ) (a : ℝ) : Type :=
  PolydiscDirichletSpace (fun _ : Fin n ↦ a)

namespace PolydiscDirichletSpace

section BasicAPI

variable {n : ℕ} {α : Fin n → ℝ}

/-- `FunLike` instance viewing an element of `PolydiscDirichletSpace α` as `(Fin n → ℂ) → ℂ`. -/
instance instFunLike : FunLike (PolydiscDirichletSpace α) (Fin n → ℂ) ℂ where
  coe f := f.toFun
  coe_injective f g h := by cases f; cases g; cases h; rfl

@[simp, grind =]
theorem coe_mk (f : (Fin n → ℂ) → ℂ) (hf : DifferentiableOn ℂ f (unitPolydisc n))
    (hs : Summable fun k : Fin n → ℕ ↦
      polydiscDirichletWeight α k * ‖holomorphicTaylorCoeff f 0 k‖ ^ 2)
    (h0 : ∀ ⦃z : Fin n → ℂ⦄, z ∉ unitPolydisc n → f z = 0) (z : Fin n → ℂ) :
    (⟨f, hf, hs, h0⟩ : PolydiscDirichletSpace α) z = f z := rfl

/-- Every element of `PolydiscDirichletSpace α` is holomorphic on `unitPolydisc n`. -/
theorem differentiableOn (f : PolydiscDirichletSpace α) :
    DifferentiableOn ℂ f (unitPolydisc n) := f.differentiableOn'

/-- Every element of `PolydiscDirichletSpace α` is continuous on `unitPolydisc n`. -/
theorem continuousOn (f : PolydiscDirichletSpace α) :
    ContinuousOn f (unitPolydisc n) := f.differentiableOn.continuousOn

/-- Every element of `PolydiscDirichletSpace α` is analytic on `unitPolydisc n`. -/
theorem analyticOnNhd (f : PolydiscDirichletSpace α) :
    AnalyticOnNhd ℂ f (unitPolydisc n) :=
  f.differentiableOn.analyticOnNhd_of_finiteDimensional (isOpen_unitPolydisc n)

/-- Every element of `PolydiscDirichletSpace α` is analytic at any point of `unitPolydisc n`. -/
theorem analyticAt (f : PolydiscDirichletSpace α) {z : Fin n → ℂ} (hz : z ∈ unitPolydisc n) :
    AnalyticAt ℂ f z := f.analyticOnNhd z hz

/-- Every element of `PolydiscDirichletSpace α` vanishes outside `unitPolydisc n`. -/
@[simp, grind =]
theorem apply_of_notMem (f : PolydiscDirichletSpace α) {z : Fin n → ℂ}
    (hz : z ∉ unitPolydisc n) : f z = 0 := f.eq_zero_of_notMem' hz

/-- Weighted $\ell^2$ summability of Taylor coefficients of `f : PolydiscDirichletSpace α`. -/
theorem summable_weight_mul_sq (f : PolydiscDirichletSpace α) :
    Summable fun k : Fin n → ℕ ↦
      polydiscDirichletWeight α k * ‖holomorphicTaylorCoeff f 0 k‖ ^ 2 :=
  f.summable_weight_mul_sq'

/-- Two elements of `PolydiscDirichletSpace α` are equal iff they agree on `unitPolydisc n`. -/
@[ext]
theorem ext {f g : PolydiscDirichletSpace α}
    (h : ∀ z ∈ unitPolydisc n, f z = g z) : f = g := by
  refine DFunLike.ext f g fun z ↦ ?_
  by_cases hz : z ∈ unitPolydisc n
  · exact h z hz
  · rw [f.apply_of_notMem hz, g.apply_of_notMem hz]

private lemma holomorphicTaylorCoeff_eq_of_hasSum {f : (Fin n → ℂ) → ℂ}
    (hf : DifferentiableOn ℂ f (unitPolydisc n)) (c : (Fin n → ℕ) → ℂ)
    (hc : ∀ z ∈ unitPolydisc n,
      HasSum (fun m : Fin n → ℕ ↦ (∏ i, z i ^ m i) * c m) (f z)) :
    holomorphicTaylorCoeff f 0 = c := by
  have hex := existsUnique_hasSum_monomial_of_isCompleteReinhardt
    ⟨0, zero_mem_unitPolydisc n⟩ (isOpen_unitPolydisc n)
    (isCompleteReinhardt_unitPolydisc n) hf
  exact hex.unique
    (fun _ hz ↦ hasSum_holomorphicTaylorCoeff_zero_of_isCompleteReinhardt
      (isOpen_unitPolydisc n) (isCompleteReinhardt_unitPolydisc n) hf hz)
    (fun z hz ↦ by simpa only [smul_eq_mul] using hc z hz)

private lemma holomorphicTaylorCoeff_indicator_unitPolydisc (f : (Fin n → ℂ) → ℂ)
    (k : Fin n → ℕ) :
    holomorphicTaylorCoeff ((unitPolydisc n).indicator f) 0 k = holomorphicTaylorCoeff f 0 k := by
  have heq : (unitPolydisc n).indicator f =ᶠ[𝓝 (0 : Fin n → ℂ)] f := by
    filter_upwards [(isOpen_unitPolydisc n).mem_nhds (zero_mem_unitPolydisc n)] with z hz
    exact indicator_of_mem hz f
  simp only [holomorphicTaylorCoeff_def]
  congr 1
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [(Filter.EventuallyEq.iteratedFDeriv ℂ heq (∑ j, k j)).eq_of_nhds]

/-- Construct an element of `PolydiscDirichletSpace α` from a holomorphic function on
`unitPolydisc n` with weighted $\ell^2$ summable Taylor coefficients. -/
def mkOfDifferentiableOn (α : Fin n → ℝ) (f : (Fin n → ℂ) → ℂ)
    (hf : DifferentiableOn ℂ f (unitPolydisc n))
    (hs : Summable fun k : Fin n → ℕ ↦
      polydiscDirichletWeight α k * ‖holomorphicTaylorCoeff f 0 k‖ ^ 2) :
    PolydiscDirichletSpace α where
  toFun := (unitPolydisc n).indicator f
  differentiableOn' := hf.congr fun _ hz ↦ indicator_of_mem hz f
  summable_weight_mul_sq' := by
    simpa only [holomorphicTaylorCoeff_indicator_unitPolydisc] using hs
  eq_zero_of_notMem' _ hz := indicator_of_notMem hz f

/-- Definitional expansion of `PolydiscDirichletSpace.mkOfDifferentiableOn`. -/
theorem mkOfDifferentiableOn_def (α : Fin n → ℝ) (f : (Fin n → ℂ) → ℂ)
    (hf : DifferentiableOn ℂ f (unitPolydisc n))
    (hs : Summable fun k : Fin n → ℕ ↦
      polydiscDirichletWeight α k * ‖holomorphicTaylorCoeff f 0 k‖ ^ 2)
    (z : Fin n → ℂ) :
    mkOfDifferentiableOn α f hf hs z = (unitPolydisc n).indicator f z := by rfl

@[simp, grind =]
theorem mkOfDifferentiableOn_apply_of_mem (α : Fin n → ℝ) (f : (Fin n → ℂ) → ℂ)
    (hf : DifferentiableOn ℂ f (unitPolydisc n))
    (hs : Summable fun k : Fin n → ℕ ↦
      polydiscDirichletWeight α k * ‖holomorphicTaylorCoeff f 0 k‖ ^ 2)
    {z : Fin n → ℂ} (hz : z ∈ unitPolydisc n) :
    mkOfDifferentiableOn α f hf hs z = f z := by
  rw [mkOfDifferentiableOn_def, indicator_of_mem hz]

/-- Outside `unitPolydisc n`, `mkOfDifferentiableOn` vanishes. -/
@[grind =]
theorem mkOfDifferentiableOn_apply_of_notMem (α : Fin n → ℝ) (f : (Fin n → ℂ) → ℂ)
    (hf : DifferentiableOn ℂ f (unitPolydisc n))
    (hs : Summable fun k : Fin n → ℕ ↦
      polydiscDirichletWeight α k * ‖holomorphicTaylorCoeff f 0 k‖ ^ 2)
    {z : Fin n → ℂ} (hz : z ∉ unitPolydisc n) :
    mkOfDifferentiableOn α f hf hs z = 0 := by
  rw [mkOfDifferentiableOn_def, indicator_of_notMem hz]

/-- The `k`-th origin Taylor coefficient of `f : PolydiscDirichletSpace α`. -/
def taylorCoeff (f : PolydiscDirichletSpace α) (k : Fin n → ℕ) : ℂ :=
  holomorphicTaylorCoeff f 0 k

/-- Definitional expansion of `PolydiscDirichletSpace.taylorCoeff`. -/
theorem taylorCoeff_def (f : PolydiscDirichletSpace α) (k : Fin n → ℕ) :
    taylorCoeff f k = holomorphicTaylorCoeff f 0 k := by rfl

@[simp, grind =]
theorem taylorCoeff_mkOfDifferentiableOn (α : Fin n → ℝ) (f : (Fin n → ℂ) → ℂ)
    (hf : DifferentiableOn ℂ f (unitPolydisc n))
    (hs : Summable fun k : Fin n → ℕ ↦
      polydiscDirichletWeight α k * ‖holomorphicTaylorCoeff f 0 k‖ ^ 2)
    (k : Fin n → ℕ) :
    taylorCoeff (mkOfDifferentiableOn α f hf hs) k = holomorphicTaylorCoeff f 0 k :=
  holomorphicTaylorCoeff_indicator_unitPolydisc f k

/-- At multi-index `0`, `taylorCoeff f 0 = f 0`. -/
@[simp, grind =]
theorem taylorCoeff_zero_mode (f : PolydiscDirichletSpace α) : taylorCoeff f 0 = f 0 :=
  holomorphicTaylorCoeff_zero f 0

/-- Taylor series expansion of `f : PolydiscDirichletSpace α` at every point of `unitPolydisc n`. -/
theorem hasSum_taylorCoeff_mul_prod_pow (f : PolydiscDirichletSpace α)
    {z : Fin n → ℂ} (hz : z ∈ unitPolydisc n) :
    HasSum (fun k : Fin n → ℕ ↦ (∏ i, z i ^ k i) * taylorCoeff f k) (f z) := by
  simpa only [smul_eq_mul, taylorCoeff_def] using
    hasSum_holomorphicTaylorCoeff_zero_of_isCompleteReinhardt (isOpen_unitPolydisc n)
      (isCompleteReinhardt_unitPolydisc n) f.differentiableOn hz

/-- Two elements of `PolydiscDirichletSpace α` with identical Taylor coefficients are equal. -/
theorem ext_of_taylorCoeff_eq {f g : PolydiscDirichletSpace α}
    (h : ∀ k : Fin n → ℕ, taylorCoeff f k = taylorCoeff g k) : f = g := by
  ext z hz
  exact (f.hasSum_taylorCoeff_mul_prod_pow hz).unique
    ((g.hasSum_taylorCoeff_mul_prod_pow hz).congr_fun fun k ↦ by rw [h k])

private lemma holomorphicTaylorCoeff_add_zero {f g : (Fin n → ℂ) → ℂ}
    (hf : DifferentiableOn ℂ f (unitPolydisc n)) (hg : DifferentiableOn ℂ g (unitPolydisc n))
    (k : Fin n → ℕ) :
    holomorphicTaylorCoeff (fun z ↦ f z + g z) 0 k =
      holomorphicTaylorCoeff f 0 k + holomorphicTaylorCoeff g 0 k := by
  refine congrFun (holomorphicTaylorCoeff_eq_of_hasSum (hf.fun_add hg)
    (fun m ↦ holomorphicTaylorCoeff f 0 m + holomorphicTaylorCoeff g 0 m) fun z hz ↦ ?_) k
  have h1 := hasSum_holomorphicTaylorCoeff_zero_of_isCompleteReinhardt (isOpen_unitPolydisc n)
    (isCompleteReinhardt_unitPolydisc n) hf hz
  have h2 := hasSum_holomorphicTaylorCoeff_zero_of_isCompleteReinhardt (isOpen_unitPolydisc n)
    (isCompleteReinhardt_unitPolydisc n) hg hz
  simpa only [smul_eq_mul, mul_add] using h1.add h2

private lemma holomorphicTaylorCoeff_neg_zero {f : (Fin n → ℂ) → ℂ}
    (hf : DifferentiableOn ℂ f (unitPolydisc n)) (k : Fin n → ℕ) :
    holomorphicTaylorCoeff (fun z ↦ -f z) 0 k = -holomorphicTaylorCoeff f 0 k := by
  refine congrFun (holomorphicTaylorCoeff_eq_of_hasSum hf.fun_neg
    (fun m ↦ -holomorphicTaylorCoeff f 0 m) fun z hz ↦ ?_) k
  simpa only [smul_eq_mul, mul_neg] using
    (hasSum_holomorphicTaylorCoeff_zero_of_isCompleteReinhardt (isOpen_unitPolydisc n)
      (isCompleteReinhardt_unitPolydisc n) hf hz).neg

private lemma holomorphicTaylorCoeff_smul_zero (c : ℂ) {f : (Fin n → ℂ) → ℂ}
    (hf : DifferentiableOn ℂ f (unitPolydisc n)) (k : Fin n → ℕ) :
    holomorphicTaylorCoeff (fun z ↦ c * f z) 0 k = c * holomorphicTaylorCoeff f 0 k := by
  refine congrFun (holomorphicTaylorCoeff_eq_of_hasSum (hf.const_mul c)
    (fun m ↦ c * holomorphicTaylorCoeff f 0 m) fun z hz ↦ ?_) k
  have h := (hasSum_holomorphicTaylorCoeff_zero_of_isCompleteReinhardt (isOpen_unitPolydisc n)
    (isCompleteReinhardt_unitPolydisc n) hf hz).const_smul c
  simpa only [smul_eq_mul, mul_left_comm] using h

private lemma summable_weight_mul_sq_add {f g : (Fin n → ℕ) → ℂ}
    (hf : Summable fun k ↦ polydiscDirichletWeight α k * ‖f k‖ ^ 2)
    (hg : Summable fun k ↦ polydiscDirichletWeight α k * ‖g k‖ ^ 2) :
    Summable fun k ↦ polydiscDirichletWeight α k * ‖f k + g k‖ ^ 2 := by
  refine ((hf.add hg).mul_left (2 : ℝ)).of_nonneg_of_le
    (fun k ↦ mul_nonneg (polydiscDirichletWeight_nonneg α k) (sq_nonneg _)) fun k ↦ ?_
  have hsq : ‖f k + g k‖ ^ 2 ≤ 2 * (‖f k‖ ^ 2 + ‖g k‖ ^ 2) := by
    have h1 := norm_add_le (f k) (g k)
    have h2 : (‖f k‖ + ‖g k‖) ^ 2 ≤ 2 * (‖f k‖ ^ 2 + ‖g k‖ ^ 2) := by
      nlinarith [sq_nonneg (‖f k‖ - ‖g k‖)]
    exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans h2
  calc
    polydiscDirichletWeight α k * ‖f k + g k‖ ^ 2
        ≤ polydiscDirichletWeight α k * (2 * (‖f k‖ ^ 2 + ‖g k‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left hsq (polydiscDirichletWeight_nonneg α k)
    _ = 2 * (polydiscDirichletWeight α k * ‖f k‖ ^ 2 +
          polydiscDirichletWeight α k * ‖g k‖ ^ 2) := by ring

/-- Zero element of `PolydiscDirichletSpace α`. -/
instance instZero : Zero (PolydiscDirichletSpace α) where
  zero :=
    ⟨0, differentiableOn_const 0,
      by simp [holomorphicTaylorCoeff_def], fun _ _ ↦ rfl⟩

/-- Pointwise addition on `PolydiscDirichletSpace α`. -/
instance instAdd : Add (PolydiscDirichletSpace α) where
  add f g :=
    ⟨fun z ↦ f z + g z, f.differentiableOn.fun_add g.differentiableOn,
      by
        simp_rw [holomorphicTaylorCoeff_add_zero f.differentiableOn g.differentiableOn]
        exact summable_weight_mul_sq_add f.summable_weight_mul_sq g.summable_weight_mul_sq,
      fun _ hz ↦ by simp [f.apply_of_notMem hz, g.apply_of_notMem hz]⟩

/-- Pointwise negation on `PolydiscDirichletSpace α`. -/
instance instNeg : Neg (PolydiscDirichletSpace α) where
  neg f :=
    ⟨fun z ↦ -f z, f.differentiableOn.fun_neg,
      by
        simp_rw [holomorphicTaylorCoeff_neg_zero f.differentiableOn, norm_neg]
        exact f.summable_weight_mul_sq,
      fun _ hz ↦ by simp [f.apply_of_notMem hz]⟩

/-- Pointwise subtraction on `PolydiscDirichletSpace α`. -/
instance instSub : Sub (PolydiscDirichletSpace α) where
  sub f g :=
    ⟨fun z ↦ f z - g z, f.differentiableOn.fun_sub g.differentiableOn,
      by
        have hsub : (fun z ↦ f z - g z) = (fun z ↦ f z + (-g z)) :=
          funext fun z ↦ sub_eq_add_neg _ _
        simp_rw [hsub,
          holomorphicTaylorCoeff_add_zero f.differentiableOn g.differentiableOn.fun_neg,
          holomorphicTaylorCoeff_neg_zero g.differentiableOn]
        refine summable_weight_mul_sq_add f.summable_weight_mul_sq ?_
        simpa only [norm_neg] using g.summable_weight_mul_sq,
      fun _ hz ↦ by simp [f.apply_of_notMem hz, g.apply_of_notMem hz]⟩

/-- Complex scalar multiplication on `PolydiscDirichletSpace α`. -/
instance instSMulComplex : SMul ℂ (PolydiscDirichletSpace α) where
  smul c f :=
    ⟨fun z ↦ c * f z, f.differentiableOn.const_mul c,
      by
        simp_rw [holomorphicTaylorCoeff_smul_zero c f.differentiableOn, norm_mul, mul_pow,
          ← mul_assoc, mul_comm (polydiscDirichletWeight α _) (‖c‖ ^ 2), mul_assoc]
        exact f.summable_weight_mul_sq.mul_left (‖c‖ ^ 2),
      fun _ hz ↦ by simp [f.apply_of_notMem hz]⟩

/-- Real scalar multiplication on `PolydiscDirichletSpace α`. -/
instance instSMulReal : SMul ℝ (PolydiscDirichletSpace α) where
  smul r f :=
    ⟨fun z ↦ (r : ℂ) * f z, f.differentiableOn.const_mul (r : ℂ),
      by
        simp_rw [holomorphicTaylorCoeff_smul_zero (r : ℂ) f.differentiableOn, norm_mul,
          mul_pow, ← mul_assoc, mul_comm (polydiscDirichletWeight α _) (‖(r : ℂ)‖ ^ 2), mul_assoc]
        exact f.summable_weight_mul_sq.mul_left (‖(r : ℂ)‖ ^ 2),
      fun _ hz ↦ by simp [f.apply_of_notMem hz]⟩

@[simp, grind =] theorem zero_apply (z : Fin n → ℂ) : (0 : PolydiscDirichletSpace α) z = 0 := rfl

@[simp, grind =] theorem add_apply (f g : PolydiscDirichletSpace α) (z : Fin n → ℂ) :
    (f + g) z = f z + g z := rfl

@[simp, grind =] theorem neg_apply (f : PolydiscDirichletSpace α) (z : Fin n → ℂ) :
    (-f) z = -f z := rfl

@[simp, grind =] theorem sub_apply (f g : PolydiscDirichletSpace α) (z : Fin n → ℂ) :
    (f - g) z = f z - g z := rfl

@[simp, grind =] theorem smul_apply (c : ℂ) (f : PolydiscDirichletSpace α) (z : Fin n → ℂ) :
    (c • f) z = c * f z := rfl

@[simp, grind =] theorem real_smul_apply (r : ℝ) (f : PolydiscDirichletSpace α) (z : Fin n → ℂ) :
    (r • f) z = (r : ℂ) * f z := rfl

@[simp, grind =]
theorem taylorCoeff_zero (k : Fin n → ℕ) : taylorCoeff (0 : PolydiscDirichletSpace α) k = 0 := by
  change holomorphicTaylorCoeff (0 : (Fin n → ℂ) → ℂ) 0 k = 0
  simp [holomorphicTaylorCoeff_def]

@[simp, grind =]
theorem taylorCoeff_add (f g : PolydiscDirichletSpace α) (k : Fin n → ℕ) :
    taylorCoeff (f + g) k = taylorCoeff f k + taylorCoeff g k :=
  holomorphicTaylorCoeff_add_zero f.differentiableOn g.differentiableOn k

@[simp, grind =]
theorem taylorCoeff_neg (f : PolydiscDirichletSpace α) (k : Fin n → ℕ) :
    taylorCoeff (-f) k = -taylorCoeff f k :=
  holomorphicTaylorCoeff_neg_zero f.differentiableOn k

@[simp, grind =]
theorem taylorCoeff_sub (f g : PolydiscDirichletSpace α) (k : Fin n → ℕ) :
    taylorCoeff (f - g) k = taylorCoeff f k - taylorCoeff g k := by
  rw [taylorCoeff_def]
  change holomorphicTaylorCoeff (fun z ↦ f z - g z) 0 k = _
  have hsub : (fun z ↦ f z - g z) = (fun z ↦ f z + (-g z)) := funext fun z ↦ sub_eq_add_neg _ _
  rw [hsub, holomorphicTaylorCoeff_add_zero f.differentiableOn g.differentiableOn.fun_neg,
    holomorphicTaylorCoeff_neg_zero g.differentiableOn, ← sub_eq_add_neg]
  rfl

@[simp, grind =]
theorem taylorCoeff_smul (c : ℂ) (f : PolydiscDirichletSpace α) (k : Fin n → ℕ) :
    taylorCoeff (c • f) k = c * taylorCoeff f k :=
  holomorphicTaylorCoeff_smul_zero c f.differentiableOn k

@[simp, grind =]
theorem taylorCoeff_real_smul (r : ℝ) (f : PolydiscDirichletSpace α) (k : Fin n → ℕ) :
    taylorCoeff (r • f) k = (r : ℂ) * taylorCoeff f k :=
  holomorphicTaylorCoeff_smul_zero (r : ℂ) f.differentiableOn k

/-- `AddCommGroup` structure on `PolydiscDirichletSpace α`. -/
instance instAddCommGroup : AddCommGroup (PolydiscDirichletSpace α) where
  add_assoc _ _ _ := DFunLike.ext _ _ fun _ ↦ add_assoc _ _ _
  zero_add _ := DFunLike.ext _ _ fun _ ↦ zero_add _
  add_zero _ := DFunLike.ext _ _ fun _ ↦ add_zero _
  add_comm _ _ := DFunLike.ext _ _ fun _ ↦ add_comm _ _
  neg_add_cancel _ := DFunLike.ext _ _ fun _ ↦ neg_add_cancel _
  sub_eq_add_neg _ _ := DFunLike.ext _ _ fun _ ↦ sub_eq_add_neg _ _
  nsmul := nsmulRec
  zsmul := zsmulRec

/-- Complex `Module` structure on `PolydiscDirichletSpace α`. -/
instance instModuleComplex : Module ℂ (PolydiscDirichletSpace α) where
  one_smul _ := DFunLike.ext _ _ fun _ ↦ one_mul _
  mul_smul _ _ _ := DFunLike.ext _ _ fun _ ↦ mul_assoc _ _ _
  smul_zero _ := DFunLike.ext _ _ fun _ ↦ mul_zero _
  smul_add _ _ _ := DFunLike.ext _ _ fun _ ↦ mul_add _ _ _
  add_smul _ _ _ := DFunLike.ext _ _ fun _ ↦ add_mul _ _ _
  zero_smul _ := DFunLike.ext _ _ fun _ ↦ zero_mul _

/-- Real `Module` structure on `PolydiscDirichletSpace α`. -/
instance instModuleReal : Module ℝ (PolydiscDirichletSpace α) where
  one_smul _ := DFunLike.ext _ _ fun _ ↦ by simp
  mul_smul _ _ _ := DFunLike.ext _ _ fun _ ↦ by simp [mul_assoc]
  smul_zero _ := DFunLike.ext _ _ fun _ ↦ by simp
  smul_add _ _ _ := DFunLike.ext _ _ fun _ ↦ by simp
  add_smul _ _ _ := DFunLike.ext _ _ fun _ ↦ by simp [add_mul]
  zero_smul _ := DFunLike.ext _ _ fun _ ↦ by simp

/-- Scalar tower `ℝ → ℂ → PolydiscDirichletSpace α`. -/
instance instIsScalarTowerRealComplex :
    IsScalarTower ℝ ℂ (PolydiscDirichletSpace α) where
  smul_assoc _ _ _ := DFunLike.ext _ _ fun _ ↦ by
    rw [smul_apply, real_smul_apply, smul_apply, Complex.real_smul, mul_assoc]

private lemma differentiableOn_monomial_fn (k : Fin n → ℕ) :
    DifferentiableOn ℂ (fun z : Fin n → ℂ ↦ ∏ i, z i ^ k i) (unitPolydisc n) := fun z _ ↦
  (HasFDerivAt.finsetProd fun i _ ↦
    ((differentiable_apply (𝕜 := ℂ) i).pow (k i) z).hasFDerivAt
      ).differentiableAt.differentiableWithinAt

private lemma holomorphicTaylorCoeff_monomial_raw (k m : Fin n → ℕ) :
    holomorphicTaylorCoeff (fun z : Fin n → ℂ ↦ ∏ i, z i ^ k i) 0 m =
      if m = k then 1 else 0 := by
  classical
  refine congrFun (holomorphicTaylorCoeff_eq_of_hasSum (differentiableOn_monomial_fn k)
    (fun j ↦ if j = k then (1 : ℂ) else 0) fun z _ ↦ ?_) m
  convert hasSum_ite_eq k (∏ i, z i ^ k i) using 1
  ext j; split_ifs with hj <;> simp [hj]

/-- The monomial $z \mapsto \prod_{i=1}^n z_i^{k_i}$ in `PolydiscDirichletSpace α`. -/
def monomial (α : Fin n → ℝ) (k : Fin n → ℕ) : PolydiscDirichletSpace α :=
  mkOfDifferentiableOn α (fun z ↦ ∏ i, z i ^ k i) (differentiableOn_monomial_fn k)
    (by
      classical
      simp_rw [holomorphicTaylorCoeff_monomial_raw]
      refine (hasSum_ite_eq k (polydiscDirichletWeight α k * ‖(1 : ℂ)‖ ^ 2)).summable.congr
        fun m ↦ ?_
      split_ifs with hm <;> simp [hm])

/-- Definitional expansion of `PolydiscDirichletSpace.monomial`. -/
theorem monomial_def (α : Fin n → ℝ) (k : Fin n → ℕ) (z : Fin n → ℂ) :
    monomial α k z = (unitPolydisc n).indicator (fun w ↦ ∏ i, w i ^ k i) z := by rfl

@[simp, grind =]
theorem monomial_apply_of_mem (α : Fin n → ℝ) (k : Fin n → ℕ) {z : Fin n → ℂ}
    (hz : z ∈ unitPolydisc n) :
    monomial α k z = ∏ i, z i ^ k i :=
  mkOfDifferentiableOn_apply_of_mem α _ _ _ hz

/-- Outside `unitPolydisc n`, `monomial α k` vanishes. -/
@[grind =]
theorem monomial_apply_of_notMem (α : Fin n → ℝ) (k : Fin n → ℕ) {z : Fin n → ℂ}
    (hz : z ∉ unitPolydisc n) :
    monomial α k z = 0 :=
  mkOfDifferentiableOn_apply_of_notMem α _ _ _ hz

/-- Taylor coefficients of `monomial α k` equal the Kronecker delta at `k`. -/
@[simp, grind =]
theorem taylorCoeff_monomial (α : Fin n → ℝ) (k m : Fin n → ℕ) :
    taylorCoeff (monomial α k) m = if m = k then 1 else 0 := by
  classical
  rw [monomial, taylorCoeff_mkOfDifferentiableOn, holomorphicTaylorCoeff_monomial_raw]

/-- `PolydiscDirichletSpace α` is nontrivial (witnessed by `monomial α 0 ≠ 0`). -/
instance instNontrivial : Nontrivial (PolydiscDirichletSpace α) :=
  ⟨⟨monomial α 0, 0, fun h ↦ by
    have h0 := congrArg (fun f : PolydiscDirichletSpace α ↦ f 0) h
    simp [zero_mem_unitPolydisc n] at h0⟩⟩

end BasicAPI

/-! ### Section 3: Hilbert Space Structure, `ℓ²` Isomorphism, and Reproducing Kernel -/

section HilbertStructure

variable {n : ℕ}

private lemma exists_radius_of_mem_unitPolydisc {z : Fin n → ℂ} (hz : z ∈ unitPolydisc n) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∀ i, ‖z i‖ < r := by
  rw [mem_unitPolydisc_iff] at hz
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨1 / 2, by norm_num, by norm_num, fun i ↦ Fin.elim0 i⟩
  · have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
    let m : ℝ := Finset.univ.sup' hne fun i ↦ ‖z i‖
    have hm1 : m < 1 := (Finset.sup'_lt_iff hne).mpr fun i _ ↦ hz i
    have hm0 : 0 ≤ m :=
      (norm_nonneg (z ⟨0, hn⟩)).trans (Finset.le_sup' (fun i ↦ ‖z i‖) (Finset.mem_univ _))
    exact ⟨(m + 1) / 2, by linarith, by linarith,
      fun i ↦ (Finset.le_sup' (f := fun j ↦ ‖z j‖) (Finset.mem_univ i)).trans_lt (by linarith)⟩

private lemma exists_bound_pow_mul_rpow {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (a : ℝ) :
    ∃ B : ℝ, 0 < B ∧ ∀ m : ℕ, ρ ^ m * ((m : ℝ) + 1) ^ a ≤ B := by
  rcases eq_or_lt_of_le hρ0 with rfl | hρ_pos
  · refine ⟨1, zero_lt_one, fun m ↦ ?_⟩
    cases m <;> simp
  · have hb : 0 < -Real.log ρ := neg_pos.mpr (Real.log_neg hρ_pos hρ1)
    have hlim0 : Tendsto (fun x : ℝ ↦ x ^ a * Real.exp (-(-Real.log ρ) * x)) atTop (𝓝 0) :=
      tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero a (-Real.log ρ) hb
    have hnat : Tendsto (fun m : ℕ ↦ ((m : ℝ) + 1)) atTop atTop :=
      Tendsto.atTop_add tendsto_natCast_atTop_atTop tendsto_const_nhds
    have hlim : Tendsto (fun m : ℕ ↦ ρ ^ m * ((m : ℝ) + 1) ^ a) atTop (𝓝 0) := by
      have h0 := (hlim0.comp hnat).const_mul ρ⁻¹
      rw [mul_zero] at h0
      refine h0.congr' (Eventually.of_forall fun m ↦ ?_)
      dsimp only [Function.comp_apply]
      rw [neg_neg, show Real.log ρ * ((m : ℝ) + 1) = (m : ℝ) * Real.log ρ + Real.log ρ by ring,
        Real.exp_add, Real.exp_nat_mul, Real.exp_log hρ_pos]
      have hne : ρ ≠ 0 := hρ_pos.ne'
      field_simp [hne]
    obtain ⟨N, hN⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp hlim 1 zero_lt_one)
    let f : ℕ → ℝ := fun m ↦ ρ ^ m * ((m : ℝ) + 1) ^ a
    let B : ℝ := max 1 ((Finset.range (N + 1)).sup' Finset.nonempty_range_add_one f)
    refine ⟨B, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun m ↦ ?_⟩
    by_cases hm : m ≤ N
    · exact (Finset.le_sup' f (Finset.mem_range.mpr (Nat.lt_succ_of_le hm))).trans
        (le_max_right _ _)
    · have h1 := hN m (not_le.mp hm).le
      rw [Real.dist_eq, sub_zero, abs_lt] at h1
      exact h1.2.le.trans (le_max_left _ _)

private lemma summable_rpow_mul_pow_nat (a : ℝ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable fun m : ℕ ↦ ((m : ℝ) + 1) ^ a * r ^ m := by
  let q : ℝ := (r + 1) / 2
  have hq0 : 0 < q := by dsimp [q]; linarith
  have hq1 : q < 1 := by dsimp [q]; linarith
  obtain ⟨B, _, hB⟩ := exists_bound_pow_mul_rpow (div_nonneg hr0 hq0.le)
    ((div_lt_one hq0).mpr (by dsimp [q]; linarith)) a
  refine ((summable_geometric_of_lt_one hq0.le hq1).mul_left B).of_nonneg_of_le
    (fun m ↦ mul_nonneg (Real.rpow_nonneg (by positivity) _) (pow_nonneg hr0 _)) fun m ↦ ?_
  have hrq : r = (r / q) * q := by field_simp [hq0.ne']
  rw [hrq, mul_pow]
  calc
    ((m : ℝ) + 1) ^ a * ((r / q) ^ m * q ^ m) = ((r / q) ^ m * ((m : ℝ) + 1) ^ a) * q ^ m := by
      ring
    _ ≤ B * q ^ m := mul_le_mul_of_nonneg_right (hB m) (pow_nonneg hq0.le _)

private lemma summable_prod_rpow_mul_pow :
    ∀ {n : ℕ} (a : Fin n → ℝ) {r : Fin n → ℝ}, (∀ i, 0 ≤ r i) → (∀ i, r i < 1) →
      Summable fun k : Fin n → ℕ ↦ ∏ i : Fin n, ((k i : ℝ) + 1) ^ (a i) * r i ^ (k i)
  | 0, _, _, _, _ => (hasSum_fintype _).summable
  | n + 1, a, r, hr0, hr1 => by
    have h0 : Summable fun m : ℕ ↦ ((m : ℝ) + 1) ^ (a 0) * r 0 ^ m :=
      summable_rpow_mul_pow_nat (a 0) (hr0 0) (hr1 0)
    have htail : Summable fun k : Fin n → ℕ ↦
        ∏ i : Fin n, ((k i : ℝ) + 1) ^ (Fin.tail a i) * Fin.tail r i ^ (k i) :=
      summable_prod_rpow_mul_pow (Fin.tail a) (fun i ↦ hr0 i.succ) (fun i ↦ hr1 i.succ)
    have hprod : Summable fun p : ℕ × (Fin n → ℕ) ↦
        (((p.1 : ℝ) + 1) ^ (a 0) * r 0 ^ p.1) *
          ∏ i : Fin n, ((p.2 i : ℝ) + 1) ^ (Fin.tail a i) * Fin.tail r i ^ (p.2 i) :=
      h0.mul_of_nonneg htail
        (fun m ↦ mul_nonneg (Real.rpow_nonneg (by positivity) _) (pow_nonneg (hr0 0) _))
        (fun k ↦ Finset.prod_nonneg fun i _ ↦
          mul_nonneg (Real.rpow_nonneg (by positivity) _) (pow_nonneg (hr0 i.succ) _))
    let e : (Fin (n + 1) → ℕ) ≃ ℕ × (Fin n → ℕ) :=
      { toFun := fun k ↦ (k 0, Fin.tail k)
        invFun := fun p ↦ Fin.cons p.1 p.2
        left_inv := fun k ↦ Fin.cons_self_tail k
        right_inv := fun p ↦ by ext <;> simp }
    refine (e.summable_iff.mpr hprod).congr fun k ↦ ?_
    dsimp [Function.comp_apply, e]
    simpa only [Fin.tail] using
      (Fin.prod_univ_succ fun i : Fin (n + 1) ↦ ((k i : ℝ) + 1) ^ (a i) * r i ^ (k i)).symm

private lemma prod_rpow_eq_prod_rpow (s : Finset (Fin n)) (g : Fin n → ℝ)
    (hg : ∀ i ∈ s, 0 ≤ g i) (p : ℝ) :
    (∏ i ∈ s, g i) ^ p = ∏ i ∈ s, g i ^ p := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    rw [Finset.prod_cons, Finset.prod_cons, Real.mul_rpow (hg a (Finset.mem_cons_self a s))
      (Finset.prod_nonneg fun i hi ↦ hg i (Finset.mem_cons_of_mem hi)),
      ih fun i hi ↦ hg i (Finset.mem_cons_of_mem hi)]

private def ofLpSeq (α : Fin n → ℝ) (u : lp (fun _ : Fin n → ℕ ↦ ℂ) 2)
    (k : Fin n → ℕ) : ℂ :=
  ((Real.sqrt (polydiscDirichletWeight α k))⁻¹ : ℂ) * u k

private lemma summable_weight_mul_sq_of_lp (α : Fin n → ℝ) (u : lp (fun _ : Fin n → ℕ ↦ ℂ) 2) :
    Summable fun k : Fin n → ℕ ↦ polydiscDirichletWeight α k * ‖ofLpSeq α u k‖ ^ 2 := by
  have hu : Summable fun k : Fin n → ℕ ↦ ‖u k‖ ^ 2 := by
    simpa using (lp.memℓp u).summable (by norm_num)
  refine hu.congr fun k ↦ ?_
  have hw := polydiscDirichletWeight_pos α k
  rw [ofLpSeq, norm_mul, mul_pow, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), inv_pow, Real.sq_sqrt hw.le, ← mul_assoc,
    mul_inv_cancel₀ hw.ne', one_mul]

private def seriesOfLp (α : Fin n → ℝ) (u : lp (fun _ : Fin n → ℕ ↦ ℂ) 2)
    (z : Fin n → ℂ) : ℂ :=
  ∑' k : Fin n → ℕ, (∏ i, z i ^ k i) * ofLpSeq α u k

private lemma exists_radius_bound_of_lp (α : Fin n → ℝ) (u : lp (fun _ : Fin n → ℕ ↦ ℂ) 2)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ k : Fin n → ℕ, ‖(∏ i, (r : ℂ) ^ k i) • ofLpSeq α u k‖ ≤ M := by
  choose B hB0 hB using fun i : Fin n ↦ exists_bound_pow_mul_rpow hr0 hr1 (-(α i / 2))
  refine ⟨‖u‖ * ∏ i, B i, mul_nonneg (norm_nonneg u) (Finset.prod_nonneg fun i _ ↦ (hB0 i).le),
    fun k ↦ ?_⟩
  have hw := polydiscDirichletWeight_pos α k
  have hsqrt_inv : (Real.sqrt (polydiscDirichletWeight α k))⁻¹ =
      ∏ i : Fin n, ((k i : ℝ) + 1) ^ (-(α i / 2)) := by
    rw [← Real.rpow_neg_one, Real.sqrt_eq_rpow, ← Real.rpow_mul hw.le,
      polydiscDirichletWeight_def, prod_rpow_eq_prod_rpow _ _ fun i _ ↦
        (Real.rpow_pos_of_pos (by positivity) _).le]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [← Real.rpow_mul (by positivity)]
    congr 1; ring
  have hnorm_u : ‖u k‖ ≤ ‖u‖ := lp.norm_apply_le_norm (p := (2 : ℝ≥0∞)) (by norm_num) u k
  have hnorm_c : ‖ofLpSeq α u k‖ ≤ ‖u‖ * ∏ i : Fin n, ((k i : ℝ) + 1) ^ (-(α i / 2)) := by
    rw [ofLpSeq, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      hsqrt_inv, mul_comm]
    exact mul_le_mul_of_nonneg_right hnorm_u
      (Finset.prod_nonneg fun i _ ↦ Real.rpow_nonneg (by positivity) _)
  rw [smul_eq_mul, norm_mul, norm_prod]
  calc
    (∏ i, ‖(r : ℂ) ^ k i‖) * ‖ofLpSeq α u k‖
        = (∏ i, r ^ k i) * ‖ofLpSeq α u k‖ := by
          congr 1; refine Finset.prod_congr rfl fun i _ ↦ ?_
          rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg hr0]
    _ ≤ (∏ i, r ^ k i) * (‖u‖ * ∏ i, ((k i : ℝ) + 1) ^ (-(α i / 2))) :=
          mul_le_mul_of_nonneg_left hnorm_c (Finset.prod_nonneg fun i _ ↦ pow_nonneg hr0 _)
    _ = ‖u‖ * ∏ i, r ^ k i * ((k i : ℝ) + 1) ^ (-(α i / 2)) := by
          rw [mul_left_comm, ← Finset.prod_mul_distrib]
    _ ≤ ‖u‖ * ∏ i, B i :=
          mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀
            (fun i _ ↦ mul_nonneg (pow_nonneg hr0 _) (Real.rpow_nonneg (by positivity) _))
            fun i _ ↦ hB i (k i)) (norm_nonneg u)

private lemma differentiableOn_seriesOfLp (α : Fin n → ℝ) (u : lp (fun _ : Fin n → ℕ ↦ ℂ) 2) :
    DifferentiableOn ℂ (seriesOfLp α u) (unitPolydisc n) := by
  intro z hz
  obtain ⟨r, hr0, hr1, hzr⟩ := exists_radius_of_mem_unitPolydisc hz
  let ρ : ℝ := (r + 1) / 2
  have hρ0 : 0 ≤ ρ := by dsimp [ρ]; linarith
  have hρ1 : ρ < 1 := by dsimp [ρ]; linarith
  obtain ⟨M, _, hM⟩ := exists_radius_bound_of_lp α u hρ0 hρ1
  have hdiff_sub :
      DifferentiableOn ℂ (seriesOfLp α u) (univ.pi fun _ ↦ ball (0 : ℂ) ‖(ρ : ℂ)‖) := by
    refine (differentiableOn_monomial_tsum_of_norm_smul_le hM).congr fun w _ ↦ ?_
    simp [seriesOfLp, smul_eq_mul]
  have hmem : z ∈ univ.pi fun _ ↦ ball (0 : ℂ) ‖(ρ : ℂ)‖ := fun i _ ↦ by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg hρ0]
    exact (hzr i).trans (by dsimp [ρ]; linarith)
  have hopen : IsOpen (univ.pi fun _ : Fin n ↦ ball (0 : ℂ) ‖(ρ : ℂ)‖) :=
    isOpen_set_pi finite_univ fun _ _ ↦ isOpen_ball
  exact (hdiff_sub.differentiableAt (hopen.mem_nhds hmem)).differentiableWithinAt

private lemma holomorphicTaylorCoeff_seriesOfLp (α : Fin n → ℝ)
    (u : lp (fun _ : Fin n → ℕ ↦ ℂ) 2) (k : Fin n → ℕ) :
    holomorphicTaylorCoeff (seriesOfLp α u) 0 k = ofLpSeq α u k := by
  refine congrFun (holomorphicTaylorCoeff_eq_of_hasSum (differentiableOn_seriesOfLp α u)
    (ofLpSeq α u) fun z hz ↦ ?_) k
  obtain ⟨r, hr0, hr1, hzr⟩ := exists_radius_of_mem_unitPolydisc hz
  obtain ⟨M, _, hM⟩ := exists_radius_bound_of_lp α u hr0.le hr1
  have hsum := summable_norm_monomial_of_norm_smul_le (w := fun _ ↦ (r : ℂ)) (z := z) hM
    fun i ↦ by rw [Complex.norm_real, Real.norm_of_nonneg hr0.le]; exact hzr i
  simpa only [seriesOfLp, smul_eq_mul] using hsum.of_norm.hasSum

section HilbertInstances

variable (α : Fin n → ℝ)

private def toLpSeq (f : PolydiscDirichletSpace α) (k : Fin n → ℕ) : ℂ :=
  (Real.sqrt (polydiscDirichletWeight α k) : ℂ) * taylorCoeff f k

private lemma memℓp_toLpSeq (f : PolydiscDirichletSpace α) : Memℓp (toLpSeq α f) 2 := by
  rw [memℓp_gen_iff (by norm_num)]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, toLpSeq, norm_mul, mul_pow,
    Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    Real.sq_sqrt (polydiscDirichletWeight_nonneg α _)]
  exact f.summable_weight_mul_sq

/-- The canonical `ℂ`-linear isometric embedding into `ℓ²(Fin n → ℕ, ℂ)`. -/
def toLpLinearMap : PolydiscDirichletSpace α →ₗ[ℂ] lp (fun _ : Fin n → ℕ ↦ ℂ) 2 where
  toFun f := ⟨toLpSeq α f, memℓp_toLpSeq α f⟩
  map_add' f g := by
    ext k; simp only [lp.coeFn_add, Pi.add_apply, toLpSeq, taylorCoeff_add, mul_add]
  map_smul' c f := by
    ext k
    simp only [RingHom.id_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, toLpSeq,
      taylorCoeff_smul, mul_left_comm]

/-- `PolydiscDirichletSpace.toLpLinearMap` is injective. -/
theorem toLpLinearMap_injective : Function.Injective (toLpLinearMap α) := by
  intro f g hfg
  refine ext_of_taylorCoeff_eq fun k ↦ ?_
  have hk := congrArg (fun u : lp (fun _ : Fin n → ℕ ↦ ℂ) 2 ↦ u k) hfg
  change (Real.sqrt (polydiscDirichletWeight α k) : ℂ) * taylorCoeff f k =
    (Real.sqrt (polydiscDirichletWeight α k) : ℂ) * taylorCoeff g k at hk
  have hne : (Real.sqrt (polydiscDirichletWeight α k) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (polydiscDirichletWeight_pos α k)).ne'
  exact mul_left_cancel₀ hne hk

/-- `NormedAddCommGroup` structure on `PolydiscDirichletSpace α`. -/
instance instNormedAddCommGroup : NormedAddCommGroup (PolydiscDirichletSpace α) :=
  NormedAddCommGroup.induced (PolydiscDirichletSpace α) (lp (fun _ : Fin n → ℕ ↦ ℂ) 2)
    (toLpLinearMap α).toAddMonoidHom (toLpLinearMap_injective α)

/-- `InnerProductSpace ℂ` structure on `PolydiscDirichletSpace α`. -/
instance instInnerProductSpace : InnerProductSpace ℂ (PolydiscDirichletSpace α) :=
  InnerProductSpace.induced (toLpLinearMap α)

/-- Real `NormedSpace` structure on `PolydiscDirichletSpace α`. -/
instance instNormedSpaceReal : NormedSpace ℝ (PolydiscDirichletSpace α) :=
  NormedSpace.restrictScalars ℝ ℂ (PolydiscDirichletSpace α)

/-- Construct an element of `PolydiscDirichletSpace α` from `u : ℓ²(Fin n → ℕ, ℂ)`. -/
def ofLp (u : lp (fun _ : Fin n → ℕ ↦ ℂ) 2) : PolydiscDirichletSpace α :=
  mkOfDifferentiableOn α (seriesOfLp α u) (differentiableOn_seriesOfLp α u) (by
    simp_rw [holomorphicTaylorCoeff_seriesOfLp]
    exact summable_weight_mul_sq_of_lp α u)

/-- The canonical linear isometric equivalence
`PolydiscDirichletSpace α ≃ₗᵢ[ℂ] lp (fun _ : Fin n → ℕ ↦ ℂ) 2`. -/
def toLpEquiv : PolydiscDirichletSpace α ≃ₗᵢ[ℂ] lp (fun _ : Fin n → ℕ ↦ ℂ) 2 where
  toLinearMap := toLpLinearMap α
  invFun := ofLp α
  left_inv f := by
    apply ext_of_taylorCoeff_eq
    intro k
    rw [ofLp, taylorCoeff_mkOfDifferentiableOn, holomorphicTaylorCoeff_seriesOfLp, ofLpSeq]
    change ((Real.sqrt (polydiscDirichletWeight α k))⁻¹ : ℂ) *
        ((Real.sqrt (polydiscDirichletWeight α k) : ℂ) * taylorCoeff f k) = taylorCoeff f k
    have hne : (Real.sqrt (polydiscDirichletWeight α k) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (polydiscDirichletWeight_pos α k)).ne'
    field_simp [hne]
  right_inv u := by
    ext k
    change (Real.sqrt (polydiscDirichletWeight α k) : ℂ) * taylorCoeff (ofLp α u) k = u k
    rw [ofLp, taylorCoeff_mkOfDifferentiableOn, holomorphicTaylorCoeff_seriesOfLp, ofLpSeq]
    have hne : (Real.sqrt (polydiscDirichletWeight α k) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (polydiscDirichletWeight_pos α k)).ne'
    field_simp [hne]
  norm_map' _ := rfl

/-- `PolydiscDirichletSpace α` is complete. -/
instance instCompleteSpace : CompleteSpace (PolydiscDirichletSpace α) :=
  Metric.complete_of_cauchySeq_tendsto fun f hf ↦ by
    obtain ⟨u, hu⟩ := cauchySeq_tendsto_of_complete
      ((toLpEquiv α).isometry.uniformContinuous.comp_cauchySeq hf)
    refine ⟨(toLpEquiv α).symm u, ?_⟩
    simpa only [Function.comp_def, LinearIsometryEquiv.symm_apply_apply] using
      ((toLpEquiv α).symm.continuous.tendsto u).comp hu

end HilbertInstances

section HilbertAPI

variable {α : Fin n → ℝ}

/-- Definitional expansion of `PolydiscDirichletSpace.toLpEquiv`. -/
theorem toLpEquiv_def (f : PolydiscDirichletSpace α) (k : Fin n → ℕ) :
    toLpEquiv α f k = (Real.sqrt (polydiscDirichletWeight α k) : ℂ) * taylorCoeff f k := by rfl

@[simp, grind =]
theorem taylorCoeff_toLpEquiv_symm (u : lp (fun _ : Fin n → ℕ ↦ ℂ) 2) (k : Fin n → ℕ) :
    taylorCoeff ((toLpEquiv α).symm u) k =
      ((Real.sqrt (polydiscDirichletWeight α k))⁻¹ : ℂ) * u k := by
  change taylorCoeff (ofLp α u) k = _
  rw [ofLp, taylorCoeff_mkOfDifferentiableOn, holomorphicTaylorCoeff_seriesOfLp, ofLpSeq]

/-- The squared norm `‖f‖ ^ 2` is the sum of the weighted squared Taylor coefficients. -/
theorem hasSum_norm_sq (f : PolydiscDirichletSpace α) :
    HasSum (fun k : Fin n → ℕ ↦ polydiscDirichletWeight α k * ‖taylorCoeff f k‖ ^ 2)
      (‖f‖ ^ 2) := by
  have h := lp.hasSum_norm (p := (2 : ℝ≥0∞)) (by norm_num) (toLpEquiv α f)
  simp only [ENNReal.toReal_ofNat, Real.rpow_two] at h
  have heq : ‖toLpEquiv α f‖ = ‖f‖ := (toLpEquiv α).norm_map f
  rw [heq] at h
  refine h.congr_fun fun k ↦ ?_
  rw [toLpEquiv_def, norm_mul, mul_pow, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (polydiscDirichletWeight_nonneg α k)]

/-- Exact weighted power-series formula for `‖f‖ ^ 2`. -/
theorem norm_sq_eq_tsum (f : PolydiscDirichletSpace α) :
    ‖f‖ ^ 2 = ∑' k : Fin n → ℕ, polydiscDirichletWeight α k * ‖taylorCoeff f k‖ ^ 2 :=
  (hasSum_norm_sq f).tsum_eq.symm

/-- Exact weighted power-series expansion for `⟪f, g⟫_ℂ`. -/
theorem hasSum_inner (f g : PolydiscDirichletSpace α) :
    HasSum (fun k : Fin n → ℕ ↦
        (polydiscDirichletWeight α k : ℂ) * star (taylorCoeff f k) * taylorCoeff g k)
      ⟪f, g⟫_ℂ := by
  have h : HasSum (fun k : Fin n → ℕ ↦ ⟪toLpEquiv α f k, toLpEquiv α g k⟫_ℂ)
      ⟪toLpEquiv α f, toLpEquiv α g⟫_ℂ :=
    (lp.summable_inner (𝕜 := ℂ) (toLpEquiv α f) (toLpEquiv α g)).hasSum
  have heq : ⟪toLpEquiv α f, toLpEquiv α g⟫_ℂ = ⟪f, g⟫_ℂ := rfl
  rw [heq] at h
  refine h.congr_fun fun k ↦ ?_
  rw [toLpEquiv_def, toLpEquiv_def, RCLike.inner_apply, star_def, map_mul, Complex.conj_ofReal]
  have hsq : (Real.sqrt (polydiscDirichletWeight α k) : ℂ) *
      (Real.sqrt (polydiscDirichletWeight α k) : ℂ) = (polydiscDirichletWeight α k : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (polydiscDirichletWeight_nonneg α k)]
  rw [← hsq, show (starRingEnd ℂ) (taylorCoeff f k) = star (taylorCoeff f k) by rfl]
  ring

/-- Exact weighted power-series formula for `⟪f, g⟫_ℂ`. -/
theorem inner_eq_tsum (f g : PolydiscDirichletSpace α) :
    ⟪f, g⟫_ℂ =
      ∑' k : Fin n → ℕ,
        (polydiscDirichletWeight α k : ℂ) * star (taylorCoeff f k) * taylorCoeff g k :=
  (hasSum_inner f g).tsum_eq.symm

/-- Exact squared norm of `monomial α k`. -/
@[simp, grind =]
theorem norm_monomial_sq (α : Fin n → ℝ) (k : Fin n → ℕ) :
    ‖monomial α k‖ ^ 2 = polydiscDirichletWeight α k := by
  classical
  rw [norm_sq_eq_tsum, tsum_eq_single k (fun m hm ↦ by simp [hm])]
  simp

/-- Exact norm of `monomial α k`. -/
theorem norm_monomial (α : Fin n → ℝ) (k : Fin n → ℕ) :
    ‖monomial α k‖ = Real.sqrt (polydiscDirichletWeight α k) := by
  rw [← norm_monomial_sq α k, Real.sqrt_sq (norm_nonneg _)]

/-- Pairwise orthogonality of monomials in `PolydiscDirichletSpace α`. -/
theorem inner_monomial (α : Fin n → ℝ) (j k : Fin n → ℕ) :
    ⟪monomial α j, monomial α k⟫_ℂ =
      if j = k then (polydiscDirichletWeight α k : ℂ) else 0 := by
  classical
  rw [inner_eq_tsum, tsum_eq_single j (fun m hm ↦ by simp [hm])]
  split_ifs with hjk <;> simp [hjk]

/-- The canonical Hilbert basis of `PolydiscDirichletSpace α` given by normalized monomials. -/
def hilbertBasis (α : Fin n → ℝ) : HilbertBasis (Fin n → ℕ) ℂ (PolydiscDirichletSpace α) :=
  ⟨toLpEquiv α⟩

/-- Explicit formula for the `k`-th vector of `hilbertBasis α`. -/
theorem hilbertBasis_apply (α : Fin n → ℝ) (k : Fin n → ℕ) :
    hilbertBasis α k = ((Real.sqrt (polydiscDirichletWeight α k))⁻¹ : ℂ) • monomial α k := by
  classical
  apply ext_of_taylorCoeff_eq
  intro m
  have h1 : toLpEquiv α (hilbertBasis α k) = lp.single 2 k 1 := (hilbertBasis α).repr_self k
  have hm := congrArg (fun u : lp (fun _ : Fin n → ℕ ↦ ℂ) 2 ↦ u m) h1
  rw [toLpEquiv_def] at hm
  rw [taylorCoeff_smul, taylorCoeff_monomial]
  have hne : (Real.sqrt (polydiscDirichletWeight α m) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (polydiscDirichletWeight_pos α m)).ne'
  by_cases hmk : m = k
  · subst hmk
    rw [lp.single_apply, Pi.single_eq_same] at hm
    simp only [↓reduceIte, mul_one]
    exact eq_inv_of_mul_eq_one_right hm
  · rw [lp.single_apply, Pi.single_eq_of_ne hmk] at hm
    simp only [hmk, ↓reduceIte, mul_zero]
    exact (mul_eq_zero.mp hm).resolve_left hne

/-- Unconditional norm convergence of the Taylor monomial expansion in
`PolydiscDirichletSpace α`. -/
theorem hasSum_taylorCoeff_smul_monomial (f : PolydiscDirichletSpace α) :
    HasSum (fun k : Fin n → ℕ ↦ taylorCoeff f k • monomial α k) f := by
  have h := (hilbertBasis α).hasSum_repr f
  refine h.congr_fun fun k ↦ ?_
  have hrepr : (hilbertBasis α).repr f k =
      (Real.sqrt (polydiscDirichletWeight α k) : ℂ) * taylorCoeff f k := rfl
  rw [hrepr, hilbertBasis_apply, smul_smul]
  have hne : (Real.sqrt (polydiscDirichletWeight α k) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (polydiscDirichletWeight_pos α k)).ne'
  rw [mul_assoc, mul_comm (taylorCoeff f k), ← mul_assoc, mul_inv_cancel₀ hne, one_mul]

/-- The linear span of monomials is dense in `PolydiscDirichletSpace α`. -/
theorem dense_span_monomial (α : Fin n → ℝ) :
    (Submodule.span ℂ (Set.range (monomial α))).topologicalClosure = ⊤ := by
  rw [Submodule.eq_top_iff']
  intro f
  exact mem_closure_of_tendsto f.hasSum_taylorCoeff_smul_monomial
    (Eventually.of_forall fun s ↦ Submodule.sum_mem _ fun k _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩))

end HilbertAPI

end HilbertStructure

/-! ### Section 4: Reproducing Kernel, Point Evaluation, Radial Dilation, and Monotonicity -/

section KernelEvalAndDilation

variable {n : ℕ}

private lemma memℓp_reproducingKernelSeq (α : Fin n → ℝ) {w : Fin n → ℂ}
    (hw : w ∈ unitPolydisc n) :
    Memℓp (fun k : Fin n → ℕ ↦
      ((Real.sqrt (polydiscDirichletWeight α k))⁻¹ : ℂ) * ∏ i, star (w i) ^ k i) 2 := by
  rw [memℓp_gen_iff (by norm_num)]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]
  have hcongr : (fun k : Fin n → ℕ ↦
      ‖((Real.sqrt (polydiscDirichletWeight α k))⁻¹ : ℂ) * ∏ i, star (w i) ^ k i‖ ^ 2) =
      fun k : Fin n → ℕ ↦ ∏ i : Fin n, ((k i : ℝ) + 1) ^ (-α i) * (‖w i‖ ^ 2) ^ (k i) := by
    ext k
    rw [norm_mul, mul_pow, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), inv_pow,
      Real.sq_sqrt (polydiscDirichletWeight_nonneg α k), ← polydiscDirichletWeight_neg,
      polydiscDirichletWeight_def, norm_prod, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    simp only [Pi.neg_apply, norm_pow, norm_star, ← pow_mul, mul_comm (k i) 2]
  rw [hcongr]
  rw [mem_unitPolydisc_iff] at hw
  exact summable_prod_rpow_mul_pow (-α) (fun i ↦ sq_nonneg _) fun i ↦
    (sq_lt_one_iff_abs_lt_one _).mpr (by simpa only [abs_norm] using hw i)

/-- The reproducing kernel `K_w` in `PolydiscDirichletSpace α` at `w` (defined as `0` when
`w ∉ unitPolydisc n`). For `w ∈ unitPolydisc n`, `⟪reproducingKernel α w, f⟫_ℂ = f w`. -/
def reproducingKernel (α : Fin n → ℝ) (w : Fin n → ℂ) : PolydiscDirichletSpace α :=
  by classical exact
    if hw : w ∈ unitPolydisc n then
      (toLpEquiv α).symm ⟨_, memℓp_reproducingKernelSeq α hw⟩
    else 0

/-- Outside `unitPolydisc n`, `reproducingKernel α w = 0`. -/
@[simp, grind =]
theorem reproducingKernel_of_notMem (α : Fin n → ℝ) {w : Fin n → ℂ} (hw : w ∉ unitPolydisc n) :
    reproducingKernel α w = 0 := by
  classical
  dsimp [reproducingKernel]
  split_ifs
  rfl

/-- Taylor coefficients of `reproducingKernel α w` for `w ∈ unitPolydisc n`. -/
@[simp, grind =]
theorem taylorCoeff_reproducingKernel_of_mem (α : Fin n → ℝ) {w : Fin n → ℂ}
    (hw : w ∈ unitPolydisc n) (k : Fin n → ℕ) :
    taylorCoeff (reproducingKernel α w) k =
      (∏ i, star (w i) ^ k i) / (polydiscDirichletWeight α k : ℂ) := by
  classical
  have hker : reproducingKernel α w =
      (toLpEquiv α).symm ⟨_, memℓp_reproducingKernelSeq α hw⟩ := by
    dsimp [reproducingKernel]
    split_ifs
    rfl
  rw [hker, taylorCoeff_toLpEquiv_symm]
  change ((Real.sqrt (polydiscDirichletWeight α k))⁻¹ : ℂ) *
      (((Real.sqrt (polydiscDirichletWeight α k))⁻¹ : ℂ) * ∏ i, star (w i) ^ k i) = _
  have hne : (Real.sqrt (polydiscDirichletWeight α k) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (polydiscDirichletWeight_pos α k)).ne'
  have hw_ne : (polydiscDirichletWeight α k : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (polydiscDirichletWeight_ne_zero α k)
  have hsq : ((Real.sqrt (polydiscDirichletWeight α k) : ℂ) ^ 2) =
      (polydiscDirichletWeight α k : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (polydiscDirichletWeight_nonneg α k)]
  field_simp [hne, hw_ne]
  rw [hsq, mul_comm]

/-- Reproducing property: `⟪reproducingKernel α w, f⟫_ℂ = f w` for `w ∈ unitPolydisc n`. -/
@[simp, grind =]
theorem inner_reproducingKernel_left (α : Fin n → ℝ) {w : Fin n → ℂ} (hw : w ∈ unitPolydisc n)
    (f : PolydiscDirichletSpace α) :
    ⟪reproducingKernel α w, f⟫_ℂ = f w := by
  have hsum := hasSum_inner (reproducingKernel α w) f
  have hterm : (fun k : Fin n → ℕ ↦
      (polydiscDirichletWeight α k : ℂ) * star (taylorCoeff (reproducingKernel α w) k) *
        taylorCoeff f k) =
      fun k : Fin n → ℕ ↦ (∏ i, w i ^ k i) * taylorCoeff f k := by
    ext k
    rw [taylorCoeff_reproducingKernel_of_mem α hw k]
    have hw_ne : (polydiscDirichletWeight α k : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (polydiscDirichletWeight_ne_zero α k)
    simp only [star_div₀, Complex.star_def, map_prod, map_pow, starRingEnd_self_apply,
      Complex.conj_ofReal]
    field_simp [hw_ne]
  rw [hterm] at hsum
  exact hsum.unique (f.hasSum_taylorCoeff_mul_prod_pow hw)

/-- Explicit series formula for `‖reproducingKernel α w‖ ^ 2` when `w ∈ unitPolydisc n`. -/
theorem norm_reproducingKernel_sq (α : Fin n → ℝ) {w : Fin n → ℂ} (hw : w ∈ unitPolydisc n) :
    ‖reproducingKernel α w‖ ^ 2 =
      ∑' k : Fin n → ℕ, (∏ i, ‖w i‖ ^ (2 * k i)) / polydiscDirichletWeight α k := by
  rw [norm_sq_eq_tsum]
  refine tsum_congr fun k ↦ ?_
  rw [taylorCoeff_reproducingKernel_of_mem α hw k, norm_div, div_pow, norm_prod,
    Complex.norm_real, Real.norm_of_nonneg (polydiscDirichletWeight_nonneg α k)]
  have hw_pos := polydiscDirichletWeight_pos α k
  have hnum : (∏ i, ‖star (w i) ^ k i‖) ^ 2 = ∏ i, ‖w i‖ ^ (2 * k i) := by
    rw [← Finset.prod_pow]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [norm_pow, norm_star, ← pow_mul, mul_comm (k i) 2]
  rw [hnum]
  field_simp [hw_pos.ne']

/-- Explicit evaluation formula for `reproducingKernel α w` at `z ∈ unitPolydisc n`. -/
theorem reproducingKernel_apply_of_mem (α : Fin n → ℝ) {z w : Fin n → ℂ}
    (hz : z ∈ unitPolydisc n) (hw : w ∈ unitPolydisc n) :
    reproducingKernel α w z =
      ∑' k : Fin n → ℕ, (∏ i, (z i * star (w i)) ^ k i) / (polydiscDirichletWeight α k : ℂ) := by
  rw [← inner_reproducingKernel_left α hz (reproducingKernel α w), inner_eq_tsum]
  refine tsum_congr fun k ↦ ?_
  rw [taylorCoeff_reproducingKernel_of_mem α hz k, taylorCoeff_reproducingKernel_of_mem α hw k]
  have hw_ne : (polydiscDirichletWeight α k : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (polydiscDirichletWeight_ne_zero α k)
  simp only [star_div₀, Complex.star_def, map_prod, map_pow, starRingEnd_self_apply,
    Complex.conj_ofReal, mul_pow, Finset.prod_mul_distrib]
  field_simp [hw_ne]

/-- Bounded point-evaluation linear functional `f ↦ f z` on `PolydiscDirichletSpace α`. -/
def evalCLM (α : Fin n → ℝ) (z : Fin n → ℂ) : PolydiscDirichletSpace α →L[ℂ] ℂ :=
  by classical exact
    if hz : z ∈ unitPolydisc n then innerSL ℂ (reproducingKernel α z) else 0

@[simp, grind =]
theorem evalCLM_apply (α : Fin n → ℝ) (z : Fin n → ℂ) (f : PolydiscDirichletSpace α) :
    evalCLM α z f = f z := by
  classical
  dsimp [evalCLM]
  split_ifs with hz
  · simp [hz]
  · simp [f.apply_of_notMem hz]

/-- Sharp RKHS point-evaluation bound `‖f z‖ ≤ ‖reproducingKernel α z‖ * ‖f‖`. -/
theorem norm_eval_le_reproducingKernel {α : Fin n → ℝ} (f : PolydiscDirichletSpace α)
    {z : Fin n → ℂ} (hz : z ∈ unitPolydisc n) :
    ‖f z‖ ≤ ‖reproducingKernel α z‖ * ‖f‖ := by
  rw [← inner_reproducingKernel_left α hz f]
  exact norm_inner_le_norm _ _

/-- Uniform pointwise bound on any closed sub-polydisc `‖z i‖ ≤ r < 1`. -/
theorem exists_norm_eval_le_on_closedBall (α : Fin n → ℝ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (f : PolydiscDirichletSpace α) (z : Fin n → ℂ),
      (∀ i, ‖z i‖ ≤ r) → ‖f z‖ ≤ C * ‖f‖ := by
  let S : ℝ := ∑' k : Fin n → ℕ, ∏ i : Fin n, ((k i : ℝ) + 1) ^ (-α i) * (r ^ 2) ^ (k i)
  have hS_sum : Summable fun k : Fin n → ℕ ↦
      ∏ i : Fin n, ((k i : ℝ) + 1) ^ (-α i) * (r ^ 2) ^ (k i) :=
    summable_prod_rpow_mul_pow (-α) (fun _ ↦ sq_nonneg _)
      (fun _ ↦ (sq_lt_one_iff_abs_lt_one _).mpr (by rw [abs_of_nonneg hr0]; exact hr1))
  have hS_pos : 0 < S := by
    have h0 : 0 < ∏ i : Fin n, (((0 : Fin n → ℕ) i : ℝ) + 1) ^ (-α i) *
        (r ^ 2) ^ ((0 : Fin n → ℕ) i) := by simp
    exact h0.trans_le (hS_sum.le_tsum 0 fun k _ ↦
      Finset.prod_nonneg fun i _ ↦ mul_nonneg (Real.rpow_nonneg (by positivity) _)
        (pow_nonneg (sq_nonneg _) _))
  refine ⟨Real.sqrt S, Real.sqrt_pos.mpr hS_pos, fun f z hz ↦ ?_⟩
  have hzd : z ∈ unitPolydisc n := mem_unitPolydisc_iff.mpr fun i ↦ (hz i).trans_lt hr1
  have hterm : ∀ k : Fin n → ℕ,
      (∏ i, ‖z i‖ ^ (2 * k i)) / polydiscDirichletWeight α k ≤
        ∏ i : Fin n, ((k i : ℝ) + 1) ^ (-α i) * (r ^ 2) ^ (k i) := by
    intro k
    rw [div_eq_mul_inv, ← polydiscDirichletWeight_neg, polydiscDirichletWeight_def, mul_comm,
      ← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod₀
      (fun i _ ↦ mul_nonneg (Real.rpow_nonneg (by positivity) _) (pow_nonneg (norm_nonneg _) _))
      fun i _ ↦ ?_
    rw [Pi.neg_apply, pow_mul, mul_le_mul_iff_right₀ (Real.rpow_pos_of_pos (by positivity) _)]
    exact pow_le_pow_left₀ (sq_nonneg _) (pow_le_pow_left₀ (norm_nonneg _) (hz i) 2) (k i)
  have hker : ‖reproducingKernel α z‖ ^ 2 ≤ S := by
    rw [norm_reproducingKernel_sq α hzd]
    exact (Summable.of_nonneg_of_le
      (fun k ↦ div_nonneg (Finset.prod_nonneg fun i _ ↦ pow_nonneg (norm_nonneg _) _)
        (polydiscDirichletWeight_nonneg α k)) hterm hS_sum).tsum_le_tsum hterm hS_sum
  have hsqrt : ‖reproducingKernel α z‖ ≤ Real.sqrt S := by
    rw [← Real.sqrt_sq (norm_nonneg _)]
    exact Real.sqrt_le_sqrt hker
  exact (norm_eval_le_reproducingKernel f hzd).trans
    (mul_le_mul_of_nonneg_right hsqrt (norm_nonneg f))

/-- Uniform pointwise bound on any compact subset of `unitPolydisc n`. -/
theorem exists_norm_eval_le_on_compact (α : Fin n → ℝ) {K : Set (Fin n → ℂ)}
    (hK : IsCompact K) (hKU : K ⊆ unitPolydisc n) :
    ∃ C : ℝ, 0 < C ∧ ∀ (f : PolydiscDirichletSpace α) (z : Fin n → ℂ),
      z ∈ K → ‖f z‖ ≤ C * ‖f‖ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · obtain ⟨C, hC0, hC⟩ := exists_norm_eval_le_on_closedBall α (r := 0) le_rfl zero_lt_one
    exact ⟨C, hC0, fun f z _ ↦ hC f z fun i ↦ Fin.elim0 i⟩
  · rcases K.eq_empty_or_nonempty with rfl | hKne
    · exact ⟨1, zero_lt_one, fun _ _ hz ↦ hz.elim⟩
    · have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
      let φ : (Fin n → ℂ) → ℝ := fun z ↦ Finset.univ.sup' hne fun i ↦ ‖z i‖
      have hφ_cont : Continuous φ :=
        Continuous.finset_sup'_apply hne fun i _ ↦ continuous_norm.comp (continuous_apply i)
      obtain ⟨z₀, hz₀K, hz₀_max⟩ := hK.exists_isMaxOn hKne hφ_cont.continuousOn
      have hr0 : 0 ≤ φ z₀ :=
        (norm_nonneg (z₀ ⟨0, hn⟩)).trans (Finset.le_sup' (fun j ↦ ‖z₀ j‖) (Finset.mem_univ _))
      have hr1 : φ z₀ < 1 :=
        (Finset.sup'_lt_iff hne).mpr fun i _ ↦ (mem_unitPolydisc_iff.mp (hKU hz₀K)) i
      obtain ⟨C, hC0, hC⟩ := exists_norm_eval_le_on_closedBall α hr0 hr1
      refine ⟨C, hC0, fun f z hzK ↦ hC f z fun i ↦ ?_⟩
      exact (Finset.le_sup' (fun j ↦ ‖z j‖) (Finset.mem_univ i)).trans (hz₀_max hzK)

/-- Continuous linear functional extracting the `k`-th origin Taylor coefficient. -/
def taylorCoeffCLM (α : Fin n → ℝ) (k : Fin n → ℕ) : PolydiscDirichletSpace α →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    ({ toFun := fun f ↦ taylorCoeff f k
       map_add' := fun f g ↦ taylorCoeff_add f g k
       map_smul' := fun c f ↦ by simp } :
      PolydiscDirichletSpace α →ₗ[ℂ] ℂ)
    ((polydiscDirichletWeight α k) ^ (-(1 / 2 : ℝ)))
    fun f ↦ by
      have hw := polydiscDirichletWeight_pos α k
      have h1 : polydiscDirichletWeight α k * ‖taylorCoeff f k‖ ^ 2 ≤ ‖f‖ ^ 2 := by
        rw [norm_sq_eq_tsum]
        exact f.summable_weight_mul_sq.le_tsum k fun m _ ↦
          mul_nonneg (polydiscDirichletWeight_nonneg α m) (sq_nonneg _)
      have h2 : ‖taylorCoeff f k‖ ^ 2 ≤
          ((polydiscDirichletWeight α k) ^ (-(1 / 2 : ℝ)) * ‖f‖) ^ 2 := by
        rw [mul_pow, ← Real.rpow_natCast ((polydiscDirichletWeight α k) ^ _),
          ← Real.rpow_mul hw.le, show -(1 / 2 : ℝ) * (2 : ℕ) = -1 by norm_num, Real.rpow_neg_one]
        exact (le_inv_mul_iff₀ hw).mpr h1
      exact (sq_le_sq₀ (norm_nonneg _)
        (mul_nonneg (Real.rpow_nonneg hw.le _) (norm_nonneg f))).mp h2

@[simp, grind =]
theorem taylorCoeffCLM_apply (α : Fin n → ℝ) (k : Fin n → ℕ) (f : PolydiscDirichletSpace α) :
    taylorCoeffCLM α k f = taylorCoeff f k := by rfl

/-- Sharp upper bound on the `k`-th Taylor coefficient functional. -/
theorem norm_taylorCoeffCLM_le (α : Fin n → ℝ) (k : Fin n → ℕ) :
    ‖taylorCoeffCLM α k‖ ≤ (polydiscDirichletWeight α k) ^ (-(1 / 2 : ℝ)) :=
  LinearMap.mkContinuous_norm_le _ (Real.rpow_nonneg (polydiscDirichletWeight_nonneg α k) _) _

@[grind =]
theorem taylorCoeffCLM_monomial (α : Fin n → ℝ) (k m : Fin n → ℕ) :
    taylorCoeffCLM α m (monomial α k) = if m = k then 1 else 0 := by
  rw [taylorCoeffCLM_apply, taylorCoeff_monomial]

private lemma memℓp_radDil (α : Fin n → ℝ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (f : PolydiscDirichletSpace α) :
    Memℓp (fun k : Fin n → ℕ ↦ ((r ^ ∑ i, k i : ℝ) : ℂ) * toLpEquiv α f k) 2 := by
  rw [memℓp_gen_iff (by norm_num)]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, norm_mul, mul_pow]
  have hf2 : Summable fun k : Fin n → ℕ ↦ ‖toLpEquiv α f k‖ ^ 2 := by
    simpa using (lp.memℓp (toLpEquiv α f)).summable (by norm_num)
  refine hf2.of_nonneg_of_le (fun _ ↦ by positivity) fun k ↦ ?_
  have hrpow : ‖((r ^ ∑ i, k i : ℝ) : ℂ)‖ ^ 2 ≤ 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (pow_nonneg hr0 _)]
    exact pow_le_one₀ (pow_nonneg hr0 _) (pow_le_one₀ hr0 hr1)
  exact mul_le_of_le_one_left (sq_nonneg _) hrpow

/-- Radial dilation `f_r(z) = f(r • z)` on `PolydiscDirichletSpace α` for `0 ≤ r ≤ 1`. -/
def radDil (α : Fin n → ℝ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    PolydiscDirichletSpace α →L[ℂ] PolydiscDirichletSpace α :=
  LinearMap.mkContinuous
    ({ toFun := fun f ↦ (toLpEquiv α).symm ⟨_, memℓp_radDil α hr0 hr1 f⟩
       map_add' := fun f g ↦ by
         rw [← map_add]
         congr 1
         apply Subtype.ext
         funext k
         change ((r ^ ∑ i, k i : ℝ) : ℂ) * (toLpEquiv α (f + g) k) =
           ((r ^ ∑ i, k i : ℝ) : ℂ) * (toLpEquiv α f k) +
             ((r ^ ∑ i, k i : ℝ) : ℂ) * (toLpEquiv α g k)
         rw [map_add, lp.coeFn_add, Pi.add_apply, mul_add]
       map_smul' := fun c f ↦ by
         change _ = c • (toLpEquiv α).symm ⟨_, memℓp_radDil α hr0 hr1 f⟩
         rw [← map_smul]
         congr 1
         apply Subtype.ext
         funext k
         change ((r ^ ∑ i, k i : ℝ) : ℂ) * (toLpEquiv α (c • f) k) =
           c * (((r ^ ∑ i, k i : ℝ) : ℂ) * (toLpEquiv α f k))
         rw [map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]; ring } :
      PolydiscDirichletSpace α →ₗ[ℂ] PolydiscDirichletSpace α)
    1
    fun f ↦ by
      rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
      change ‖(toLpEquiv α).symm ⟨_, memℓp_radDil α hr0 hr1 f⟩‖ ^ 2 ≤ ‖f‖ ^ 2
      rw [LinearIsometryEquiv.norm_map, ← (toLpEquiv α).norm_map f]
      have h1 := lp.hasSum_norm (p := (2 : ℝ≥0∞)) (by norm_num)
        (⟨_, memℓp_radDil α hr0 hr1 f⟩ : lp (fun _ : Fin n → ℕ ↦ ℂ) 2)
      have h2 := lp.hasSum_norm (p := (2 : ℝ≥0∞)) (by norm_num) (toLpEquiv α f)
      simp only [ENNReal.toReal_ofNat, Real.rpow_two] at h1 h2
      refine hasSum_le (fun k ↦ ?_) h1 h2
      change ‖((r ^ ∑ i, k i : ℝ) : ℂ) * toLpEquiv α f k‖ ^ 2 ≤ ‖toLpEquiv α f k‖ ^ 2
      rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (pow_nonneg hr0 _)]
      exact mul_le_of_le_one_left (sq_nonneg _)
        (pow_le_one₀ (pow_nonneg hr0 _) (pow_le_one₀ hr0 hr1))

/-- Taylor coefficients of `radDil α hr0 hr1 f` scale by `r ^ ∑ i, k i`. -/
@[simp, grind =]
theorem taylorCoeff_radDil (α : Fin n → ℝ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (f : PolydiscDirichletSpace α) (k : Fin n → ℕ) :
    taylorCoeff (radDil α hr0 hr1 f) k = ((r ^ ∑ i, k i : ℝ) : ℂ) * taylorCoeff f k := by
  have hrad : radDil α hr0 hr1 f = (toLpEquiv α).symm ⟨_, memℓp_radDil α hr0 hr1 f⟩ := by
    rw [radDil, LinearMap.mkContinuous_apply]; rfl
  rw [hrad, taylorCoeff_toLpEquiv_symm]
  change ((Real.sqrt (polydiscDirichletWeight α k))⁻¹ : ℂ) *
      (((r ^ ∑ i, k i : ℝ) : ℂ) * toLpEquiv α f k) = _
  rw [toLpEquiv_def]
  have hne : (Real.sqrt (polydiscDirichletWeight α k) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (polydiscDirichletWeight_pos α k)).ne'
  field_simp [hne]

/-- Evaluation of `radDil α hr0 hr1 f` on `unitPolydisc n` equals `f ((r : ℂ) • z)`. -/
@[simp, grind =]
theorem radDil_apply_of_mem (α : Fin n → ℝ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (f : PolydiscDirichletSpace α) {z : Fin n → ℂ} (hz : z ∈ unitPolydisc n) :
    radDil α hr0 hr1 f z = f ((r : ℂ) • z) := by
  have hrz : (r : ℂ) • z ∈ unitPolydisc n := mem_unitPolydisc_iff.mpr fun i ↦ by
    rw [Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0]
    exact (mul_le_of_le_one_left (norm_nonneg _) hr1).trans_lt (mem_unitPolydisc_iff.mp hz i)
  refine (hasSum_taylorCoeff_mul_prod_pow (radDil α hr0 hr1 f) hz).unique ?_
  refine (hasSum_taylorCoeff_mul_prod_pow f hrz).congr_fun fun k ↦ ?_
  rw [taylorCoeff_radDil]
  have hprod : (∏ i : Fin n, ((r : ℂ) * z i) ^ k i) =
      ((r ^ ∑ i, k i : ℝ) : ℂ) * ∏ i, z i ^ k i := by
    simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Complex.ofReal_pow]
  change (∏ i, z i ^ k i) * (((r ^ ∑ i, k i : ℝ) : ℂ) * taylorCoeff f k) =
    (∏ i, ((r : ℂ) * z i) ^ k i) * taylorCoeff f k
  rw [hprod]; ring

/-- `radDil α hr0 hr1` is a contraction on `PolydiscDirichletSpace α`. -/
theorem norm_radDil_le (α : Fin n → ℝ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (f : PolydiscDirichletSpace α) :
    ‖radDil α hr0 hr1 f‖ ≤ ‖f‖ := by
  simpa only [one_mul] using
    ContinuousLinearMap.le_of_opNorm_le (radDil α hr0 hr1)
      (LinearMap.mkContinuous_norm_le _ zero_le_one _) f

/-- As `r → 1⁻`, `radDil α` converges in norm to `f` in `PolydiscDirichletSpace α`. -/
theorem tendsto_radDil (α : Fin n → ℝ) (f : PolydiscDirichletSpace α) :
    Tendsto (fun r : ℝ ↦ if h : r ∈ Icc (0 : ℝ) 1 then radDil α h.1 h.2 f else f)
      (𝓝[<] (1 : ℝ)) (𝓝 f) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  let g : ℝ → PolydiscDirichletSpace α :=
    fun r ↦ if h : r ∈ Icc (0 : ℝ) 1 then radDil α h.1 h.2 f else f
  have hnorm_sq : Tendsto (fun r : ℝ ↦ ‖g r - f‖ ^ 2) (𝓝[<] (1 : ℝ)) (𝓝 0) := by
    have hcoeff : ∀ r : ℝ, ∀ hr : r ∈ Icc (0 : ℝ) 1, ∀ k : Fin n → ℕ,
        polydiscDirichletWeight α k * ‖taylorCoeff (g r - f) k‖ ^ 2 =
          ((1 - r ^ ∑ i, k i) ^ 2) * (polydiscDirichletWeight α k * ‖taylorCoeff f k‖ ^ 2) :=
      fun r hr k ↦ by
        have hgr : g r = radDil α hr.1 hr.2 f := by
          dsimp [g]; split_ifs; rfl
        rw [hgr, taylorCoeff_sub, taylorCoeff_radDil,
          show ((r ^ ∑ i, k i : ℝ) : ℂ) * taylorCoeff f k - taylorCoeff f k =
            (((r ^ ∑ i, k i - 1 : ℝ) : ℂ)) * taylorCoeff f k by push_cast; ring,
          norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
          show (r ^ ∑ i, k i - 1) ^ 2 = (1 - r ^ ∑ i, k i) ^ 2 by ring]
        ring
    have hdom : Tendsto (fun r : ℝ ↦ ∑' k : Fin n → ℕ,
        polydiscDirichletWeight α k * ‖taylorCoeff (g r - f) k‖ ^ 2)
        (𝓝[<] (1 : ℝ)) (𝓝 (∑' _ : Fin n → ℕ, (0 : ℝ))) := by
      refine tendsto_tsum_of_dominated_convergence
        (bound := fun k ↦ polydiscDirichletWeight α k * ‖taylorCoeff f k‖ ^ 2)
        f.summable_weight_mul_sq ?_ ?_
      · intro k
        have hlim_pow : Tendsto (fun r : ℝ ↦ (1 - r ^ ∑ i, k i) ^ 2) (𝓝[<] (1 : ℝ)) (𝓝 0) := by
          have hc : Continuous (fun r : ℝ ↦ (1 - r ^ ∑ i, k i) ^ 2) := by fun_prop
          have h1 := (hc.continuousAt (x := (1 : ℝ))).tendsto.mono_left
            (nhdsWithin_le_nhds (s := Iio 1))
          simpa using h1
        have hmul := hlim_pow.mul_const (polydiscDirichletWeight α k * ‖taylorCoeff f k‖ ^ 2)
        rw [zero_mul] at hmul
        refine hmul.congr' ?_
        filter_upwards [Ico_mem_nhdsLT zero_lt_one] with r hr
        exact (hcoeff r ⟨hr.1, hr.2.le⟩ k).symm
      · filter_upwards [Ico_mem_nhdsLT zero_lt_one] with r hr k
        rw [hcoeff r ⟨hr.1, hr.2.le⟩ k, Real.norm_of_nonneg (mul_nonneg (sq_nonneg _)
          (mul_nonneg (polydiscDirichletWeight_nonneg α k) (sq_nonneg _)))]
        have h1r : (1 - r ^ ∑ i, k i) ^ 2 ≤ 1 := by
          have h0 : 0 ≤ r ^ ∑ i, k i := pow_nonneg hr.1 _
          have h1 : r ^ ∑ i, k i ≤ 1 := pow_le_one₀ hr.1 hr.2.le
          nlinarith
        exact mul_le_of_le_one_left
          (mul_nonneg (polydiscDirichletWeight_nonneg α k) (sq_nonneg _)) h1r
    simpa only [← norm_sq_eq_tsum, tsum_zero] using hdom
  filter_upwards [hnorm_sq (Iio_mem_nhds (sq_pos_of_pos hε))] with r hr
  rw [dist_eq_norm]
  exact lt_of_pow_lt_pow_left₀ 2 hε.le hr

/-- If `∀ i, α i ≤ β i`, weighted summability at `β` implies weighted summability at `α`. -/
theorem summable_weight_mul_sq_of_le {α β : Fin n → ℝ} (h : ∀ i, α i ≤ β i)
    {f : (Fin n → ℂ) → ℂ}
    (hs : Summable fun k : Fin n → ℕ ↦
      polydiscDirichletWeight β k * ‖holomorphicTaylorCoeff f 0 k‖ ^ 2) :
    Summable fun k : Fin n → ℕ ↦
      polydiscDirichletWeight α k * ‖holomorphicTaylorCoeff f 0 k‖ ^ 2 :=
  hs.of_nonneg_of_le
    (fun k ↦ mul_nonneg (polydiscDirichletWeight_nonneg α k) (sq_nonneg _))
    (fun k ↦ mul_le_mul_of_nonneg_right (polydiscDirichletWeight_mono h k) (sq_nonneg _))

/-- Continuous linear inclusion $\mathcal{D}_{\overline{\beta}} \hookrightarrow
\mathcal{D}_{\overline{\alpha}}$ whenever $\alpha_i \le \beta_i$ for all $i$. -/
def inclusion {α β : Fin n → ℝ} (h : ∀ i, α i ≤ β i) :
    PolydiscDirichletSpace β →L[ℂ] PolydiscDirichletSpace α :=
  LinearMap.mkContinuous
    ({ toFun := fun f ↦
         ⟨f, f.differentiableOn, summable_weight_mul_sq_of_le h f.summable_weight_mul_sq,
           fun _ hz ↦ f.apply_of_notMem hz⟩
       map_add' := fun _ _ ↦ rfl
       map_smul' := fun _ _ ↦ rfl } :
      PolydiscDirichletSpace β →ₗ[ℂ] PolydiscDirichletSpace α)
    1
    fun f ↦ by
      rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
      let g : PolydiscDirichletSpace α :=
        ⟨f, f.differentiableOn, summable_weight_mul_sq_of_le h f.summable_weight_mul_sq,
          fun _ hz ↦ f.apply_of_notMem hz⟩
      change ‖g‖ ^ 2 ≤ ‖f‖ ^ 2
      rw [norm_sq_eq_tsum g, norm_sq_eq_tsum f]
      exact (summable_weight_mul_sq_of_le h f.summable_weight_mul_sq).tsum_le_tsum
        (fun k ↦ mul_le_mul_of_nonneg_right (polydiscDirichletWeight_mono h k) (sq_nonneg _))
        f.summable_weight_mul_sq

@[simp, grind =]
theorem inclusion_apply {α β : Fin n → ℝ} (h : ∀ i, α i ≤ β i)
    (f : PolydiscDirichletSpace β) (z : Fin n → ℂ) :
    inclusion h f z = f z := by rfl

/-- `PolydiscDirichletSpace.inclusion` has norm at most `1`. -/
theorem norm_inclusion_le {α β : Fin n → ℝ} (h : ∀ i, α i ≤ β i) :
    ‖inclusion h‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- Norm contraction `‖inclusion h f‖ ≤ ‖f‖`. -/
theorem norm_inclusion_apply_le {α β : Fin n → ℝ} (h : ∀ i, α i ≤ β i)
    (f : PolydiscDirichletSpace β) :
    ‖inclusion h f‖ ≤ ‖f‖ := by
  simpa only [one_mul] using
    ContinuousLinearMap.le_of_opNorm_le (inclusion h) (norm_inclusion_le h) f

/-- `PolydiscDirichletSpace.inclusion` is injective. -/
theorem inclusion_injective {α β : Fin n → ℝ} (h : ∀ i, α i ≤ β i) :
    Function.Injective (inclusion h) := fun _ _ hfg ↦ by
  ext z hz; simpa only [inclusion_apply] using congrArg (fun u : PolydiscDirichletSpace α ↦ u z) hfg

end KernelEvalAndDilation

end PolydiscDirichletSpace

end Complex
