module

public import PaperLib.Analysis.Complex.LogarithmicPotential.Energy
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import PaperLib.Analysis.Complex.LogarithmicPotential.Extended
import PaperLib.Analysis.Complex.LogarithmicPotential.SpecialMeasures
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.MeasureTheory.Measure.LowerSemicontinuousLintegral
import TauCeti.Probability.Distributions.Uniform.Basic

/-!
# Quantized Node Lattices, Constrained Coulomb Equilibrium, and Discrete Coulomb Kernels

This module develops under standard Lean axioms the discrete counterpart of varying orthogonal
polynomial ensembles:

1. **Analytic quantized node densities and midpoint lattices**: quantized node densities on
   $[0, 1]$ (`MeasureTheory.IsQuantizedNodeDensity`) admitting holomorphic extensions to open
   neighborhoods of $[0, 1] \subset \mathbb{C}$, the midpoint quantization condition
   $\int_0^{x_j^{(N)}} \rho(t)\,\mathrm{d}t = \frac{2j + 1}{2N}$
   (`MeasureTheory.IsMidpointQuantizedNode`), existence, uniqueness, strict $(0, 1)$ interiority,
   strict monotonicity, exact cardinality $|\Lambda_N(\rho)| = N$ of the quantized node set
   (`MeasureTheory.quantizedNodeFinset`), and the explicit uniform density benchmark $\rho \equiv 1$
   with $x_j^{(N)} = \frac{2j + 1}{2N}$.
2. **Constrained discrete Coulomb equilibrium**: $(\beta, \rho)$-constrained admissible probability
   measures (`MeasureTheory.IsConstrainedCoulombAdmissible`) satisfying
   $\mu \le \beta^{-1} \rho(x)\mathbf{1}_{[0, 1]}(x)\,\mathrm{d}x$, the constrained Coulomb energy
   functional (`MeasureTheory.constrainedCoulombEnergy`), existence and uniqueness of the global
   minimizer for $\beta \in (0, 1)$ and continuous $V$ on $[0, 1]$ together with an explicit
   measurable equilibrium density $0 \le \kappa_V(x) \le \rho(x)/\beta$, emptiness of the
   admissible class for $\beta > 1$, and the exact uniform equilibrium witness at $\beta = 1/2$,
   $\rho \equiv 1$, and constant external field $V \equiv c$.
3. **Discrete orthogonal polynomials and discrete Coulomb correlation kernels**: discrete
   Gram--Schmidt monic orthogonal polynomials (`Polynomial.discreteGramSchmidtMonicPoly`), squared
   norms (`Polynomial.discreteGramSchmidtNormSq`), and $n$-particle discrete Coulomb kernels
   (`Polynomial.discreteCoulombKernel`) on finite node sets $\Lambda \subset \mathbb{R}$, with
   support vanishing, symmetry, diagonal nonnegativity, Cauchy--Schwarz, discrete orthogonality for
   $n \le |\Lambda|$ under positive weights, polynomial reproduction, $\ell^2(\Lambda)$ projection
   idempotence, trace $\sum_{x \in \Lambda} \mathsf{k}(x, x) = n$, and the Pauli exclusion /
   diagonal contraction bound $0 \le \mathsf{k}(x, x) \le 1$.

## Main declarations

* `MeasureTheory.IsQuantizedNodeDensity`, `MeasureTheory.IsMidpointQuantizedNode`,
  `MeasureTheory.existsUnique_midpointQuantizedNode`, `MeasureTheory.quantizedNode`,
  `MeasureTheory.quantizedNode_mem_Ioo`, `MeasureTheory.strictMono_quantizedNode`,
  `MeasureTheory.quantizedNodeFinset`, `MeasureTheory.card_quantizedNodeFinset`,
  `MeasureTheory.isQuantizedNodeDensity_const_one`, `MeasureTheory.quantizedNode_const_one`.
* `MeasureTheory.quantizedNodeMeasure`, `MeasureTheory.IsConstrainedCoulombAdmissible`,
  `MeasureTheory.constrainedCoulombEnergy`,
  `MeasureTheory.exists_unique_constrainedCoulombEquilibrium`,
  `MeasureTheory.not_exists_isConstrainedCoulombAdmissible_of_one_lt`,
  `MeasureTheory.constrainedCoulombEquilibrium_const_half_one`.
* `Polynomial.discreteGramSchmidtMonicPoly`, `Polynomial.discreteGramSchmidtNormSq`,
  `Polynomial.discreteCoulombKernel`, `Polynomial.discreteCoulombKernel_symm`,
  `Polynomial.discreteCoulombKernel_diag_nonneg`, `Polynomial.abs_discreteCoulombKernel_le`,
  `Polynomial.sum_discreteGramSchmidtMonicPoly_mul`,
  `Polynomial.sum_discreteCoulombKernel_mul_sqrt_eval`,
  `Polynomial.sum_discreteCoulombKernel_mul_self`, `Polynomial.sum_discreteCoulombKernel_diag`,
  `Polynomial.discreteCoulombKernel_diag_le_one`.
-/

@[expose] public section

noncomputable section

open Filter Finset MeasureTheory Metric Set TauCeti.Probability Topology
open scoped BigOperators BoundedContinuousFunction ENNReal NNReal Polynomial

/-! ### Part 1: Analytic Quantized Node Densities and Midpoint Lattices -/

namespace MeasureTheory

/-- A function `ρ : ℝ → ℝ` is a *quantized node density* on `[0, 1]` if `ρ` is continuous and
strictly positive on `[0, 1]`, normalized by `∫ x in 0..1, ρ x = 1`, and extends holomorphically
to an open neighborhood `U ⊆ ℂ` containing the embedded segment `[0, 1]`. -/
def IsQuantizedNodeDensity (ρ : ℝ → ℝ) : Prop :=
  ContinuousOn ρ (Icc 0 1) ∧
    (∀ x ∈ Icc (0 : ℝ) 1, 0 < ρ x) ∧
    (∫ x in (0 : ℝ)..1, ρ x = 1) ∧
    ∃ (U : Set ℂ) (ρℂ : ℂ → ℂ),
      IsOpen U ∧ (∀ x ∈ Icc (0 : ℝ) 1, (x : ℂ) ∈ U) ∧ DifferentiableOn ℂ ρℂ U ∧
      ∀ x ∈ Icc (0 : ℝ) 1, ρℂ (x : ℂ) = (ρ x : ℂ)

/-- Definitional unfolding of `MeasureTheory.IsQuantizedNodeDensity`. -/
theorem isQuantizedNodeDensity_def (ρ : ℝ → ℝ) :
    IsQuantizedNodeDensity ρ =
      (ContinuousOn ρ (Icc 0 1) ∧
        (∀ x ∈ Icc (0 : ℝ) 1, 0 < ρ x) ∧
        (∫ x in (0 : ℝ)..1, ρ x = 1) ∧
        ∃ (U : Set ℂ) (ρℂ : ℂ → ℂ),
          IsOpen U ∧ (∀ x ∈ Icc (0 : ℝ) 1, (x : ℂ) ∈ U) ∧ DifferentiableOn ℂ ρℂ U ∧
          ∀ x ∈ Icc (0 : ℝ) 1, ρℂ (x : ℂ) = (ρ x : ℂ)) := rfl

/-- Logical characterization of `MeasureTheory.IsQuantizedNodeDensity`. -/
@[simp, grind =] theorem isQuantizedNodeDensity_iff {ρ : ℝ → ℝ} :
    IsQuantizedNodeDensity ρ ↔
      ContinuousOn ρ (Icc 0 1) ∧
        (∀ x ∈ Icc (0 : ℝ) 1, 0 < ρ x) ∧
        (∫ x in (0 : ℝ)..1, ρ x = 1) ∧
        ∃ (U : Set ℂ) (ρℂ : ℂ → ℂ),
          IsOpen U ∧ (∀ x ∈ Icc (0 : ℝ) 1, (x : ℂ) ∈ U) ∧ DifferentiableOn ℂ ρℂ U ∧
          ∀ x ∈ Icc (0 : ℝ) 1, ρℂ (x : ℂ) = (ρ x : ℂ) := Iff.rfl

/-- A point `x : ℝ` satisfies the *midpoint quantization rule* for density `ρ`, lattice size `N`,
and index `j` if `x ∈ [0, 1]` and `∫ t in 0..x, ρ t = (2 * j + 1) / (2 * N)`. -/
def IsMidpointQuantizedNode (ρ : ℝ → ℝ) (N j : ℕ) (x : ℝ) : Prop :=
  x ∈ Icc (0 : ℝ) 1 ∧ ∫ t in (0 : ℝ)..x, ρ t = ((2 * j + 1 : ℕ) : ℝ) / (2 * (N : ℝ))

/-- Definitional unfolding of `MeasureTheory.IsMidpointQuantizedNode`. -/
theorem isMidpointQuantizedNode_def (ρ : ℝ → ℝ) (N j : ℕ) (x : ℝ) :
    IsMidpointQuantizedNode ρ N j x =
      (x ∈ Icc (0 : ℝ) 1 ∧
        ∫ t in (0 : ℝ)..x, ρ t = ((2 * j + 1 : ℕ) : ℝ) / (2 * (N : ℝ))) := rfl

/-- Logical characterization of `MeasureTheory.IsMidpointQuantizedNode`. -/
@[simp, grind =] theorem isMidpointQuantizedNode_iff {ρ : ℝ → ℝ} {N j : ℕ} {x : ℝ} :
    IsMidpointQuantizedNode ρ N j x ↔
      x ∈ Icc (0 : ℝ) 1 ∧ ∫ t in (0 : ℝ)..x, ρ t = ((2 * j + 1 : ℕ) : ℝ) / (2 * (N : ℝ)) :=
  Iff.rfl

private lemma strictMonoOn_cdf_of_isQuantizedNodeDensity {ρ : ℝ → ℝ}
    (hρ : IsQuantizedNodeDensity ρ) :
    StrictMonoOn (fun x : ℝ ↦ ∫ t in (0 : ℝ)..x, ρ t) (Icc 0 1) := by
  intro a ha b hb hab
  have hint_0a : IntervalIntegrable ρ volume 0 a :=
    (hρ.1.mono (Icc_subset_Icc_right ha.2)).intervalIntegrable_of_Icc ha.1
  have hint_ab : IntervalIntegrable ρ volume a b :=
    (hρ.1.mono (Icc_subset_Icc ha.1 hb.2)).intervalIntegrable_of_Icc hab.le
  have hpos : 0 < ∫ t in a..b, ρ t :=
    intervalIntegral.integral_pos hab (hρ.1.mono (Icc_subset_Icc ha.1 hb.2))
      (fun t ht ↦ (hρ.2.1 t ⟨ha.1.trans ht.1.le, ht.2.trans hb.2⟩).le)
      ⟨a, left_mem_Icc.mpr hab.le, hρ.2.1 a ha⟩
  have hadd := intervalIntegral.integral_add_adjacent_intervals hint_0a hint_ab
  dsimp only; linarith

private lemma continuousOn_cdf_of_isQuantizedNodeDensity {ρ : ℝ → ℝ}
    (hρ : IsQuantizedNodeDensity ρ) :
    ContinuousOn (fun x : ℝ ↦ ∫ t in (0 : ℝ)..x, ρ t) (Icc 0 1) := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hρ.1
  refine continuousOn_iff_continuous_domRestrict.mpr
    (continuous_iff_continuousAt.mpr fun x₀ ↦ ?_)
  rw [ContinuousAt]
  intro U hU
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hU
  let δ : ℝ := ε / (max M 1)
  have hM1 : 0 < max M 1 := lt_of_lt_of_le one_pos (le_max_right M 1)
  have hδ : 0 < δ := div_pos hε hM1
  refine Metric.mem_nhds_iff.mpr ⟨δ, hδ, fun y hy ↦ hball ?_⟩
  rw [Metric.mem_ball, Real.dist_eq]
  have hy_d : |y.1 - x₀.1| < δ := by simpa [Subtype.dist_eq, Real.dist_eq] using hy
  have hint_0x : IntervalIntegrable ρ volume 0 x₀.1 :=
    (hρ.1.mono (Icc_subset_Icc_right x₀.2.2)).intervalIntegrable_of_Icc x₀.2.1
  have hint_xy : IntervalIntegrable ρ volume x₀.1 y.1 := by
    rw [intervalIntegrable_iff]
    exact (hρ.1.mono (uIcc_subset_Icc x₀.2 y.2)).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hdiff : (∫ t in (0 : ℝ)..y.1, ρ t) - (∫ t in (0 : ℝ)..x₀.1, ρ t) =
      ∫ t in x₀.1..y.1, ρ t := by
    linarith [intervalIntegral.integral_add_adjacent_intervals hint_0x hint_xy]
  change |(∫ t in (0 : ℝ)..y.1, ρ t) - ∫ t in (0 : ℝ)..x₀.1, ρ t| < ε
  rw [hdiff, ← Real.norm_eq_abs]
  calc ‖∫ t in x₀.1..y.1, ρ t‖
      ≤ max M 1 * |y.1 - x₀.1| := by
        refine intervalIntegral.norm_integral_le_of_norm_le_const fun t ht ↦ ?_
        have ht_Icc : t ∈ Icc (0 : ℝ) 1 :=
          uIoc_subset_uIcc.trans (uIcc_subset_Icc x₀.2 y.2) ht
        exact (hM t ht_Icc).trans (le_max_left M 1)
    _ < max M 1 * δ := mul_lt_mul_of_pos_left hy_d hM1
    _ = ε := mul_div_cancel₀ ε hM1.ne'

/-- Existence and uniqueness of the midpoint quantized node `x ∈ [0, 1]` for every `j < N`. -/
theorem existsUnique_midpointQuantizedNode {ρ : ℝ → ℝ} (hρ : IsQuantizedNodeDensity ρ)
    {N j : ℕ} (hj : j < N) :
    ∃! x : ℝ, IsMidpointQuantizedNode ρ N j x := by
  have hN_pos : 0 < N := Nat.zero_lt_of_lt hj
  have hN_real : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
  set q : ℝ := ((2 * j + 1 : ℕ) : ℝ) / (2 * (N : ℝ))
  have hq_mem : q ∈ Icc (∫ t in (0 : ℝ)..0, ρ t) (∫ t in (0 : ℝ)..1, ρ t) := by
    rw [intervalIntegral.integral_same, hρ.2.2.1]
    have hnum_le : ((2 * j + 1 : ℕ) : ℝ) ≤ 2 * (N : ℝ) := by
      exact_mod_cast (by omega : 2 * j + 1 ≤ 2 * N)
    exact ⟨by positivity, (div_le_one (by positivity)).mpr hnum_le⟩
  obtain ⟨x, hx_Icc, hx_eq⟩ := intermediate_value_Icc zero_le_one
    (continuousOn_cdf_of_isQuantizedNodeDensity hρ) hq_mem
  refine ⟨x, ⟨hx_Icc, hx_eq⟩, fun y hy ↦ ?_⟩
  exact (strictMonoOn_cdf_of_isQuantizedNodeDensity hρ).injOn hy.1 hx_Icc (hy.2.trans hx_eq.symm)

/-- The `j`-th midpoint quantized node `x_j^{(N)}` of a density `ρ` at lattice size `N` (equal to
`0` outside the valid index range `j < N` or when no midpoint solution exists). -/
def quantizedNode (ρ : ℝ → ℝ) (N j : ℕ) : ℝ := by
  classical exact if h : ∃ x : ℝ, IsMidpointQuantizedNode ρ N j x then h.choose else 0

/-- Definitional unfolding of `MeasureTheory.quantizedNode`. -/
theorem quantizedNode_def (ρ : ℝ → ℝ) (N j : ℕ) :
    quantizedNode ρ N j =
      @dite ℝ (∃ x : ℝ, IsMidpointQuantizedNode ρ N j x) (Classical.propDecidable _)
        (fun h ↦ h.choose) (fun _ ↦ 0) := rfl

/-- For any quantized node density `ρ` and `j < N`, `quantizedNode ρ N j` satisfies the midpoint
quantization rule. -/
theorem isMidpointQuantizedNode_quantizedNode {ρ : ℝ → ℝ} (hρ : IsQuantizedNodeDensity ρ)
    {N j : ℕ} (hj : j < N) :
    IsMidpointQuantizedNode ρ N j (quantizedNode ρ N j) := by
  classical
  obtain ⟨x, hx, _⟩ := existsUnique_midpointQuantizedNode hρ hj
  have hex : ∃ y : ℝ, IsMidpointQuantizedNode ρ N j y := ⟨x, hx⟩
  simp only [quantizedNode_def, hex, ↓reduceDIte]
  exact hex.choose_spec

/-- Uniqueness characterization: for `j < N`,
`IsMidpointQuantizedNode ρ N j x ↔ x = quantizedNode ρ N j`. -/
theorem isMidpointQuantizedNode_iff_eq_quantizedNode {ρ : ℝ → ℝ} (hρ : IsQuantizedNodeDensity ρ)
    {N j : ℕ} (hj : j < N) {x : ℝ} :
    IsMidpointQuantizedNode ρ N j x ↔ x = quantizedNode ρ N j := by
  obtain ⟨x₀, hx₀, huniq⟩ := existsUnique_midpointQuantizedNode hρ hj
  have hq := isMidpointQuantizedNode_quantizedNode hρ hj
  exact ⟨fun hx ↦ (huniq x hx).trans (huniq _ hq).symm, fun h ↦ h ▸ hq⟩

/-- Every midpoint quantized node `quantizedNode ρ N j` (`j < N`) lies strictly in `(0, 1)`. -/
theorem quantizedNode_mem_Ioo {ρ : ℝ → ℝ} (hρ : IsQuantizedNodeDensity ρ)
    {N j : ℕ} (hj : j < N) :
    quantizedNode ρ N j ∈ Ioo (0 : ℝ) 1 := by
  have hq := isMidpointQuantizedNode_quantizedNode hρ hj
  have hN_pos : (0 : ℝ) < 2 * (N : ℝ) := by
    have : 0 < N := Nat.zero_lt_of_lt hj; positivity
  refine ⟨lt_of_le_of_ne hq.1.1 fun h0 ↦ ?_, lt_of_le_of_ne hq.1.2 fun h1 ↦ ?_⟩
  · have hint := hq.2
    rw [← h0, intervalIntegral.integral_same] at hint
    have hpos : (0 : ℝ) < ((2 * j + 1 : ℕ) : ℝ) / (2 * (N : ℝ)) := by positivity
    linarith
  · have hint := hq.2
    rw [h1, hρ.2.2.1] at hint
    have hlt : ((2 * j + 1 : ℕ) : ℝ) / (2 * (N : ℝ)) < 1 := by
      rw [div_lt_one hN_pos]
      exact_mod_cast (by omega : 2 * j + 1 < 2 * N)
    linarith

/-- Strict monotonicity of the quantized nodes `j ↦ quantizedNode ρ N j` on `Fin N`. -/
theorem strictMono_quantizedNode {ρ : ℝ → ℝ} (hρ : IsQuantizedNodeDensity ρ) (N : ℕ) :
    StrictMono (fun j : Fin N ↦ quantizedNode ρ N j.val) := by
  intro i j hij
  have hi := isMidpointQuantizedNode_quantizedNode hρ i.isLt
  have hj := isMidpointQuantizedNode_quantizedNode hρ j.isLt
  have hN_pos : (0 : ℝ) < 2 * (N : ℝ) := by
    have : 0 < N := Nat.zero_lt_of_lt j.isLt; positivity
  have hcdf_lt : (∫ t in (0 : ℝ)..quantizedNode ρ N i.val, ρ t) <
      ∫ t in (0 : ℝ)..quantizedNode ρ N j.val, ρ t := by
    rw [hi.2, hj.2]
    refine div_lt_div_of_pos_right ?_ hN_pos
    exact_mod_cast (by omega : 2 * i.val + 1 < 2 * j.val + 1)
  by_contra hle; push Not at hle
  rcases eq_or_lt_of_le hle with heq | hlt
  · rw [heq] at hcdf_lt; exact lt_irrefl _ hcdf_lt
  · exact absurd (strictMonoOn_cdf_of_isQuantizedNodeDensity hρ hj.1 hi.1 hlt)
      (not_lt.mpr hcdf_lt.le)

/-- The finite `N`-point midpoint quantized node set `Λ_N(ρ) = {x_0^{(N)}, …, x_{N-1}^{(N)}}`. -/
def quantizedNodeFinset (ρ : ℝ → ℝ) (N : ℕ) : Finset ℝ :=
  (Finset.univ : Finset (Fin N)).image (fun j : Fin N ↦ quantizedNode ρ N j.val)

/-- Definitional unfolding of `MeasureTheory.quantizedNodeFinset`. -/
theorem quantizedNodeFinset_def (ρ : ℝ → ℝ) (N : ℕ) :
    quantizedNodeFinset ρ N =
      (Finset.univ : Finset (Fin N)).image (fun j : Fin N ↦ quantizedNode ρ N j.val) := rfl

/-- Exact cardinality `|Λ_N(ρ)| = N` for any quantized node density `ρ`. -/
@[grind =] theorem card_quantizedNodeFinset {ρ : ℝ → ℝ} (hρ : IsQuantizedNodeDensity ρ)
    (N : ℕ) :
    (quantizedNodeFinset ρ N).card = N := by
  rw [quantizedNodeFinset_def,
    Finset.card_image_of_injective _ (strictMono_quantizedNode hρ N).injective,
    Finset.card_univ, Fintype.card_fin]

/-- Every node in `quantizedNodeFinset ρ N` lies strictly in `(0, 1)`. -/
theorem quantizedNodeFinset_subset_Ioo {ρ : ℝ → ℝ} (hρ : IsQuantizedNodeDensity ρ) (N : ℕ) :
    (quantizedNodeFinset ρ N : Set ℝ) ⊆ Ioo 0 1 := by
  intro x hx
  rw [quantizedNodeFinset_def, Finset.coe_image, Set.mem_image] at hx
  obtain ⟨j, _, rfl⟩ := hx
  exact quantizedNode_mem_Ioo hρ j.isLt

/-- The constant function `ρ = 1` is a quantized node density on `[0, 1]`. -/
theorem isQuantizedNodeDensity_const_one : IsQuantizedNodeDensity (fun _ : ℝ ↦ (1 : ℝ)) := by
  refine ⟨continuousOn_const, fun _ _ ↦ one_pos, by simp,
    Set.univ, fun _ : ℂ ↦ (1 : ℂ), isOpen_univ, fun _ _ ↦ trivial, differentiableOn_const 1,
    fun _ _ ↦ by simp⟩

/-- Explicit midpoint nodes for the uniform density `ρ = 1`:
`quantizedNode (fun _ ↦ 1) N j = (2 * j + 1) / (2 * N)` for all `j < N`. -/
theorem quantizedNode_const_one {N j : ℕ} (hj : j < N) :
    quantizedNode (fun _ : ℝ ↦ (1 : ℝ)) N j = ((2 * j + 1 : ℕ) : ℝ) / (2 * (N : ℝ)) := by
  symm
  rw [← isMidpointQuantizedNode_iff_eq_quantizedNode isQuantizedNodeDensity_const_one hj]
  have hN_pos : (0 : ℝ) < 2 * (N : ℝ) := by
    have : 0 < N := Nat.zero_lt_of_lt hj; positivity
  refine ⟨⟨by positivity,
    (div_le_one hN_pos).mpr (by exact_mod_cast (by omega : 2 * j + 1 ≤ 2 * N))⟩, by simp⟩

/-! ### Part 2: Constrained Admissible Measures and Discrete Coulomb Equilibrium -/

/-- The node density measure `dν_ρ(x) = ρ(x) 1_{[0, 1]}(x) dx` on `ℝ`. -/
def quantizedNodeMeasure (ρ : ℝ → ℝ) : Measure ℝ :=
  (volume.restrict (Icc (0 : ℝ) 1)).withDensity (fun x ↦ ENNReal.ofReal (ρ x))

/-- Definitional unfolding of `MeasureTheory.quantizedNodeMeasure`. -/
theorem quantizedNodeMeasure_def (ρ : ℝ → ℝ) :
    quantizedNodeMeasure ρ =
      (volume.restrict (Icc (0 : ℝ) 1)).withDensity (fun x ↦ ENNReal.ofReal (ρ x)) := rfl

/-- A Borel measure `μ` on `ℝ` is *(β, ρ)-constrained admissible* if `μ` is a probability measure
satisfying the Pauli upper-density constraint
`μ ≤ ENNReal.ofReal (β⁻¹) • quantizedNodeMeasure ρ`. -/
def IsConstrainedCoulombAdmissible (β : ℝ) (ρ : ℝ → ℝ) (μ : Measure ℝ) : Prop :=
  IsProbabilityMeasure μ ∧ μ ≤ ENNReal.ofReal (β⁻¹) • quantizedNodeMeasure ρ

/-- Definitional unfolding of `MeasureTheory.IsConstrainedCoulombAdmissible`. -/
theorem isConstrainedCoulombAdmissible_def (β : ℝ) (ρ : ℝ → ℝ) (μ : Measure ℝ) :
    IsConstrainedCoulombAdmissible β ρ μ =
      (IsProbabilityMeasure μ ∧ μ ≤ ENNReal.ofReal (β⁻¹) • quantizedNodeMeasure ρ) := rfl

/-- Logical characterization of `MeasureTheory.IsConstrainedCoulombAdmissible`. -/
@[simp, grind =] theorem isConstrainedCoulombAdmissible_iff {β : ℝ} {ρ : ℝ → ℝ} {μ : Measure ℝ} :
    IsConstrainedCoulombAdmissible β ρ μ ↔
      IsProbabilityMeasure μ ∧ μ ≤ ENNReal.ofReal (β⁻¹) • quantizedNodeMeasure ρ := Iff.rfl

/-- The constrained discrete Coulomb energy functional
`ℰ_{β, V, ρ}(μ) = I(μ) + β⁻¹ ∫ (V(x) - U^{ν_ρ}(x)) dμ(x)`. -/
def constrainedCoulombEnergy (β : ℝ) (V ρ : ℝ → ℝ) (μ : Measure ℝ) : ℝ :=
  logEnergy μ + β⁻¹ * ∫ x : ℝ, (V x - logPotential (quantizedNodeMeasure ρ) (x : ℂ)) ∂μ

/-- Definitional unfolding of `MeasureTheory.constrainedCoulombEnergy`. -/
theorem constrainedCoulombEnergy_def (β : ℝ) (V ρ : ℝ → ℝ) (μ : Measure ℝ) :
    constrainedCoulombEnergy β V ρ μ =
      logEnergy μ + β⁻¹ * ∫ x : ℝ, (V x - logPotential (quantizedNodeMeasure ρ) (x : ℂ)) ∂μ := rfl

private lemma isProbabilityMeasure_quantizedNodeMeasure {ρ : ℝ → ℝ}
    (hρ : IsQuantizedNodeDensity ρ) :
    IsProbabilityMeasure (quantizedNodeMeasure ρ) := by
  refine ⟨?_⟩
  rw [quantizedNodeMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hint : IntegrableOn ρ (Icc (0 : ℝ) 1) volume := hρ.1.integrableOn_Icc
  have hnn : 0 ≤ᵐ[volume.restrict (Icc (0 : ℝ) 1)] ρ := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx using (hρ.2.1 x hx).le
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one, hρ.2.2.1, ENNReal.ofReal_one]

/-- Emptiness of the `(β, ρ)`-constrained admissible class when `β > 1`. -/
theorem not_exists_isConstrainedCoulombAdmissible_of_one_lt {ρ : ℝ → ℝ}
    (hρ : IsQuantizedNodeDensity ρ) {β : ℝ} (hβ : 1 < β) :
    ¬ ∃ μ : Measure ℝ, IsConstrainedCoulombAdmissible β ρ μ := by
  rintro ⟨μ, hprob, hle⟩
  have _ := isProbabilityMeasure_quantizedNodeMeasure hρ
  have huniv := hle Set.univ
  rw [measure_univ, smul_apply, measure_univ, smul_eq_mul, mul_one] at huniv
  have hlt : ENNReal.ofReal (β⁻¹) < 1 := by
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr (inv_lt_one_of_one_lt₀ hβ)
  exact not_le_of_gt hlt huniv

private lemma quantizedNodeMeasure_compl_Icc_eq_zero (ρ : ℝ → ℝ) :
    quantizedNodeMeasure ρ (Icc (0 : ℝ) 1)ᶜ = 0 := by
  rw [quantizedNodeMeasure_def, withDensity_apply _ measurableSet_Icc.compl,
    Measure.restrict_restrict measurableSet_Icc.compl, compl_inter_self, Measure.restrict_empty,
    lintegral_zero_measure]

private lemma compl_Icc_eq_zero_of_isConstrainedCoulombAdmissible {β : ℝ} {ρ : ℝ → ℝ}
    {μ : Measure ℝ} (h : IsConstrainedCoulombAdmissible β ρ μ) :
    μ (Icc (0 : ℝ) 1)ᶜ = 0 :=
  le_antisymm ((h.2 (Icc (0 : ℝ) 1)ᶜ).trans (by
    rw [smul_apply, quantizedNodeMeasure_compl_Icc_eq_zero, smul_zero])) zero_le

private lemma exists_quantizedNodeMeasure_le_smul_uniformMeasure {ρ : ℝ → ℝ}
    (hρ : IsQuantizedNodeDensity ρ) :
    ∃ c₀ : ℝ≥0, quantizedNodeMeasure ρ ≤ (c₀ : ℝ≥0∞) • uniformMeasure (-1 : ℝ) 1 := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hρ.1
  let B : ℝ := max M 1
  have hB_pos : 0 < B := lt_of_lt_of_le one_pos (le_max_right M 1)
  refine ⟨(2 * B).toNNReal, Measure.le_iff.mpr fun s hs ↦ ?_⟩
  rw [quantizedNodeMeasure_def, withDensity_apply _ hs, Measure.restrict_restrict hs,
    uniformMeasure_neg_one_one_eq_smul_Icc, smul_apply, smul_apply, Measure.restrict_apply hs]
  have hsub : s ∩ Icc (0 : ℝ) 1 ⊆ s ∩ Icc (-1 : ℝ) 1 :=
    inter_subset_inter_right s (Icc_subset_Icc (by norm_num) le_rfl)
  have hle_B : ∀ x ∈ s ∩ Icc (0 : ℝ) 1, ENNReal.ofReal (ρ x) ≤ ENNReal.ofReal B := fun x hx ↦
    ENNReal.ofReal_le_ofReal ((le_abs_self _).trans ((Real.norm_eq_abs _ ▸ hM x hx.2).trans
      (le_max_left M 1)))
  calc ∫⁻ x in s ∩ Icc (0 : ℝ) 1, ENNReal.ofReal (ρ x) ∂volume
      ≤ ∫⁻ _x in s ∩ Icc (0 : ℝ) 1, ENNReal.ofReal B ∂volume :=
        setLIntegral_mono' (hs.inter measurableSet_Icc) hle_B
    _ = ENNReal.ofReal B * volume (s ∩ Icc (0 : ℝ) 1) := by simp
    _ ≤ ENNReal.ofReal B * volume (s ∩ Icc (-1 : ℝ) 1) := by gcongr
    _ = (((2 * B).toNNReal : ℝ≥0) : ℝ≥0∞) • ((2 : ℝ≥0∞)⁻¹ • volume (s ∩ Icc (-1 : ℝ) 1)) := by
        simp only [smul_eq_mul]
        rw [← mul_assoc]; congr 1
        have hcoe : (((2 * B).toNNReal : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal (2 * B) := rfl
        have h2inv : (2 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (2⁻¹) := by
          rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ENNReal.ofReal_inv_of_pos two_pos]
        rw [hcoe, h2inv, ← ENNReal.ofReal_mul (by positivity)]
        congr 1; ring

private lemma clamp01_mem_Icc (x : ℝ) : max (0 : ℝ) (min 1 x) ∈ Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

private lemma clamp01_eq_self {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : max (0 : ℝ) (min 1 x) = x := by
  rw [min_eq_right hx.2, max_eq_right hx.1]

private lemma continuous_clampedExtField {β : ℝ} {V ρ : ℝ → ℝ}
    (hV : ContinuousOn V (Icc 0 1)) (hρ : IsQuantizedNodeDensity ρ) :
    Continuous (fun x : ℝ ↦
      β⁻¹ * (V (max 0 (min 1 x)) -
        logPotential (quantizedNodeMeasure ρ) ((max 0 (min 1 x) : ℝ) : ℂ))) := by
  obtain ⟨c₀, hc₀⟩ := exists_quantizedNodeMeasure_le_smul_uniformMeasure hρ
  have hclamp : Continuous (fun x : ℝ ↦ max (0 : ℝ) (min 1 x)) :=
    continuous_const.max (continuous_const.min continuous_id)
  have hVc : Continuous (fun x : ℝ ↦ V (max 0 (min 1 x))) :=
    hV.comp_continuous hclamp clamp01_mem_Icc
  have hUc : Continuous (fun x : ℝ ↦
      logPotential (quantizedNodeMeasure ρ) ((max 0 (min 1 x) : ℝ) : ℂ)) :=
    ((continuous_logPotential_of_le_smul_uniformMeasure hc₀).comp Complex.continuous_ofReal).comp
      hclamp
  exact continuous_const.mul (hVc.sub hUc)

private lemma integral_clampedExtField_eq {β : ℝ} {V ρ : ℝ → ℝ} {μ : Measure ℝ}
    (hsupp : μ (Icc (0 : ℝ) 1)ᶜ = 0) :
    ∫ x : ℝ, (β⁻¹ * (V (max 0 (min 1 x)) -
        logPotential (quantizedNodeMeasure ρ) ((max 0 (min 1 x) : ℝ) : ℂ))) ∂μ =
      β⁻¹ * ∫ x : ℝ, (V x - logPotential (quantizedNodeMeasure ρ) (x : ℂ)) ∂μ := by
  rw [← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [mem_ae_iff.mpr hsupp] with x hx
  rw [clamp01_eq_self hx]

private lemma lowerSemicontinuous_extLogPosKernel_real :
    LowerSemicontinuous (fun p : ℝ × ℝ ↦ extLogPosKernel (p.1 : ℂ) (p.2 : ℂ)) := by
  let g : ℕ → ℝ × ℝ → ℝ≥0∞ := fun m p ↦
    ENNReal.ofReal (-Real.log (min 1 (max (Real.exp (-(m : ℝ))) |p.1 - p.2|)))
  have hcont_g : ∀ m : ℕ, Continuous (g m) := fun m ↦ by
    refine ENNReal.continuous_ofReal.comp (Continuous.neg (Continuous.log ?_ fun p ↦ ?_))
    · fun_prop
    · exact (lt_min one_pos ((Real.exp_pos _).trans_le (le_max_left _ _))).ne'
  have hsup : (fun p : ℝ × ℝ ↦ extLogPosKernel (p.1 : ℂ) (p.2 : ℂ)) =
      fun p ↦ ⨆ m : ℕ, g m p := by
    ext ⟨x, y⟩
    dsimp only [g]
    by_cases hxy : x = y
    · subst hxy
      rw [extLogPosKernel_self]
      have hm : ∀ m : ℕ,
          ENNReal.ofReal (-Real.log (min 1 (max (Real.exp (-(m : ℝ))) |x - x|))) = (m : ℝ≥0∞) :=
        fun m ↦ by
          simp only [sub_self, abs_zero, max_eq_left (Real.exp_pos _).le,
            min_eq_right (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Nat.cast_nonneg m))),
            Real.log_exp, neg_neg, ENNReal.ofReal_natCast]
      simp_rw [hm]
      exact ENNReal.iSup_natCast.symm
    · have hneC : (x : ℂ) ≠ (y : ℂ) := fun h ↦ hxy (Complex.ofReal_injective h)
      have habs_pos : 0 < |x - y| := abs_pos.mpr (sub_ne_zero.mpr hxy)
      have hnorm : ‖(x : ℂ) - (y : ℂ)‖ = |x - y| := by
        rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      rw [extLogPosKernel_of_ne_eq_neg_log hneC, hnorm]
      refine le_antisymm ?_ ?_
      · obtain ⟨M₀, hM₀⟩ := exists_nat_ge (-Real.log |x - y|)
        have hexp : Real.exp (-(M₀ : ℝ)) ≤ |x - y| := by
          rw [← Real.exp_log habs_pos]; exact Real.exp_le_exp.mpr (by linarith)
        refine le_iSup_of_le M₀ (ENNReal.ofReal_le_ofReal ?_)
        rw [max_eq_right hexp]
        rcases le_or_gt |x - y| 1 with h1 | h1
        · rw [min_eq_right h1, max_eq_left (neg_nonneg.mpr (Real.log_nonpos habs_pos.le h1))]
        · rw [min_eq_left h1.le, Real.log_one, neg_zero,
            max_eq_right (neg_nonpos.mpr (Real.log_nonneg h1.le))]
      · refine iSup_le fun m ↦ ENNReal.ofReal_le_ofReal ?_
        rcases le_or_gt |x - y| 1 with h1 | h1
        · have hexp_le : Real.exp (-(m : ℝ)) ≤ 1 :=
            Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Nat.cast_nonneg m))
          rw [min_eq_right (max_le hexp_le h1)]
          exact le_max_of_le_left (neg_le_neg (Real.log_le_log habs_pos (le_max_right _ _)))
        · rw [min_eq_left (le_max_of_le_right h1.le), Real.log_one, neg_zero]
          exact le_max_right _ _
  rw [hsup]
  exact lowerSemicontinuous_iSup fun m ↦ (hcont_g m).lowerSemicontinuous

private lemma lintegral_extLogPosKernel_eq_ofReal_logEnergy {μ : Measure ℝ} {c : ℝ≥0}
    (hsupp01 : μ (Icc (0 : ℝ) 1)ᶜ = 0)
    (hμ : μ ≤ (c : ℝ≥0∞) • uniformMeasure (-1 : ℝ) 1) :
    ∫⁻ p : ℝ × ℝ, extLogPosKernel (p.1 : ℂ) (p.2 : ℂ) ∂(μ.prod μ) =
        ENNReal.ofReal (logEnergy μ) ∧ 0 ≤ logEnergy μ := by
  have _ : IsFiniteMeasure μ := isFiniteMeasure_of_le_smul_uniformMeasure hμ
  have _ : NullSingletonClass μ := nullSingletonClass_of_le_smul_uniformMeasure hμ
  have hae_ne : ∀ᵐ p : ℝ × ℝ ∂(μ.prod μ), p.1 ≠ p.2 := by
    rw [ae_iff]
    have hD : MeasurableSet {p : ℝ × ℝ | p.1 = p.2} :=
      (isClosed_eq continuous_fst continuous_snd).measurableSet
    have hset : {p : ℝ × ℝ | ¬ p.1 ≠ p.2} = {p : ℝ × ℝ | p.1 = p.2} := by ext p; simp
    rw [hset, Measure.prod_apply hD]
    have h0 : ∀ x : ℝ, μ (Prod.mk x ⁻¹' {p : ℝ × ℝ | p.1 = p.2}) = 0 := fun x ↦ by
      have hp : Prod.mk x ⁻¹' {p : ℝ × ℝ | p.1 = p.2} = {x} := by ext y; simp [eq_comm]
      rw [hp]; exact measure_singleton x
    simp_rw [h0]; simp
  have hae_01 : ∀ᵐ p : ℝ × ℝ ∂(μ.prod μ), p.1 ∈ Icc (0 : ℝ) 1 ∧ p.2 ∈ Icc (0 : ℝ) 1 := by
    have h1 : ∀ᵐ p : ℝ × ℝ ∂(μ.prod μ), p.1 ∈ Icc (0 : ℝ) 1 := by
      rw [ae_iff]
      have hset : {p : ℝ × ℝ | p.1 ∉ Icc (0 : ℝ) 1} = (Icc (0 : ℝ) 1)ᶜ ×ˢ Set.univ := by
        ext p; simp
      rw [hset, Measure.prod_prod, hsupp01, zero_mul]
    have h2 : ∀ᵐ p : ℝ × ℝ ∂(μ.prod μ), p.2 ∈ Icc (0 : ℝ) 1 := by
      rw [ae_iff]
      have hset : {p : ℝ × ℝ | p.2 ∉ Icc (0 : ℝ) 1} = Set.univ ×ˢ (Icc (0 : ℝ) 1)ᶜ := by
        ext p; simp
      rw [hset, Measure.prod_prod, hsupp01, mul_zero]
    exact h1.and h2
  have hae_nn : 0 ≤ᵐ[μ.prod μ] fun p : ℝ × ℝ ↦ -Real.log |p.1 - p.2| := by
    filter_upwards [hae_ne, hae_01] with p hne ⟨hp1, hp2⟩
    exact neg_nonneg.mpr (Real.log_nonpos (abs_pos.mpr (sub_ne_zero.mpr hne)).le
      (abs_le.mpr ⟨by linarith [hp1.1, hp2.2], by linarith [hp1.2, hp2.1]⟩))
  have hae_eq : (fun p : ℝ × ℝ ↦ extLogPosKernel (p.1 : ℂ) (p.2 : ℂ)) =ᵐ[μ.prod μ]
      fun p : ℝ × ℝ ↦ ENNReal.ofReal (-Real.log |p.1 - p.2|) := by
    filter_upwards [hae_ne, hae_nn] with p hne hnn
    have hneC : (p.1 : ℂ) ≠ (p.2 : ℂ) := fun h ↦ hne (Complex.ofReal_injective h)
    have hnorm : ‖(p.1 : ℂ) - (p.2 : ℂ)‖ = |p.1 - p.2| := by
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    rw [extLogPosKernel_of_ne_eq_neg_log hneC, hnorm,
      max_eq_left (show (0 : ℝ) ≤ -Real.log |p.1 - p.2| from hnn)]
  have hE_eq : logEnergy μ = ∫ p : ℝ × ℝ, -Real.log |p.1 - p.2| ∂(μ.prod μ) := by
    rw [logEnergy_def, logMutualEnergy_eq_integral_prod hμ hμ]
  refine ⟨?_, ?_⟩
  · rw [lintegral_congr_ae hae_eq,
      ← ofReal_integral_eq_lintegral_ofReal (integrable_neg_log_abs_sub_prod hμ hμ) hae_nn, hE_eq]
  · rw [hE_eq]; exact integral_nonneg_of_ae hae_nn

private lemma isCompact_constrainedSet {ρ : ℝ → ℝ} (hρ : IsQuantizedNodeDensity ρ)
    (β : ℝ) :
    IsCompact {μ : ProbabilityMeasure ℝ |
      (μ : Measure ℝ) ≤ ENNReal.ofReal (β⁻¹) • quantizedNodeMeasure ρ} := by
  let S₀ : Set (ProbabilityMeasure ℝ) :=
    {μ : ProbabilityMeasure ℝ | ∀ _n : ℕ, μ (Icc (0 : ℝ) 1)ᶜ ≤ (0 : ℝ≥0)}
  have hcomp₀ : IsCompact S₀ :=
    isCompact_setOfPred_probabilityMeasure_mass_eq_compl_isCompact_le
      tendsto_const_nhds (fun _ ↦ isCompact_Icc) (Or.inr monotone_const)
  let A : Set (ProbabilityMeasure ℝ) :=
    {μ : ProbabilityMeasure ℝ |
      (μ : Measure ℝ) ≤ ENNReal.ofReal (β⁻¹) • quantizedNodeMeasure ρ}
  have hsub : A ⊆ S₀ := fun μ hμ _n ↦ by
    have h0 : (μ : Measure ℝ) (Icc (0 : ℝ) 1)ᶜ = 0 :=
      compl_Icc_eq_zero_of_isConstrainedCoulombAdmissible ⟨inferInstance, hμ⟩
    simp [ProbabilityMeasure.coeFn_def, h0]
  have hclosed : IsClosed A := by
    have _ := isProbabilityMeasure_quantizedNodeMeasure hρ
    let ν := ENNReal.ofReal (β⁻¹) • quantizedNodeMeasure ρ
    have _ : Measure.OuterRegular ν := by
      have hcoe : ENNReal.ofReal (β⁻¹) = ((β⁻¹).toNNReal : ℝ≥0∞) := rfl
      rw [show ν = ((β⁻¹).toNNReal : ℝ≥0) • quantizedNodeMeasure ρ by
        ext s hs; simp [ν, hcoe]]
      infer_instance
    have heq_open : A = ⋂ (U : Set ℝ) (_ : IsOpen U),
        {μ : ProbabilityMeasure ℝ | (μ : Measure ℝ) U ≤ ν U} := by
      ext μ
      simp only [A, mem_ofPred_eq, mem_iInter]
      refine ⟨fun h U _ ↦ h U, fun h s ↦ ?_⟩
      rw [s.measure_eq_iInf_isOpen (μ : Measure ℝ), s.measure_eq_iInf_isOpen ν]
      exact iInf₂_mono fun U hU ↦ iInf_mono fun hUo ↦ h U hUo
    rw [heq_open]
    refine isClosed_iInter fun U ↦ isClosed_iInter fun hUo ↦ ?_
    have hlsc : LowerSemicontinuous (fun μ : ProbabilityMeasure ℝ ↦ (μ : Measure ℝ) U) := by
      have hfun : (fun μ : ProbabilityMeasure ℝ ↦ (μ : Measure ℝ) U) =
          fun μ : ProbabilityMeasure ℝ ↦
            ∫⁻ x, U.indicator (fun _ ↦ (1 : ℝ≥0∞)) x ∂(μ : Measure ℝ) :=
        funext fun μ ↦ (lintegral_indicator_one hUo.measurableSet).symm
      rw [hfun]
      exact TauCeti.lowerSemicontinuous_lintegral_probabilityMeasure
        (hUo.lowerSemicontinuous_indicator (zero_le_one : (0 : ℝ≥0∞) ≤ 1))
    exact hlsc.isClosed_preimage (ν U)
  exact hcomp₀.of_isClosed_subset hclosed hsub

private lemma strict_midpoint_constrainedCoulombEnergy {β : ℝ} {V ρ : ℝ → ℝ}
    (hV : ContinuousOn V (Icc 0 1)) (hρ : IsQuantizedNodeDensity ρ)
    {μ₁ μ₂ : Measure ℝ} {c : ℝ≥0}
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (h₁ : μ₁ ≤ (c : ℝ≥0∞) • uniformMeasure (-1 : ℝ) 1)
    (h₂ : μ₂ ≤ (c : ℝ≥0∞) • uniformMeasure (-1 : ℝ) 1)
    (hsupp₁ : μ₁ (Icc (0 : ℝ) 1)ᶜ = 0) (hsupp₂ : μ₂ (Icc (0 : ℝ) 1)ᶜ = 0)
    (hne : μ₁ ≠ μ₂) :
    constrainedCoulombEnergy β V ρ
        (((2⁻¹ : ℝ≥0) : ℝ≥0∞) • μ₁ + ((2⁻¹ : ℝ≥0) : ℝ≥0∞) • μ₂) <
      (1 / 2 : ℝ) * constrainedCoulombEnergy β V ρ μ₁ +
        (1 / 2 : ℝ) * constrainedCoulombEnergy β V ρ μ₂ := by
  let a : ℝ≥0 := 2⁻¹
  let μ_mid : Measure ℝ := (a : ℝ≥0∞) • μ₁ + (a : ℝ≥0∞) • μ₂
  have ha_val : (a : ℝ) = 1 / 2 := by norm_num [a]
  have h1a : (a : ℝ≥0∞) • μ₁ ≤ (a * c : ℝ≥0) • uniformMeasure (-1 : ℝ) 1 := by
    calc (a : ℝ≥0∞) • μ₁ ≤ (a : ℝ≥0∞) • ((c : ℝ≥0∞) • uniformMeasure (-1 : ℝ) 1) :=
          smul_mono_right _ h₁
      _ = ((a * c : ℝ≥0) : ℝ≥0∞) • uniformMeasure (-1 : ℝ) 1 := by
          rw [smul_smul, ENNReal.coe_mul]
  have h2a : (a : ℝ≥0∞) • μ₂ ≤ (a * c : ℝ≥0) • uniformMeasure (-1 : ℝ) 1 := by
    calc (a : ℝ≥0∞) • μ₂ ≤ (a : ℝ≥0∞) • ((c : ℝ≥0∞) • uniformMeasure (-1 : ℝ) 1) :=
          smul_mono_right _ h₂
      _ = ((a * c : ℝ≥0) : ℝ≥0∞) • uniformMeasure (-1 : ℝ) 1 := by
          rw [smul_smul, ENNReal.coe_mul]
  have hmid_le : μ_mid ≤ ((a * c + a * c : ℝ≥0) : ℝ≥0∞) • uniformMeasure (-1 : ℝ) 1 := by
    rw [ENNReal.coe_add, add_smul]; exact add_le_add h1a h2a
  have hE_mid : logEnergy μ_mid =
      (1 / 4 : ℝ) * logEnergy μ₁ + (1 / 4 : ℝ) * logEnergy μ₂ +
        (1 / 2 : ℝ) * logMutualEnergy μ₁ μ₂ := by
    rw [logEnergy_def, logMutualEnergy_add_left h1a h2a hmid_le,
      logMutualEnergy_add_right h1a h1a h2a, logMutualEnergy_add_right h2a h1a h2a,
      logMutualEnergy_smul_left, logMutualEnergy_smul_right,
      logMutualEnergy_smul_left, logMutualEnergy_smul_right,
      logMutualEnergy_smul_left, logMutualEnergy_smul_right,
      logMutualEnergy_smul_left, logMutualEnergy_smul_right,
      logMutualEnergy_comm h₂ h₁, ← logEnergy_def, ← logEnergy_def, ha_val]
    ring
  have hpos_diff : 0 < logEnergy μ₁ + logEnergy μ₂ - 2 * logMutualEnergy μ₁ μ₂ :=
    logEnergy_add_sub_two_mul_pos h₁ h₂ hne (by simp)
  have hsupp_mid : μ_mid (Icc (0 : ℝ) 1)ᶜ = 0 := by simp [μ_mid, hsupp₁, hsupp₂]
  let F : ℝ → ℝ := fun x ↦
    β⁻¹ * (V (max 0 (min 1 x)) -
      logPotential (quantizedNodeMeasure ρ) ((max 0 (min 1 x) : ℝ) : ℂ))
  have hF_cont : Continuous F := continuous_clampedExtField hV hρ
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (0 : ℝ) 1)
    hF_cont.continuousOn
  have hF_int : ∀ {σ : Measure ℝ} [IsFiniteMeasure σ], σ (Icc (0 : ℝ) 1)ᶜ = 0 → Integrable F σ :=
    fun {σ _} hσ01 ↦ by
      refine Integrable.of_bound hF_cont.aestronglyMeasurable B ?_
      filter_upwards [mem_ae_iff.mpr hσ01] with x hx using hB x hx
  have _ : IsFiniteMeasure ((a : ℝ≥0∞) • μ₁) := isFiniteMeasure_of_le_smul_uniformMeasure h1a
  have _ : IsFiniteMeasure ((a : ℝ≥0∞) • μ₂) := isFiniteMeasure_of_le_smul_uniformMeasure h2a
  have hF_mid : ∫ x, F x ∂μ_mid = (1 / 2 : ℝ) * ∫ x, F x ∂μ₁ + (1 / 2 : ℝ) * ∫ x, F x ∂μ₂ := by
    rw [integral_add_measure (hF_int (by simp [hsupp₁])) (hF_int (by simp [hsupp₂])),
      integral_smul_measure, integral_smul_measure]
    simp [smul_eq_mul, ha_val]
  rw [constrainedCoulombEnergy_def, constrainedCoulombEnergy_def, constrainedCoulombEnergy_def,
    ← integral_clampedExtField_eq hsupp_mid, ← integral_clampedExtField_eq hsupp₁,
    ← integral_clampedExtField_eq hsupp₂]
  change logEnergy μ_mid + ∫ x, F x ∂μ_mid <
    (1 / 2 : ℝ) * (logEnergy μ₁ + ∫ x, F x ∂μ₁) + (1 / 2 : ℝ) * (logEnergy μ₂ + ∫ x, F x ∂μ₂)
  linarith

private lemma exists_clamped_density_of_isConstrainedCoulombAdmissible {ρ : ℝ → ℝ}
    (hρ : IsQuantizedNodeDensity ρ) {β : ℝ} (hβ0 : 0 < β) {μ : Measure ℝ}
    (hadm : IsConstrainedCoulombAdmissible β ρ μ) :
    ∃ κ : ℝ → ℝ, Measurable κ ∧
      (∀ x ∉ Icc (0 : ℝ) 1, κ x = 0) ∧
      (∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ κ x ∧ κ x ≤ ρ x / β) ∧
      μ = volume.withDensity (fun x ↦ ENNReal.ofReal (κ x)) := by
  have _ : IsProbabilityMeasure μ := hadm.1
  let ρ_clamp : ℝ → ℝ := fun x ↦ ρ (max 0 (min 1 x))
  have hρc_cont : Continuous ρ_clamp :=
    hρ.1.comp_continuous (continuous_const.max (continuous_const.min continuous_id)) clamp01_mem_Icc
  let g : ℝ → ℝ≥0∞ :=
    (Icc (0 : ℝ) 1).indicator (fun x ↦ ENNReal.ofReal (ρ_clamp x / β))
  have hg_meas : Measurable g :=
    (ENNReal.continuous_ofReal.comp (hρc_cont.div_const β)).measurable.indicator measurableSet_Icc
  have hν_eq : ENNReal.ofReal (β⁻¹) • quantizedNodeMeasure ρ = volume.withDensity g := by
    ext s hs
    have hρ_eq_on : (volume.restrict (Icc (0 : ℝ) 1)).withDensity (fun x ↦ ENNReal.ofReal (ρ x)) =
        (volume.restrict (Icc (0 : ℝ) 1)).withDensity (fun x ↦ ENNReal.ofReal (ρ_clamp x)) := by
      refine withDensity_congr_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
      dsimp only [ρ_clamp]; rw [clamp01_eq_self hx]
    have hρc_meas : Measurable fun x ↦ ENNReal.ofReal (ρ_clamp x) :=
      (ENNReal.continuous_ofReal.comp hρc_cont).measurable
    rw [smul_apply, quantizedNodeMeasure_def, hρ_eq_on, withDensity_apply _ hs,
      Measure.restrict_restrict hs, inter_comm, ← Measure.restrict_restrict measurableSet_Icc,
      withDensity_apply _ hs, smul_eq_mul,
      ← lintegral_const_mul _ hρc_meas,
      ← lintegral_indicator measurableSet_Icc]
    refine setLIntegral_congr_fun hs fun x _ ↦ ?_
    by_cases hx : x ∈ Icc (0 : ℝ) 1
    · simp only [indicator_of_mem hx, g]
      rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hβ0.le), inv_mul_eq_div]
    · simp [indicator_of_notMem hx, g]
  have hμ_le_g : μ ≤ volume.withDensity g := hν_eq ▸ hadm.2
  have hac : μ ≪ volume :=
    (Measure.absolutelyContinuous_of_le hμ_le_g).trans (withDensity_absolutelyContinuous _ _)
  have hae_rn_le : μ.rnDeriv volume ≤ᵐ[volume] g := by
    refine ae_le_of_forall_setLIntegral_le_of_sigmaFinite (μ.measurable_rnDeriv volume)
      (fun s hs _ ↦ ?_)
    rw [← withDensity_apply _ hs, Measure.withDensity_rnDeriv_eq μ volume hac]
    exact (hμ_le_g s).trans_eq (withDensity_apply _ hs)
  let κ : ℝ → ℝ := fun x ↦
    if x ∈ Icc (0 : ℝ) 1 then min ((μ.rnDeriv volume x).toReal) (ρ_clamp x / β) else 0
  have hκ_meas : Measurable κ :=
    Measurable.ite measurableSet_Icc
      ((μ.measurable_rnDeriv volume).ennreal_toReal.min (hρc_cont.div_const β).measurable)
      measurable_const
  refine ⟨κ, hκ_meas, fun x hx ↦ ite_eq_right_iff.mpr fun h ↦ (hx h).elim, fun x hx ↦ ?_, ?_⟩
  · have hκx : κ x = min ((μ.rnDeriv volume x).toReal) (ρ x / β) := by
      dsimp only [κ, ρ_clamp]
      rw [ite_eq_left_iff.mpr fun h ↦ (h hx).elim, clamp01_eq_self hx]
    rw [hκx]
    have hρ_pos : 0 ≤ ρ x / β := div_nonneg (hρ.2.1 x hx).le hβ0.le
    exact ⟨le_min ENNReal.toReal_nonneg hρ_pos, min_le_right _ _⟩
  · conv_lhs => rw [← Measure.withDensity_rnDeriv_eq μ volume hac]
    refine withDensity_congr_ae ?_
    filter_upwards [hae_rn_le] with x hx_le
    by_cases hx : x ∈ Icc (0 : ℝ) 1
    · simp only [g, indicator_of_mem hx] at hx_le
      have hne_top : μ.rnDeriv volume x ≠ ⊤ := (hx_le.trans_lt ENNReal.ofReal_lt_top).ne
      have hρ_nn : 0 ≤ ρ_clamp x / β := by
        dsimp only [ρ_clamp]; rw [clamp01_eq_self hx]
        exact div_nonneg (hρ.2.1 x hx).le hβ0.le
      have htoReal_le : (μ.rnDeriv volume x).toReal ≤ ρ_clamp x / β :=
        ENNReal.toReal_le_of_le_ofReal hρ_nn hx_le
      have hκx : κ x = (μ.rnDeriv volume x).toReal := by
        dsimp only [κ]
        rw [ite_eq_left_iff.mpr fun h ↦ (h hx).elim, min_eq_left htoReal_le]
      rw [hκx, ENNReal.ofReal_toReal hne_top]
    · simp only [g, indicator_of_notMem hx, nonpos_iff_eq_zero] at hx_le
      have hκ0 : κ x = 0 := ite_eq_right_iff.mpr fun h ↦ (hx h).elim
      rw [hx_le, hκ0, ENNReal.ofReal_zero]

/-- **Existence, uniqueness, and bounded density of constrained Coulomb equilibrium**:
for any quantized node density `ρ` on `[0, 1]`, filling fraction `β ∈ (0, 1)`, and potential `V`
continuous on `[0, 1]`, there exists a unique `(β, ρ)`-constrained admissible measure `μV`
minimizing `constrainedCoulombEnergy β V ρ`, and `μV` admits a measurable density `κV` supported
on `[0, 1]` with `0 ≤ κV x ≤ ρ x / β` on `[0, 1]`. -/
theorem exists_unique_constrainedCoulombEquilibrium {ρ V : ℝ → ℝ}
    (hρ : IsQuantizedNodeDensity ρ) {β : ℝ} (hβ : β ∈ Ioo (0 : ℝ) 1)
    (hV : ContinuousOn V (Icc 0 1)) :
    ∃ μV : Measure ℝ, IsConstrainedCoulombAdmissible β ρ μV ∧
      (∀ μ : Measure ℝ, IsConstrainedCoulombAdmissible β ρ μ → μ ≠ μV →
        constrainedCoulombEnergy β V ρ μV < constrainedCoulombEnergy β V ρ μ) ∧
      ∃ κV : ℝ → ℝ, Measurable κV ∧
        (∀ x ∉ Icc (0 : ℝ) 1, κV x = 0) ∧
        (∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ κV x ∧ κV x ≤ ρ x / β) ∧
        μV = volume.withDensity (fun x ↦ ENNReal.ofReal (κV x)) := by
  have _ := isProbabilityMeasure_quantizedNodeMeasure hρ
  obtain ⟨c₀, hc₀⟩ := exists_quantizedNodeMeasure_le_smul_uniformMeasure hρ
  let c : ℝ≥0 := (β⁻¹).toNNReal * c₀
  have hadm_dom : ∀ {μ : Measure ℝ}, IsConstrainedCoulombAdmissible β ρ μ →
      μ ≤ (c : ℝ≥0∞) • uniformMeasure (-1 : ℝ) 1 := fun {μ} hμ ↦ by
    have hcoe : ENNReal.ofReal (β⁻¹) = (((β⁻¹).toNNReal : ℝ≥0) : ℝ≥0∞) := rfl
    calc μ ≤ ENNReal.ofReal (β⁻¹) • quantizedNodeMeasure ρ := hμ.2
      _ ≤ (((β⁻¹).toNNReal : ℝ≥0) : ℝ≥0∞) • ((c₀ : ℝ≥0∞) • uniformMeasure (-1 : ℝ) 1) := by
          rw [hcoe]; exact smul_mono_right _ hc₀
      _ = (c : ℝ≥0∞) • uniformMeasure (-1 : ℝ) 1 := by rw [smul_smul, ENNReal.coe_mul]
  let A : Set (ProbabilityMeasure ℝ) :=
    {μ : ProbabilityMeasure ℝ |
      (μ : Measure ℝ) ≤ ENNReal.ofReal (β⁻¹) • quantizedNodeMeasure ρ}
  have hA_comp : IsCompact A := isCompact_constrainedSet hρ β
  have hA_ne : A.Nonempty := by
    refine ⟨⟨quantizedNodeMeasure ρ, inferInstance⟩, fun s ↦ ?_⟩
    have h1le : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (β⁻¹) := by
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal ((one_le_inv₀ hβ.1).mpr hβ.2.le)
    change quantizedNodeMeasure ρ s ≤ (ENNReal.ofReal (β⁻¹) • quantizedNodeMeasure ρ) s
    rw [smul_apply, smul_eq_mul]
    exact le_mul_of_one_le_left' h1le
  let F : ℝ → ℝ := fun x ↦
    β⁻¹ * (V (max 0 (min 1 x)) -
      logPotential (quantizedNodeMeasure ρ) ((max 0 (min 1 x) : ℝ) : ℂ))
  have hF_cont : Continuous F := continuous_clampedExtField hV hρ
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (0 : ℝ) 1)
    hF_cont.continuousOn
  let B₀ : ℝ := max B 0
  have hFB_nn : ∀ x : ℝ, 0 ≤ F x + B₀ := fun x ↦ by
    have hclamp_eq : F x = F (max 0 (min 1 x)) := by
      dsimp only [F]
      rw [clamp01_eq_self (clamp01_mem_Icc x)]
    have hnorm : |F (max 0 (min 1 x))| ≤ B := by
      simpa [Real.norm_eq_abs] using hB (max 0 (min 1 x)) (clamp01_mem_Icc x)
    rw [hclamp_eq]
    linarith [neg_abs_le (F (max 0 (min 1 x))), le_max_left B 0]
  have hFB_bdd : ∃ C_FB : ℝ, ∀ x : ℝ, |F x + B₀| ≤ C_FB := by
    refine ⟨max B 0 + B₀, fun x ↦ ?_⟩
    have hclamp_eq : F x = F (max 0 (min 1 x)) := by
      dsimp only [F]; rw [clamp01_eq_self (clamp01_mem_Icc x)]
    have hnorm : |F (max 0 (min 1 x))| ≤ B := by
      simpa [Real.norm_eq_abs] using hB (max 0 (min 1 x)) (clamp01_mem_Icc x)
    rw [abs_of_nonneg (hFB_nn x), hclamp_eq]
    linarith [le_abs_self (F (max 0 (min 1 x))), le_max_left B 0]
  obtain ⟨C_FB, hC_FB⟩ := hFB_bdd
  let f_bcf : ℝ →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x ↦ F x + B₀) (hF_cont.add continuous_const) C_FB (fun x ↦ by
      simpa [Real.norm_eq_abs] using hC_FB x)
  have hcont_lin : Continuous (fun μ : ProbabilityMeasure ℝ ↦
      ENNReal.ofReal (∫ x : ℝ, f_bcf x ∂(μ : Measure ℝ))) :=
    ENNReal.continuous_ofReal.comp
      (ProbabilityMeasure.continuous_integral_boundedContinuousFunction f_bcf)
  let Φ_LSC : ProbabilityMeasure ℝ → ℝ≥0∞ := fun μ ↦
    (∫⁻ p : ℝ × ℝ, extLogPosKernel (p.1 : ℂ) (p.2 : ℂ) ∂((μ.prod μ : ProbabilityMeasure (ℝ × ℝ)) :
      Measure (ℝ × ℝ))) + ENNReal.ofReal (∫ x : ℝ, f_bcf x ∂(μ : Measure ℝ))
  have hΦ_lsc : LowerSemicontinuous Φ_LSC := by
    have h1 : LowerSemicontinuous (fun μ : ProbabilityMeasure ℝ ↦
        ∫⁻ p : ℝ × ℝ, extLogPosKernel (p.1 : ℂ) (p.2 : ℂ)
          ∂((μ.prod μ : ProbabilityMeasure (ℝ × ℝ)) : Measure (ℝ × ℝ))) :=
      (TauCeti.lowerSemicontinuous_lintegral_probabilityMeasure
        lowerSemicontinuous_extLogPosKernel_real).comp
          (ProbabilityMeasure.continuous_prod.comp (continuous_id.prodMk continuous_id))
    exact h1.add hcont_lin.lowerSemicontinuous
  obtain ⟨μ₀, hμ₀_A, hmin⟩ := (hΦ_lsc.lowerSemicontinuousOn A).exists_isMinOn hA_ne hA_comp
  have hΦ_val : ∀ ν ∈ A,
      Φ_LSC ν = ENNReal.ofReal (constrainedCoulombEnergy β V ρ (ν : Measure ℝ) + B₀) ∧
        0 ≤ constrainedCoulombEnergy β V ρ (ν : Measure ℝ) + B₀ := fun ν hν ↦ by
    have hadm_ν : IsConstrainedCoulombAdmissible β ρ (ν : Measure ℝ) := ⟨inferInstance, hν⟩
    have hsupp_ν := compl_Icc_eq_zero_of_isConstrainedCoulombAdmissible hadm_ν
    obtain ⟨hK_eq, hE_nn⟩ :=
      lintegral_extLogPosKernel_eq_ofReal_logEnergy hsupp_ν (hadm_dom hadm_ν)
    have hprod_eq : ((ν.prod ν : ProbabilityMeasure (ℝ × ℝ)) : Measure (ℝ × ℝ)) =
        (ν : Measure ℝ).prod (ν : Measure ℝ) := rfl
    have hint_f : ∫ x : ℝ, f_bcf x ∂(ν : Measure ℝ) =
        (∫ x : ℝ, F x ∂(ν : Measure ℝ)) + B₀ := by
      have hintF : Integrable F (ν : Measure ℝ) := by
        refine Integrable.of_bound hF_cont.aestronglyMeasurable B ?_
        filter_upwards [mem_ae_iff.mpr hsupp_ν] with x hx using hB x hx
      change ∫ x : ℝ, (F x + B₀) ∂(ν : Measure ℝ) = _
      rw [integral_add hintF (integrable_const B₀), integral_const, probReal_univ, one_smul]
    have hint_nn : 0 ≤ ∫ x : ℝ, f_bcf x ∂(ν : Measure ℝ) := integral_nonneg hFB_nn
    have hsum_eq : logEnergy (ν : Measure ℝ) + ∫ x : ℝ, f_bcf x ∂(ν : Measure ℝ) =
        constrainedCoulombEnergy β V ρ (ν : Measure ℝ) + B₀ := by
      rw [hint_f, integral_clampedExtField_eq hsupp_ν, constrainedCoulombEnergy_def]; ring
    refine ⟨?_, by linarith⟩
    dsimp only [Φ_LSC]
    rw [hprod_eq, hK_eq, ← ENNReal.ofReal_add hE_nn hint_nn, hsum_eq]
  have hle_all : ∀ μ : Measure ℝ, IsConstrainedCoulombAdmissible β ρ μ →
      constrainedCoulombEnergy β V ρ (μ₀ : Measure ℝ) ≤ constrainedCoulombEnergy β V ρ μ := by
    intro μ hμ
    have _ : IsProbabilityMeasure μ := hμ.1
    let ν : ProbabilityMeasure ℝ := ⟨μ, hμ.1⟩
    have hν_A : ν ∈ A := hμ.2
    have hν_coe : (ν : Measure ℝ) = μ := rfl
    have h_ineq : Φ_LSC μ₀ ≤ Φ_LSC ν := hmin hν_A
    rw [(hΦ_val μ₀ hμ₀_A).1, (hΦ_val ν hν_A).1,
      ENNReal.ofReal_le_ofReal_iff (hΦ_val ν hν_A).2, hν_coe] at h_ineq
    linarith
  have hadm₀ : IsConstrainedCoulombAdmissible β ρ (μ₀ : Measure ℝ) := ⟨inferInstance, hμ₀_A⟩
  refine ⟨(μ₀ : Measure ℝ), hadm₀, fun μ hμ hne ↦ ?_,
    exists_clamped_density_of_isConstrainedCoulombAdmissible hρ hβ.1 hadm₀⟩
  have _ : IsProbabilityMeasure μ := hμ.1
  let a : ℝ≥0 := 2⁻¹
  have ha2 : a + a = 1 := by ext; norm_num [a]
  let μ_mid : Measure ℝ := (a : ℝ≥0∞) • μ + (a : ℝ≥0∞) • (μ₀ : Measure ℝ)
  have hadm_mid : IsConstrainedCoulombAdmissible β ρ μ_mid := by
    refine ⟨⟨?_⟩, ?_⟩
    · simp only [μ_mid, add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one]
      rw [← ENNReal.coe_add, ha2, ENNReal.coe_one]
    · calc μ_mid
          ≤ (a : ℝ≥0∞) • (ENNReal.ofReal (β⁻¹) • quantizedNodeMeasure ρ) +
              (a : ℝ≥0∞) • (ENNReal.ofReal (β⁻¹) • quantizedNodeMeasure ρ) :=
            add_le_add (smul_mono_right _ hμ.2) (smul_mono_right _ hadm₀.2)
        _ = (((a + a : ℝ≥0) : ℝ≥0∞)) • (ENNReal.ofReal (β⁻¹) • quantizedNodeMeasure ρ) := by
            rw [ENNReal.coe_add, add_smul]
        _ = ENNReal.ofReal (β⁻¹) • quantizedNodeMeasure ρ := by
            rw [ha2, ENNReal.coe_one, one_smul]
  have hmid_lt := strict_midpoint_constrainedCoulombEnergy (β := β) hV hρ (hadm_dom hμ)
    (hadm_dom hadm₀) (compl_Icc_eq_zero_of_isConstrainedCoulombAdmissible hμ)
    (compl_Icc_eq_zero_of_isConstrainedCoulombAdmissible hadm₀) hne
  have hmin_mid := hle_all μ_mid hadm_mid
  dsimp only [μ_mid, a] at hmin_mid
  linarith

/-- **Exact uniform base case of constrained Coulomb equilibrium** (`β = 1 / 2`, `ρ = 1`, `V = c`):
`volume.restrict (Icc 0 1)` is `(1 / 2, 1)`-constrained admissible and strictly minimizes
`constrainedCoulombEnergy (1 / 2) (fun _ ↦ c) (fun _ ↦ 1)` among all `(1 / 2, 1)`-constrained
admissible measures. -/
theorem constrainedCoulombEquilibrium_const_half_one (c : ℝ) :
    let μ₀ : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)
    IsConstrainedCoulombAdmissible (1 / 2) (fun _ ↦ (1 : ℝ)) μ₀ ∧
      ∀ μ : Measure ℝ, IsConstrainedCoulombAdmissible (1 / 2) (fun _ ↦ (1 : ℝ)) μ → μ ≠ μ₀ →
        constrainedCoulombEnergy (1 / 2) (fun _ ↦ c) (fun _ ↦ (1 : ℝ)) μ₀ <
          constrainedCoulombEnergy (1 / 2) (fun _ ↦ c) (fun _ ↦ (1 : ℝ)) μ := by
  intro μ₀
  have hν_eq : quantizedNodeMeasure (fun _ ↦ (1 : ℝ)) = μ₀ := by
    simp [quantizedNodeMeasure_def, μ₀]
  have _ : IsProbabilityMeasure μ₀ := by
    rw [← hν_eq]; exact isProbabilityMeasure_quantizedNodeMeasure isQuantizedNodeDensity_const_one
  have hadm₀ : IsConstrainedCoulombAdmissible (1 / 2) (fun _ ↦ (1 : ℝ)) μ₀ := by
    refine ⟨inferInstance, fun s ↦ ?_⟩
    rw [hν_eq, smul_apply, smul_eq_mul]
    have h1le : (1 : ℝ≥0∞) ≤ ENNReal.ofReal ((1 / 2 : ℝ)⁻¹) := by
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (by norm_num)
    exact le_mul_of_one_le_left' h1le
  obtain ⟨c₀, hc₀⟩ :=
    exists_quantizedNodeMeasure_le_smul_uniformMeasure isQuantizedNodeDensity_const_one
  rw [hν_eq] at hc₀
  refine ⟨hadm₀, fun μ hμ hne ↦ ?_⟩
  have _ : IsProbabilityMeasure μ := hμ.1
  have hμ_dom : μ ≤ ((2 * c₀ : ℝ≥0) : ℝ≥0∞) • uniformMeasure (-1 : ℝ) 1 := by
    have hle2 : μ ≤ (2 : ℝ≥0∞) • μ₀ := by
      have h2 : ENNReal.ofReal ((1 / 2 : ℝ)⁻¹) = (2 : ℝ≥0∞) := by norm_num
      simpa [hν_eq, h2] using hμ.2
    calc μ ≤ (2 : ℝ≥0∞) • ((c₀ : ℝ≥0∞) • uniformMeasure (-1 : ℝ) 1) :=
          hle2.trans (smul_mono_right _ hc₀)
      _ = ((2 * c₀ : ℝ≥0) : ℝ≥0∞) • uniformMeasure (-1 : ℝ) 1 := by
          rw [smul_smul]; congr 1
  have hexp : ∀ {σ : Measure ℝ} [IsProbabilityMeasure σ] {d : ℝ≥0},
      σ ≤ (d : ℝ≥0∞) • uniformMeasure (-1 : ℝ) 1 →
      constrainedCoulombEnergy (1 / 2) (fun _ ↦ c) (fun _ ↦ (1 : ℝ)) σ =
        logEnergy σ + 2 * (c - logMutualEnergy σ μ₀) := fun {σ _ d} hσ ↦ by
    rw [constrainedCoulombEnergy_def, hν_eq, show (1 / 2 : ℝ)⁻¹ = 2 by norm_num,
      integral_sub (integrable_const c) (integrable_logPotential_of_le_smul_uniformMeasure hσ hc₀),
      integral_const, probReal_univ, one_smul, logMutualEnergy_def]
  rw [hexp hc₀, hexp hμ_dom, ← logEnergy_def]
  have hpos := logEnergy_add_sub_two_mul_pos hμ_dom hc₀ hne (by simp)
  linarith

end MeasureTheory

/-! ### Part 3: Discrete Orthogonal Polynomials and Discrete Coulomb Kernels -/

namespace Polynomial

/-- Mutual recursive definition of the discrete Gram--Schmidt monic polynomial sequence
`P_k^{(Λ, w)}` and its squared norms `h_k^{(Λ, w)} = ∑_{z ∈ Λ} P_k(z)^2 w(z)` on a finite node set
`Λ : Finset ℝ`. -/
def discreteGramSchmidtPair (Λ : Finset ℝ) (w : ℝ → ℝ) : ℕ → ℝ[X] × ℝ
  | 0 => (1, ∑ z ∈ Λ, w z)
  | k + 1 =>
    let Q : ℝ[X] := X ^ (k + 1) -
      ∑ j ∈ (Finset.range (k + 1)).attach,
        let prev := discreteGramSchmidtPair Λ w j.1
        C ((∑ z ∈ Λ, z ^ (k + 1) * prev.1.eval z * w z) / prev.2) * prev.1
    (Q, ∑ z ∈ Λ, (Q.eval z) ^ 2 * w z)
termination_by k => k
decreasing_by exact Finset.mem_range.mp j.2

/-- The `k`-th discrete Gram--Schmidt monic polynomial `P_k^{(Λ, w)}` on `Λ : Finset ℝ`. -/
def discreteGramSchmidtMonicPoly (Λ : Finset ℝ) (w : ℝ → ℝ) (k : ℕ) : ℝ[X] :=
  (discreteGramSchmidtPair Λ w k).1

/-- Definitional unfolding of `Polynomial.discreteGramSchmidtMonicPoly`. -/
theorem discreteGramSchmidtMonicPoly_def (Λ : Finset ℝ) (w : ℝ → ℝ) (k : ℕ) :
    discreteGramSchmidtMonicPoly Λ w k = (discreteGramSchmidtPair Λ w k).1 := rfl

/-- The `k`-th discrete Gram--Schmidt squared norm `h_k^{(Λ, w)} = ∑_{z ∈ Λ} P_k(z)^2 w(z)`. -/
def discreteGramSchmidtNormSq (Λ : Finset ℝ) (w : ℝ → ℝ) (k : ℕ) : ℝ :=
  (discreteGramSchmidtPair Λ w k).2

/-- Definitional unfolding of `Polynomial.discreteGramSchmidtNormSq`. -/
theorem discreteGramSchmidtNormSq_def (Λ : Finset ℝ) (w : ℝ → ℝ) (k : ℕ) :
    discreteGramSchmidtNormSq Λ w k = (discreteGramSchmidtPair Λ w k).2 := rfl

/-- Zero-th discrete Gram--Schmidt polynomial `P_0 = 1`. -/
@[simp, grind =] theorem discreteGramSchmidtMonicPoly_zero (Λ : Finset ℝ) (w : ℝ → ℝ) :
    discreteGramSchmidtMonicPoly Λ w 0 = 1 := by
  rw [discreteGramSchmidtMonicPoly_def, discreteGramSchmidtPair]

/-- Recursive formula for `discreteGramSchmidtMonicPoly Λ w (k + 1)`. -/
theorem discreteGramSchmidtMonicPoly_succ (Λ : Finset ℝ) (w : ℝ → ℝ) (k : ℕ) :
    discreteGramSchmidtMonicPoly Λ w (k + 1) =
      X ^ (k + 1) -
        ∑ j ∈ Finset.range (k + 1),
          C ((∑ z ∈ Λ, z ^ (k + 1) * (discreteGramSchmidtMonicPoly Λ w j).eval z * w z) /
              discreteGramSchmidtNormSq Λ w j) *
            discreteGramSchmidtMonicPoly Λ w j := by
  rw [discreteGramSchmidtMonicPoly_def, discreteGramSchmidtPair]
  dsimp only
  congr 1
  exact Finset.sum_attach (Finset.range (k + 1)) (fun j ↦
    C ((∑ z ∈ Λ, z ^ (k + 1) * (discreteGramSchmidtMonicPoly Λ w j).eval z * w z) /
        discreteGramSchmidtNormSq Λ w j) *
      discreteGramSchmidtMonicPoly Λ w j)

/-- Explicit sum formula for `discreteGramSchmidtNormSq Λ w k` for every `k : ℕ`. -/
theorem discreteGramSchmidtNormSq_eq (Λ : Finset ℝ) (w : ℝ → ℝ) (k : ℕ) :
    discreteGramSchmidtNormSq Λ w k =
      ∑ z ∈ Λ, ((discreteGramSchmidtMonicPoly Λ w k).eval z) ^ 2 * w z := by
  cases k with
  | zero =>
    rw [discreteGramSchmidtNormSq_def, discreteGramSchmidtPair]
    simp
  | succ m =>
    rw [discreteGramSchmidtNormSq_def, discreteGramSchmidtMonicPoly_def, discreteGramSchmidtPair]

/-- The `n`-particle discrete Coulomb correlation kernel `k_{Λ, w, n}(x, y)` on `Λ : Finset ℝ`,
extended by zero outside `Λ × Λ`. -/
def discreteCoulombKernel (Λ : Finset ℝ) (w : ℝ → ℝ) (n : ℕ) (x y : ℝ) : ℝ :=
  if x ∈ Λ ∧ y ∈ Λ then
    Real.sqrt (w x * w y) *
      ∑ k ∈ Finset.range n,
        (discreteGramSchmidtMonicPoly Λ w k).eval x *
          (discreteGramSchmidtMonicPoly Λ w k).eval y / discreteGramSchmidtNormSq Λ w k
  else 0

/-- Definitional unfolding of `Polynomial.discreteCoulombKernel`. -/
theorem discreteCoulombKernel_def (Λ : Finset ℝ) (w : ℝ → ℝ) (n : ℕ) (x y : ℝ) :
    discreteCoulombKernel Λ w n x y =
      if x ∈ Λ ∧ y ∈ Λ then
        Real.sqrt (w x * w y) *
          ∑ k ∈ Finset.range n,
            (discreteGramSchmidtMonicPoly Λ w k).eval x *
              (discreteGramSchmidtMonicPoly Λ w k).eval y / discreteGramSchmidtNormSq Λ w k
      else 0 := rfl

/-- `discreteCoulombKernel` vanishes at `n = 0`. -/
@[simp, grind =] theorem discreteCoulombKernel_zero (Λ : Finset ℝ) (w : ℝ → ℝ) (x y : ℝ) :
    discreteCoulombKernel Λ w 0 x y = 0 := by simp [discreteCoulombKernel_def]

/-- `discreteCoulombKernel` vanishes when `x ∉ Λ` or `y ∉ Λ`. -/
theorem discreteCoulombKernel_eq_zero_of_notMem (Λ : Finset ℝ) (w : ℝ → ℝ) (n : ℕ) {x y : ℝ}
    (h : x ∉ Λ ∨ y ∉ Λ) :
    discreteCoulombKernel Λ w n x y = 0 := by
  rw [discreteCoulombKernel_def, ite_eq_right_iff]
  rintro ⟨hx, hy⟩; rcases h with hx' | hy' <;> contradiction

/-- Symmetry of `discreteCoulombKernel` in `(x, y)`. -/
theorem discreteCoulombKernel_symm (Λ : Finset ℝ) (w : ℝ → ℝ) (n : ℕ) (x y : ℝ) :
    discreteCoulombKernel Λ w n x y = discreteCoulombKernel Λ w n y x := by
  rw [discreteCoulombKernel_def, discreteCoulombKernel_def]
  by_cases h : x ∈ Λ ∧ y ∈ Λ
  · have h' : y ∈ Λ ∧ x ∈ Λ := ⟨h.2, h.1⟩
    rw [ite_eq_left_iff.mpr fun hn ↦ (hn h).elim, ite_eq_left_iff.mpr fun hn ↦ (hn h').elim,
      mul_comm (w x) (w y)]
    congr 1; exact Finset.sum_congr rfl fun k _ ↦ by ring
  · have h' : ¬(y ∈ Λ ∧ x ∈ Λ) := fun ⟨hy, hx⟩ ↦ h ⟨hx, hy⟩
    simp [h, h']

private lemma discreteGramSchmidt_monic_and_natDegree (Λ : Finset ℝ) (w : ℝ → ℝ) :
    ∀ k : ℕ, (discreteGramSchmidtMonicPoly Λ w k).Monic ∧
      (discreteGramSchmidtMonicPoly Λ w k).natDegree = k := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    cases k with
    | zero => simp [monic_one]
    | succ m =>
      rw [discreteGramSchmidtMonicPoly_succ]
      set S : ℝ[X] := ∑ j ∈ Finset.range (m + 1),
        C ((∑ z ∈ Λ, z ^ (m + 1) * (discreteGramSchmidtMonicPoly Λ w j).eval z * w z) /
            discreteGramSchmidtNormSq Λ w j) * discreteGramSchmidtMonicPoly Λ w j
      have hdeg_lt : S.degree < (X ^ (m + 1) : ℝ[X]).degree := by
        refine (degree_sum_le (Finset.range (m + 1)) _).trans_lt ?_
        rw [degree_X_pow]
        refine (Finset.sup_lt_iff (by simp)).mpr fun j hj ↦ ?_
        have hjm : j < m + 1 := Finset.mem_range.mp hj
        calc (C _ * discreteGramSchmidtMonicPoly Λ w j).degree
            ≤ (C _).degree + (discreteGramSchmidtMonicPoly Λ w j).degree := degree_mul_le _ _
          _ ≤ 0 + (discreteGramSchmidtMonicPoly Λ w j).degree := by gcongr; exact degree_C_le
          _ ≤ ((discreteGramSchmidtMonicPoly Λ w j).natDegree : WithBot ℕ) := by
              rw [zero_add]; exact degree_le_natDegree
          _ = (j : WithBot ℕ) := by rw [(ih j hjm).2]
          _ < ((m + 1 : ℕ) : WithBot ℕ) := WithBot.coe_lt_coe.mpr hjm
      refine ⟨(monic_X_pow (m + 1)).sub_of_left hdeg_lt, ?_⟩
      have hdeg_eq : (X ^ (m + 1) - S).degree = (X ^ (m + 1) : ℝ[X]).degree :=
        degree_sub_eq_left_of_degree_lt hdeg_lt
      rw [degree_X_pow] at hdeg_eq
      exact natDegree_eq_of_degree_eq_some hdeg_eq

/-- Every `discreteGramSchmidtMonicPoly Λ w k` is monic of degree `k`. -/
theorem discreteGramSchmidtMonicPoly_monic (Λ : Finset ℝ) (w : ℝ → ℝ) (k : ℕ) :
    (discreteGramSchmidtMonicPoly Λ w k).Monic :=
  (discreteGramSchmidt_monic_and_natDegree Λ w k).1

/-- Every `discreteGramSchmidtMonicPoly Λ w k` has exact degree `k`. -/
theorem discreteGramSchmidtMonicPoly_natDegree (Λ : Finset ℝ) (w : ℝ → ℝ) (k : ℕ) :
    (discreteGramSchmidtMonicPoly Λ w k).natDegree = k :=
  (discreteGramSchmidt_monic_and_natDegree Λ w k).2

private lemma discreteGramSchmidtNormSq_nonneg {Λ : Finset ℝ} {w : ℝ → ℝ}
    (hw : ∀ z ∈ Λ, 0 ≤ w z) (k : ℕ) :
    0 ≤ discreteGramSchmidtNormSq Λ w k := by
  rw [discreteGramSchmidtNormSq_eq]
  exact Finset.sum_nonneg fun z hz ↦ mul_nonneg (sq_nonneg _) (hw z hz)

private lemma discreteCoulombKernel_eq_sum_factor {Λ : Finset ℝ} {w : ℝ → ℝ}
    (hw : ∀ z ∈ Λ, 0 ≤ w z) (n : ℕ) {x y : ℝ} (hx : x ∈ Λ) (hy : y ∈ Λ) :
    discreteCoulombKernel Λ w n x y =
      ∑ k ∈ Finset.range n,
        (Real.sqrt (w x) * (discreteGramSchmidtMonicPoly Λ w k).eval x /
            Real.sqrt (discreteGramSchmidtNormSq Λ w k)) *
          (Real.sqrt (w y) * (discreteGramSchmidtMonicPoly Λ w k).eval y /
            Real.sqrt (discreteGramSchmidtNormSq Λ w k)) := by
  rw [discreteCoulombKernel_def, ite_eq_left_iff.mpr fun hn ↦ (hn ⟨hx, hy⟩).elim,
    Real.sqrt_mul (hw x hx), Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  set hk := discreteGramSchmidtNormSq Λ w k
  have hnn : 0 ≤ hk := discreteGramSchmidtNormSq_nonneg hw k
  rcases eq_or_lt_of_le hnn with h0 | hpos
  · simp [← h0]
  · rw [div_mul_div_comm, Real.mul_self_sqrt hpos.le]; ring

/-- Diagonal nonnegativity of `discreteCoulombKernel` when `w ≥ 0` on `Λ`. -/
theorem discreteCoulombKernel_diag_nonneg {Λ : Finset ℝ} {w : ℝ → ℝ}
    (hw : ∀ z ∈ Λ, 0 ≤ w z) (n : ℕ) (x : ℝ) :
    0 ≤ discreteCoulombKernel Λ w n x x := by
  by_cases hx : x ∈ Λ
  · rw [discreteCoulombKernel_eq_sum_factor hw n hx hx]
    exact Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
  · rw [discreteCoulombKernel_eq_zero_of_notMem Λ w n (Or.inl hx)]

/-- Cauchy--Schwarz inequality for `discreteCoulombKernel` when `w ≥ 0` on `Λ`. -/
theorem abs_discreteCoulombKernel_le {Λ : Finset ℝ} {w : ℝ → ℝ}
    (hw : ∀ z ∈ Λ, 0 ≤ w z) (n : ℕ) (x y : ℝ) :
    |discreteCoulombKernel Λ w n x y| ≤
      Real.sqrt (discreteCoulombKernel Λ w n x x * discreteCoulombKernel Λ w n y y) := by
  by_cases hxy : x ∈ Λ ∧ y ∈ Λ
  · obtain ⟨hx, hy⟩ := hxy
    let a : ℕ → ℝ := fun k ↦ Real.sqrt (w x) *
      (discreteGramSchmidtMonicPoly Λ w k).eval x / Real.sqrt (discreteGramSchmidtNormSq Λ w k)
    let b : ℕ → ℝ := fun k ↦ Real.sqrt (w y) *
      (discreteGramSchmidtMonicPoly Λ w k).eval y / Real.sqrt (discreteGramSchmidtNormSq Λ w k)
    rw [discreteCoulombKernel_eq_sum_factor hw n hx hy,
      discreteCoulombKernel_eq_sum_factor hw n hx hx,
      discreteCoulombKernel_eq_sum_factor hw n hy hy]
    refine (Real.le_sqrt (abs_nonneg _) (mul_nonneg
      (Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _)
      (Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _))).mpr ?_
    rw [sq_abs]
    simpa only [sq] using Finset.sum_mul_sq_le_sq_mul_sq (Finset.range n) a b
  · have hor : x ∉ Λ ∨ y ∉ Λ := by tauto
    rw [discreteCoulombKernel_eq_zero_of_notMem Λ w n hor, abs_zero]
    exact Real.sqrt_nonneg _

/-- Strict positivity of `discreteGramSchmidtNormSq Λ w k` for all `k < Λ.card` when `w > 0` on
`Λ`. -/
theorem discreteGramSchmidtNormSq_pos {Λ : Finset ℝ} {w : ℝ → ℝ}
    (hw : ∀ z ∈ Λ, 0 < w z) {k : ℕ} (hk : k < Λ.card) :
    0 < discreteGramSchmidtNormSq Λ w k := by
  set P := discreteGramSchmidtMonicPoly Λ w k
  have hP_ne : P ≠ 0 := (discreteGramSchmidtMonicPoly_monic Λ w k).ne_zero
  have hex_z : ∃ z ∈ Λ, P.eval z ≠ 0 := by
    by_contra hall; push Not at hall
    have hsub : Λ.val ⊆ P.roots := Multiset.subset_iff.mpr fun z hz ↦
      (mem_roots hP_ne).mpr (hall z hz)
    have hcard : Λ.card ≤ P.natDegree := by
      calc Λ.card = Λ.val.toFinset.card := by simp
        _ ≤ P.roots.toFinset.card := Finset.card_le_card (Multiset.toFinset_subset.mpr hsub)
        _ ≤ P.roots.card := Multiset.toFinset_card_le _
        _ ≤ P.natDegree := card_roots' P
    rw [discreteGramSchmidtMonicPoly_natDegree] at hcard
    omega
  obtain ⟨z₀, hz₀, hne₀⟩ := hex_z
  rw [discreteGramSchmidtNormSq_eq]
  change 0 < ∑ z ∈ Λ, (P.eval z) ^ 2 * w z
  have hpos₀ : 0 < (P.eval z₀) ^ 2 * w z₀ := mul_pos (sq_pos_of_ne_zero hne₀) (hw z₀ hz₀)
  exact lt_of_lt_of_le hpos₀
    (Finset.single_le_sum (f := fun z ↦ (P.eval z) ^ 2 * w z)
      (fun z hz ↦ mul_nonneg (sq_nonneg _) (hw z hz).le) hz₀)

private lemma poly_basis_expand_discrete {P : ℕ → ℝ[X]}
    (hmonic : ∀ k, (P k).Monic) (hdeg : ∀ k, (P k).natDegree = k) :
    ∀ (m : ℕ) (Q : ℝ[X]), (Q = 0 ∨ Q.natDegree < m) →
      ∃ c : ℕ → ℝ, Q = ∑ j ∈ Finset.range m, C (c j) * P j := by
  intro m
  induction m with
  | zero =>
    intro Q hQ
    rcases hQ with rfl | hlt
    · exact ⟨fun _ ↦ 0, by simp⟩
    · omega
  | succ m ih =>
    intro Q hQ
    rcases hQ with rfl | hlt
    · exact ⟨fun _ ↦ 0, by simp⟩
    · let a := Q.coeff m
      let R := Q - C a * P m
      have hR : R = 0 ∨ R.natDegree < m := by
        by_cases hR0 : R = 0
        · exact Or.inl hR0
        · refine Or.inr ?_
          by_contra hge; push Not at hge
          have hcoeff0 : ∀ k, m ≤ k → R.coeff k = 0 := fun k hk ↦ by
            rw [coeff_sub, coeff_C_mul]
            rcases eq_or_lt_of_le hk with rfl | hmk
            · have hPm : (P m).coeff m = 1 := by
                have := (hmonic m).coeff_natDegree; rwa [hdeg m] at this
              dsimp only [a]; rw [hPm, mul_one, sub_self]
            · have hQ0 : Q.coeff k = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
              have hP0 : (P m).coeff k = 0 := coeff_eq_zero_of_natDegree_lt (by rw [hdeg m]; omega)
              rw [hQ0, hP0, mul_zero, sub_zero]
          exact leadingCoeff_ne_zero.mpr hR0 (hcoeff0 R.natDegree hge)
      obtain ⟨c₀, hc₀⟩ := ih R hR
      refine ⟨fun j ↦ if j = m then a else c₀ j, ?_⟩
      rw [Finset.sum_range_succ]
      simp only [↓reduceIte]
      have hsum : ∑ j ∈ Finset.range m, C (if j = m then a else c₀ j) * P j =
          ∑ j ∈ Finset.range m, C (c₀ j) * P j :=
        Finset.sum_congr rfl fun j hj ↦ by
          rw [ite_eq_right_iff.mpr fun hjm ↦ (Nat.ne_of_lt (Finset.mem_range.mp hj) hjm).elim]
      rw [hsum, ← hc₀]; dsimp only [R]; ring

/-- Discrete orthogonality of `discreteGramSchmidtMonicPoly Λ w` on indices `i, j < Λ.card` when
`w > 0` on `Λ`. -/
theorem sum_discreteGramSchmidtMonicPoly_mul {Λ : Finset ℝ} {w : ℝ → ℝ}
    (hw : ∀ z ∈ Λ, 0 < w z) {i j : ℕ} (hi : i < Λ.card) (hj : j < Λ.card) :
    ∑ z ∈ Λ, (discreteGramSchmidtMonicPoly Λ w i).eval z *
        (discreteGramSchmidtMonicPoly Λ w j).eval z * w z =
      if i = j then discreteGramSchmidtNormSq Λ w i else 0 := by
  set P := discreteGramSchmidtMonicPoly Λ w
  set h := discreteGramSchmidtNormSq Λ w
  have hortho_lt : ∀ k < Λ.card, ∀ m < k,
      ∑ z ∈ Λ, (P m).eval z * (P k).eval z * w z = 0 := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro hk m hmk
      cases k with
      | zero => omega
      | succ r =>
        have hsymm : ∀ l < r + 1, l ≠ m →
            ∑ z ∈ Λ, (P l).eval z * (P m).eval z * w z = 0 := fun l hlr hlm ↦ by
          rcases lt_or_gt_of_ne hlm with hlt | hgt
          · exact ih m hmk (hmk.trans hk) l hlt
          · have hcomm : ∀ z, (P l).eval z * (P m).eval z * w z =
                (P m).eval z * (P l).eval z * w z := fun _ ↦ by ring
            simp_rw [hcomm]; exact ih l hlr (hlr.trans hk) m hgt
        have hP_succ : ∀ z : ℝ, (P (r + 1)).eval z = z ^ (r + 1) -
            ∑ l ∈ Finset.range (r + 1),
              ((∑ u ∈ Λ, u ^ (r + 1) * (P l).eval u * w u) / h l) * (P l).eval z := fun z ↦ by
          dsimp only [P, h]
          rw [discreteGramSchmidtMonicPoly_succ, eval_sub, eval_pow, eval_X, eval_finsetSum]
          congr 1; exact Finset.sum_congr rfl fun l _ ↦ by simp [eval_mul, eval_C]
        have hsum_eq : ∑ z ∈ Λ, (P m).eval z * (P (r + 1)).eval z * w z =
            (∑ z ∈ Λ, z ^ (r + 1) * (P m).eval z * w z) -
              ∑ l ∈ Finset.range (r + 1),
                ((∑ u ∈ Λ, u ^ (r + 1) * (P l).eval u * w u) / h l) *
                  (∑ z ∈ Λ, (P l).eval z * (P m).eval z * w z) := by
          simp_rw [hP_succ, mul_sub, sub_mul, Finset.sum_sub_distrib, Finset.mul_sum,
            Finset.sum_mul]
          rw [Finset.sum_comm]
          congr 1
          · exact Finset.sum_congr rfl fun z _ ↦ by ring
          · refine Finset.sum_congr rfl fun l _ ↦ ?_
            exact Finset.sum_congr rfl fun z _ ↦ by ring
        rw [hsum_eq, Finset.sum_eq_single m
          (fun l hl hlm ↦ by rw [hsymm l (Finset.mem_range.mp hl) hlm, mul_zero])
          (fun hnot ↦ (hnot (Finset.mem_range.mpr hmk)).elim)]
        have hself : ∑ z ∈ Λ, (P m).eval z * (P m).eval z * w z = h m := by
          dsimp only [h, P]; rw [discreteGramSchmidtNormSq_eq]
          exact Finset.sum_congr rfl fun z _ ↦ by ring
        have hm_pos : 0 < h m := discreteGramSchmidtNormSq_pos hw (hmk.trans hk)
        rw [hself, div_mul_cancel₀ _ hm_pos.ne', sub_self]
  rcases lt_trichotomy i j with hij | rfl | hji
  · rw [ite_eq_right_iff.mpr fun heq ↦ (hij.ne heq).elim]; exact hortho_lt j hj i hij
  · simp only [↓reduceIte]; dsimp only [h, P]; rw [discreteGramSchmidtNormSq_eq]
    exact Finset.sum_congr rfl fun z _ ↦ by ring
  · rw [ite_eq_right_iff.mpr fun heq ↦ (hji.ne' heq).elim]
    have hcomm : ∀ z, (P i).eval z * (P j).eval z * w z = (P j).eval z * (P i).eval z * w z :=
      fun _ ↦ by ring
    simp_rw [hcomm]; exact hortho_lt i hi j hji

/-- Weighted polynomial reproduction on `Λ` for polynomials of degree `< n` when `w > 0` on `Λ` and
`n ≤ Λ.card`. -/
theorem sum_discreteCoulombKernel_mul_sqrt_eval {Λ : Finset ℝ} {w : ℝ → ℝ}
    (hw : ∀ z ∈ Λ, 0 < w z) {n : ℕ} (hn : n ≤ Λ.card) {Q : ℝ[X]}
    (hQ : Q = 0 ∨ Q.natDegree < n) {x : ℝ} (hx : x ∈ Λ) :
    ∑ y ∈ Λ, discreteCoulombKernel Λ w n x y * Real.sqrt (w y) * Q.eval y =
      Real.sqrt (w x) * Q.eval x := by
  obtain ⟨c, rfl⟩ := poly_basis_expand_discrete (discreteGramSchmidtMonicPoly_monic Λ w)
    (discreteGramSchmidtMonicPoly_natDegree Λ w) n Q hQ
  set P := discreteGramSchmidtMonicPoly Λ w
  set h := discreteGramSchmidtNormSq Λ w
  have hexp_lhs : ∑ y ∈ Λ, discreteCoulombKernel Λ w n x y * Real.sqrt (w y) *
      (∑ j ∈ Finset.range n, C (c j) * P j).eval y =
      Real.sqrt (w x) * ∑ k ∈ Finset.range n, (P k).eval x / h k *
        ∑ j ∈ Finset.range n, c j * (∑ y ∈ Λ, (P k).eval y * (P j).eval y * w y) := by
    calc ∑ y ∈ Λ, discreteCoulombKernel Λ w n x y * Real.sqrt (w y) *
            (∑ j ∈ Finset.range n, C (c j) * P j).eval y
        = ∑ y ∈ Λ, ∑ k ∈ Finset.range n, ∑ j ∈ Finset.range n,
            Real.sqrt (w x) * ((P k).eval x / h k) *
              (c j * ((P k).eval y * (P j).eval y * w y)) := by
          refine Finset.sum_congr rfl fun y hy ↦ ?_
          rw [discreteCoulombKernel_def, ite_eq_left_iff.mpr fun hn ↦ (hn ⟨hx, hy⟩).elim,
            Real.sqrt_mul (hw x hx).le, eval_finsetSum]
          simp_rw [Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          have hwy : Real.sqrt (w y) * Real.sqrt (w y) = w y := Real.mul_self_sqrt (hw y hy).le
          refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          simp only [eval_mul, eval_C]
          calc Real.sqrt (w x) * Real.sqrt (w y) *
                ((discreteGramSchmidtMonicPoly Λ w k).eval x *
                  (discreteGramSchmidtMonicPoly Λ w k).eval y / discreteGramSchmidtNormSq Λ w k) *
                Real.sqrt (w y) * (c j * (P j).eval y)
              = Real.sqrt (w x) * ((P k).eval x / h k) *
                  (c j * ((P k).eval y * (P j).eval y * (Real.sqrt (w y) * Real.sqrt (w y)))) := by
                dsimp only [P, h]; ring
            _ = _ := by rw [hwy]
      _ = ∑ k ∈ Finset.range n, ∑ j ∈ Finset.range n, ∑ y ∈ Λ,
            Real.sqrt (w x) * ((P k).eval x / h k) *
              (c j * ((P k).eval y * (P j).eval y * w y)) := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_comm
      _ = _ := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [← Finset.mul_sum, ← Finset.mul_sum, mul_assoc]
  rw [hexp_lhs, eval_finsetSum]
  congr 1
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk_lt : k < Λ.card := (Finset.mem_range.mp hk).trans_le hn
  rw [Finset.sum_eq_single k
    (fun j hj hjk ↦ by
      rw [sum_discreteGramSchmidtMonicPoly_mul hw hk_lt ((Finset.mem_range.mp hj).trans_le hn),
        ite_eq_right_iff.mpr fun heq ↦ (hjk.symm heq).elim, mul_zero])
    (fun hnot ↦ (hnot hk).elim),
    sum_discreteGramSchmidtMonicPoly_mul hw hk_lt hk_lt]
  simp only [↓reduceIte, eval_mul, eval_C]
  have hpos : 0 < h k := discreteGramSchmidtNormSq_pos hw hk_lt
  dsimp only [h] at hpos ⊢
  field_simp [hpos.ne']

/-- Projection idempotence of `discreteCoulombKernel` on `ℓ^2(Λ)` when `w > 0` on `Λ` and
`n ≤ Λ.card`. -/
theorem sum_discreteCoulombKernel_mul_self {Λ : Finset ℝ} {w : ℝ → ℝ}
    (hw : ∀ z ∈ Λ, 0 < w z) {n : ℕ} (hn : n ≤ Λ.card) (x y : ℝ) :
    ∑ z ∈ Λ, discreteCoulombKernel Λ w n x z * discreteCoulombKernel Λ w n z y =
      discreteCoulombKernel Λ w n x y := by
  by_cases hxy : x ∈ Λ ∧ y ∈ Λ
  · obtain ⟨hx, hy⟩ := hxy
    rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · simp
    let Qy : ℝ[X] := ∑ j ∈ Finset.range n,
      C ((discreteGramSchmidtMonicPoly Λ w j).eval y / discreteGramSchmidtNormSq Λ w j) *
        discreteGramSchmidtMonicPoly Λ w j
    have hQy_deg : Qy = 0 ∨ Qy.natDegree < n := by
      by_cases h0 : Qy = 0
      · exact Or.inl h0
      · refine Or.inr ((natDegree_sum_le _ _).trans_lt ?_)
        rw [Finset.fold_max_lt]
        refine ⟨hn_pos, fun j hj ↦ ?_⟩
        calc (C _ * discreteGramSchmidtMonicPoly Λ w j).natDegree
            ≤ (discreteGramSchmidtMonicPoly Λ w j).natDegree := natDegree_C_mul_le _ _
          _ = j := discreteGramSchmidtMonicPoly_natDegree Λ w j
          _ < n := Finset.mem_range.mp hj
    have hz_eq : ∀ z ∈ Λ, discreteCoulombKernel Λ w n z y =
        Real.sqrt (w y) * (Real.sqrt (w z) * Qy.eval z) := fun z hz ↦ by
      rw [discreteCoulombKernel_def, ite_eq_left_iff.mpr fun hn ↦ (hn ⟨hz, hy⟩).elim,
        Real.sqrt_mul (hw z hz).le, eval_finsetSum]
      have hsum : ∑ j ∈ Finset.range n,
          (C ((discreteGramSchmidtMonicPoly Λ w j).eval y / discreteGramSchmidtNormSq Λ w j) *
            discreteGramSchmidtMonicPoly Λ w j).eval z =
          ∑ j ∈ Finset.range n, (discreteGramSchmidtMonicPoly Λ w j).eval z *
            (discreteGramSchmidtMonicPoly Λ w j).eval y / discreteGramSchmidtNormSq Λ w j :=
        Finset.sum_congr rfl fun j _ ↦ by simp only [eval_mul, eval_C]; ring
      rw [hsum]; ring
    calc ∑ z ∈ Λ, discreteCoulombKernel Λ w n x z * discreteCoulombKernel Λ w n z y
        = Real.sqrt (w y) *
            ∑ z ∈ Λ, discreteCoulombKernel Λ w n x z * Real.sqrt (w z) * Qy.eval z := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun z hz ↦ by rw [hz_eq z hz]; ring
      _ = Real.sqrt (w y) * (Real.sqrt (w x) * Qy.eval x) := by
          rw [sum_discreteCoulombKernel_mul_sqrt_eval hw hn hQy_deg hx]
      _ = discreteCoulombKernel Λ w n x y := by
          rw [← hz_eq x hx, discreteCoulombKernel_symm]
  · have hor : x ∉ Λ ∨ y ∉ Λ := by tauto
    rw [discreteCoulombKernel_eq_zero_of_notMem Λ w n hor]
    refine Finset.sum_eq_zero fun z _ ↦ ?_
    rcases hor with hx | hy
    · rw [discreteCoulombKernel_eq_zero_of_notMem Λ w n (Or.inl hx), zero_mul]
    · rw [discreteCoulombKernel_eq_zero_of_notMem Λ w n (Or.inr hy), mul_zero]

/-- Trace identity `∑_{x ∈ Λ} discreteCoulombKernel Λ w n x x = n` when `w > 0` on `Λ` and
`n ≤ Λ.card`. -/
theorem sum_discreteCoulombKernel_diag {Λ : Finset ℝ} {w : ℝ → ℝ}
    (hw : ∀ z ∈ Λ, 0 < w z) {n : ℕ} (hn : n ≤ Λ.card) :
    ∑ x ∈ Λ, discreteCoulombKernel Λ w n x x = (n : ℝ) := by
  have hx_eq : ∀ x ∈ Λ, discreteCoulombKernel Λ w n x x =
      ∑ k ∈ Finset.range n,
        ((discreteGramSchmidtMonicPoly Λ w k).eval x *
          (discreteGramSchmidtMonicPoly Λ w k).eval x * w x) /
          discreteGramSchmidtNormSq Λ w k := fun x hx ↦ by
    rw [discreteCoulombKernel_def, ite_eq_left_iff.mpr fun hn ↦ (hn ⟨hx, hx⟩).elim,
      Real.sqrt_mul_self (hw x hx).le, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [Finset.sum_congr rfl hx_eq, Finset.sum_comm]
  have hk_eq : ∀ k ∈ Finset.range n,
      (∑ x ∈ Λ, ((discreteGramSchmidtMonicPoly Λ w k).eval x *
        (discreteGramSchmidtMonicPoly Λ w k).eval x * w x) /
        discreteGramSchmidtNormSq Λ w k) = (1 : ℝ) := fun k hk ↦ by
    have hk_lt : k < Λ.card := (Finset.mem_range.mp hk).trans_le hn
    rw [← Finset.sum_div, sum_discreteGramSchmidtMonicPoly_mul hw hk_lt hk_lt]
    simp only [↓reduceIte]
    exact div_self (discreteGramSchmidtNormSq_pos hw hk_lt).ne'
  rw [Finset.sum_congr rfl hk_eq, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]

/-- **Pauli exclusion / diagonal contraction bound**:
`0 ≤ discreteCoulombKernel Λ w n x x ≤ 1` for all `x : ℝ` whenever `w > 0` on `Λ` and
`n ≤ Λ.card`. -/
theorem discreteCoulombKernel_diag_le_one {Λ : Finset ℝ} {w : ℝ → ℝ}
    (hw : ∀ z ∈ Λ, 0 < w z) {n : ℕ} (hn : n ≤ Λ.card) (x : ℝ) :
    0 ≤ discreteCoulombKernel Λ w n x x ∧ discreteCoulombKernel Λ w n x x ≤ 1 := by
  refine ⟨discreteCoulombKernel_diag_nonneg (fun z hz ↦ (hw z hz).le) n x, ?_⟩
  by_cases hx : x ∈ Λ
  · have hproj := sum_discreteCoulombKernel_mul_self hw hn x x
    have hsq_le : (discreteCoulombKernel Λ w n x x) ^ 2 ≤ discreteCoulombKernel Λ w n x x := by
      calc (discreteCoulombKernel Λ w n x x) ^ 2
          = discreteCoulombKernel Λ w n x x * discreteCoulombKernel Λ w n x x := sq _
        _ ≤ ∑ z ∈ Λ, discreteCoulombKernel Λ w n x z * discreteCoulombKernel Λ w n z x :=
            Finset.single_le_sum
              (f := fun z ↦ discreteCoulombKernel Λ w n x z * discreteCoulombKernel Λ w n z x)
              (fun z _ ↦ by
                rw [discreteCoulombKernel_symm Λ w n z x]
                exact mul_self_nonneg _) hx
        _ = discreteCoulombKernel Λ w n x x := hproj
    nlinarith [sq_nonneg (discreteCoulombKernel Λ w n x x - 1)]
  · rw [discreteCoulombKernel_eq_zero_of_notMem Λ w n (Or.inl hx)]; exact zero_le_one

end Polynomial

end
