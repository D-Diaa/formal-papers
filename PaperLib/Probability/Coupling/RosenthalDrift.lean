module

public import PaperLib.Probability.Coupling.PseudoMinorization

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Kernel.Composition.ParallelComp
import TauCeti.Probability.Kernel.Composition.Power

/-!
# Rosenthal Drift-and-Minorization Convergence Rates

This module develops Rosenthal's quantitative total-variation convergence theory for Markov
transition kernels on arbitrary measurable spaces `(E, mE)` combining small-set Doeblin
minorization with bivariate and univariate Foster–Lyapunov drift conditions:

1. **Three-branch small-set coupling kernel**: `ProbabilityTheory.Kernel.smallSetCouplingKernel`,
   coupling identical states along the diagonal, distinct states in `C × C` via
   `splitCouplingMeasure`, and remaining pairs independently.
2. **Univariate and bivariate drift conditions**: `SatisfiesUnivariateDrift`,
   `SatisfiesBivariateDrift` (`[1, ∞)` in `ℝ`) and `SatisfiesUnivariateDriftENNReal`,
   `SatisfiesBivariateDriftENNReal` (`[1, ∞]` in `ℝ≥0∞`), with stationary moment bounds,
   univariate-to-bivariate transfer theorems, and a `Fin 2` separation witness.
3. **Bivariate residual operator and Rosenthal constant**: `Kernel.bivariateResidualApply`,
   `rosenthalDriftConst`, and support-supremum bounds for residual expectations.
4. **Rosenthal convergence bounds**: strong-induction master theorem for arbitrary finite joint
   measures `γ` (without `[MeasurableEq E]`), probability-measure and invariant-measure corollaries,
   and natural-exponent / one-step specializations.
5. **Sharpness and nontriviality witnesses**: a 4-state counterexample on `Fin 4` showing necessity
   of the shifted exponent `n + 1 - n₀` for `n₀ = 2`, plus `[Nontrivial]` drift witnesses.

## Main declarations

* `ProbabilityTheory.Kernel.smallSetCouplingKernel`,
  `ProbabilityTheory.Kernel.isCoupling_smallSetCouplingKernel_apply`,
  `ProbabilityTheory.Kernel.isMarkovKernel_smallSetCouplingKernel`,
  `ProbabilityTheory.Kernel.smallSetCouplingKernel_compl_diagonal_le_of_mem`,
  `ProbabilityTheory.Kernel.isCoupling_smallSetCouplingKernel_pow_comp`.
* `ProbabilityTheory.SatisfiesUnivariateDrift`, `ProbabilityTheory.SatisfiesBivariateDrift`,
  `ProbabilityTheory.SatisfiesUnivariateDriftENNReal`,
  `ProbabilityTheory.SatisfiesBivariateDriftENNReal`,
  `ProbabilityTheory.SatisfiesUnivariateDrift.integral_le_of_invariant`,
  `ProbabilityTheory.SatisfiesUnivariateDriftENNReal.lintegral_le_of_invariant`,
  `ProbabilityTheory.SatisfiesUnivariateDrift.satisfiesBivariateDrift`,
  `ProbabilityTheory.SatisfiesUnivariateDriftENNReal.satisfiesBivariateDriftENNReal`.
* `ProbabilityTheory.Kernel.bivariateResidualApply`, `ProbabilityTheory.rosenthalDriftConst`,
  `ProbabilityTheory.Kernel.integrable_bivariateResidual_of_support`,
  `ProbabilityTheory.Kernel.bivariateResidualApply_le_of_support`.
* `ProbabilityTheory.rosenthal_tvDist_div_two_pow_comp_marginal_le`,
  `ProbabilityTheory.rosenthal_tvDist_div_two_pow_comp_le`,
  `ProbabilityTheory.rosenthal_tvDist_div_two_pow_comp_invariant_le`,
  `ProbabilityTheory.rosenthal_tvDist_div_two_pow_apply_invariant_le`,
  `ProbabilityTheory.rosenthal_tvDist_div_two_pow_comp_le_nat`,
  `ProbabilityTheory.rosenthal_tvDist_div_two_pow_comp_le_one`.
* `ProbabilityTheory.exists_rosenthal_unshifted_counterexample_fin4`,
  `ProbabilityTheory.exists_satisfiesUnivariateDriftENNReal_not_real_bivariate`,
  `ProbabilityTheory.exists_satisfiesUnivariateDrift`,
  `ProbabilityTheory.exists_not_satisfiesUnivariateDrift`,
  `ProbabilityTheory.exists_satisfiesBivariateDrift`,
  `ProbabilityTheory.exists_not_satisfiesBivariateDrift`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter TauCeti
open scoped ENNReal NNReal Topology ProbabilityTheory

namespace ProbabilityTheory

/-! ### Internal Kernel Helpers -/

section InternalHelpers

private lemma kernel_pow_succ_left {E : Type*} [MeasurableSpace E] (κ : Kernel E E) (m : ℕ) :
    (κ ^ (m + 1) : Kernel E E) = κ ∘ₖ (κ ^ m) := by
  simpa only [Nat.add_comm m 1, pow_one] using Kernel.pow_add κ 1 m

private lemma isCoupling_comp_of_forall {E : Type*} [MeasurableSpace E]
    {K : Kernel (E × E) (E × E)} {η : Kernel E E}
    (hK : ∀ p : E × E, IsCoupling (K p) (η p.1) (η p.2))
    {γ : Measure (E × E)} {μ₁ μ₂ : Measure E} (hγ : IsCoupling γ μ₁ μ₂) :
    IsCoupling (K ∘ₘ γ) (η ∘ₘ μ₁) (η ∘ₘ μ₂) := by
  refine ⟨?_, ?_⟩ <;> (ext A hA)
  · rw [Measure.fst_apply hA, Measure.bind_apply (measurable_fst hA) K.aemeasurable,
      Measure.bind_apply hA η.aemeasurable]
    have hf : (fun p : E × E ↦ K p (Prod.fst ⁻¹' A)) = fun p ↦ η p.1 A := by
      ext p; rw [← Measure.fst_apply hA, (hK p).fst_eq]
    rw [hf, hγ.lintegral_comp_fst (η.measurable_coe hA).aemeasurable]
  · rw [Measure.snd_apply hA, Measure.bind_apply (measurable_snd hA) K.aemeasurable,
      Measure.bind_apply hA η.aemeasurable]
    have hf : (fun p : E × E ↦ K p (Prod.snd ⁻¹' A)) = fun p ↦ η p.2 A := by
      ext p; rw [← Measure.snd_apply hA, (hK p).snd_eq]
    rw [hf, hγ.lintegral_comp_snd (η.measurable_coe hA).aemeasurable]

private lemma fst_parallelComp_comp {E : Type*} [MeasurableSpace E]
    (κ₁ κ₂ : Kernel E E) [IsMarkovKernel κ₁] [IsMarkovKernel κ₂] (γ : Measure (E × E)) :
    ((κ₁ ∥ₖ κ₂) ∘ₘ γ).fst = κ₁ ∘ₘ γ.fst := by
  ext A hA
  rw [Measure.fst_apply hA, Measure.bind_apply (measurable_fst hA) (κ₁ ∥ₖ κ₂).aemeasurable,
    Measure.bind_apply hA κ₁.aemeasurable, Measure.fst,
    lintegral_map (κ₁.measurable_coe hA) measurable_fst]
  refine lintegral_congr fun p ↦ ?_
  rw [show Prod.fst ⁻¹' A = A ×ˢ (univ : Set E) by ext; simp, Kernel.parallelComp_apply_prod,
    measure_univ, mul_one]

private lemma snd_parallelComp_comp {E : Type*} [MeasurableSpace E]
    (κ₁ κ₂ : Kernel E E) [IsMarkovKernel κ₁] [IsMarkovKernel κ₂] (γ : Measure (E × E)) :
    ((κ₁ ∥ₖ κ₂) ∘ₘ γ).snd = κ₂ ∘ₘ γ.snd := by
  ext A hA
  rw [Measure.snd_apply hA, Measure.bind_apply (measurable_snd hA) (κ₁ ∥ₖ κ₂).aemeasurable,
    Measure.bind_apply hA κ₂.aemeasurable, Measure.snd,
    lintegral_map (κ₂.measurable_coe hA) measurable_snd]
  refine lintegral_congr fun p ↦ ?_
  rw [show Prod.snd ⁻¹' A = (univ : Set E) ×ˢ A by ext; simp, Kernel.parallelComp_apply_prod,
    measure_univ, one_mul]

private lemma eq_of_le_of_univ_eq {E : Type*} [MeasurableSpace E] {μ ν : Measure E}
    [IsFiniteMeasure μ] (hle : ν ≤ μ) (huniv : ν univ = μ univ) : ν = μ := by
  have : IsFiniteMeasure ν := isFiniteMeasure_of_le μ hle
  ext A hA
  have hsum : ν A + ν Aᶜ = μ A + μ Aᶜ := by
    rw [measure_add_measure_compl hA, measure_add_measure_compl hA, huniv]
  by_contra hne
  exact (ENNReal.add_lt_add_of_lt_of_le (measure_ne_top ν Aᶜ)
    (lt_of_le_of_ne (Measure.measure_mono_left hle A) hne)
    (Measure.measure_mono_left hle Aᶜ)).ne hsum

private lemma smallSetResidualDom {E : Type*} [MeasurableSpace E] (κ : Kernel E E)
    {C : Set E} (hC : MeasurableSet C) [DecidablePred (· ∈ C)] {ε : ℝ} {ν : Measure E}
    (hmin : IsSmallSetDoeblinMinorized κ C ε ν) (hε1 : ε ≤ 1) :
    ∀ x : E, ENNReal.ofReal ε • Kernel.const E ν x ≤
      Kernel.piecewise hC κ (Kernel.const E ν) x := fun x ↦ by
  rw [Kernel.const_apply, Kernel.piecewise_apply]
  split_ifs with hx
  · exact hmin.smul_le hx
  · rw [Kernel.const_apply]
    exact Measure.le_iff.2 fun B _ ↦ by
      simpa [_root_.smul_apply] using mul_le_mul_left (ENNReal.ofReal_le_one.mpr hε1) (ν B)

private lemma dirac_prod_eq_map {E : Type*} [MeasurableSpace E] (x : E) (π : Measure E)
    [SFinite π] : (Measure.dirac x).prod π = π.map (Prod.mk x) := by
  ext s hs
  rw [Measure.prod_apply hs, Measure.map_apply measurable_prodMk_left hs,
    lintegral_dirac' _ (measurable_measure_prodMk_left hs)]

private lemma comp_dirac_apply {E : Type*} [MeasurableSpace E] (η : Kernel E E) (x : E) :
    η ∘ₘ Measure.dirac x = η x := by
  ext A hA; rw [Measure.bind_apply hA η.aemeasurable, lintegral_dirac' _ (η.measurable_coe hA)]

end InternalHelpers

/-! ### Three-Branch Small-Set Coupling Kernel -/

namespace Kernel

section SmallSetCouplingKernel

variable {E : Type*} [MeasurableSpace E]

/-- **Three-branch small-set coupling kernel**:
- on the diagonal `(x, x)`, evolves identically via `Measure.map (fun z ↦ (z, z)) (κ x)`;
- on off-diagonal pairs `(x, y) ∈ C × C`, evolves via `splitCouplingMeasure (κ x) (κ y) ν ε`;
- on all other pairs `(x, y)`, evolves independently via `(κ x).prod (κ y)`. -/
def smallSetCouplingKernel (κ : Kernel E E) [MeasurableEq E]
    (C : Set E) (hC : MeasurableSet C) (ε : ℝ) (ν : Measure E) [IsProbabilityMeasure ν]
    (hmin : IsSmallSetDoeblinMinorized κ C ε ν) : Kernel (E × E) (E × E) := by
  classical
  let smulK : ℝ≥0∞ → Kernel (E × E) (E × E) → Kernel (E × E) (E × E) := fun c K ↦
    { toFun := fun p ↦ c • K p
      measurable' := Measure.measurable_of_measurable_coe _ fun _ hB ↦
        measurable_const.mul (K.measurable_coe hB) }
  let splitBranch : Kernel (E × E) (E × E) :=
    if hlt : ε < 1 then
      let κ' : Kernel E E := Kernel.piecewise hC κ (Kernel.const E ν)
      let hdom : ∀ x, ENNReal.ofReal ε • Kernel.const E ν x ≤ κ' x := fun x ↦ by
        rw [Kernel.const_apply, Kernel.piecewise_apply]
        split_ifs with hx
        · exact hmin.smul_le hx
        · rw [Kernel.const_apply]
          exact Measure.le_iff.2 fun B _ ↦ by
            simpa [_root_.smul_apply] using mul_le_mul_left (ENNReal.ofReal_le_one.mpr hlt.le) (ν B)
      let q : Kernel E E := doeblinResidualKernel κ' (Kernel.const E ν) ε hdom
      smulK (ENNReal.ofReal ε) (Kernel.const (E × E) ν.diagonalCoupling) +
        smulK (ENNReal.ofReal (1 - ε)) (q ∥ₖ q)
    else
      smulK (ENNReal.ofReal ε) (Kernel.const (E × E) ν.diagonalCoupling)
  exact Kernel.piecewise (measurableSet_diagonal (α := E))
    ((Kernel.copy E ∘ₖ κ).comap Prod.fst measurable_fst)
    (Kernel.piecewise (hC.prod hC) splitBranch (κ ∥ₖ κ))

variable (κ : Kernel E E) [MeasurableEq E]
  (C : Set E) (hC : MeasurableSet C) (ε : ℝ) (ν : Measure E) [IsProbabilityMeasure ν]
  (hmin : IsSmallSetDoeblinMinorized κ C ε ν)

/-- On the diagonal `(x, x)`, `smallSetCouplingKernel` evaluates to
`Measure.map (fun z ↦ (z, z)) (κ x)`. -/
@[simp, grind =]
theorem smallSetCouplingKernel_apply_diag (x : E) :
    smallSetCouplingKernel κ C hC ε ν hmin (x, x) = Measure.map (fun z ↦ (z, z)) (κ x) := by
  classical
  rw [smallSetCouplingKernel, Kernel.piecewise_apply,
    ite_eq_left_iff.mpr (fun h ↦ absurd (mem_diagonal x) h), Kernel.comap_apply,
    Kernel.comp_apply, Kernel.copy, Measure.deterministic_comp_eq_map]; rfl

variable [IsMarkovKernel κ]

/-- Off the diagonal and inside `C × C`, `smallSetCouplingKernel` evaluates to
`splitCouplingMeasure (κ x) (κ y) ν ε`. -/
theorem smallSetCouplingKernel_apply_of_mem_of_ne {x y : E} (hx : x ∈ C) (hy : y ∈ C)
    (hne : x ≠ y) :
    smallSetCouplingKernel κ C hC ε ν hmin (x, y) = splitCouplingMeasure (κ x) (κ y) ν ε := by
  classical
  have hmem : (x, y) ∈ C ×ˢ C := ⟨hx, hy⟩
  rw [smallSetCouplingKernel, Kernel.piecewise_apply,
    ite_eq_right (fun h ↦ absurd h (show (x, y) ∉ diagonal E from fun h ↦ hne h)),
    Kernel.piecewise_apply, ite_eq_left_iff.mpr (fun h ↦ absurd hmem h)]
  by_cases hlt : ε < 1
  · simp only [hlt, dite_true, _root_.add_apply, Kernel.coe_mk, Kernel.const_apply]
    let κ' : Kernel E E := Kernel.piecewise hC κ (Kernel.const E ν)
    have : IsFiniteKernel κ' := ⟨⟨1, ENNReal.one_lt_top, fun z ↦ by
      rw [Kernel.piecewise_apply]; split_ifs <;> simp⟩⟩
    have : IsFiniteKernel (doeblinResidualKernel κ' (Kernel.const E ν) ε
        (smallSetResidualDom κ hC hmin hlt.le)) :=
      isFiniteKernel_doeblinResidualKernel κ' (Kernel.const E ν) ε hlt
        (smallSetResidualDom κ hC hmin hlt.le)
    rw [Kernel.parallelComp_apply, doeblinResidualKernel_apply, doeblinResidualKernel_apply,
      Kernel.const_apply, Kernel.const_apply, Kernel.piecewise_apply, Kernel.piecewise_apply,
      ite_eq_left_iff.mpr (fun h ↦ absurd hx h), ite_eq_left_iff.mpr (fun h ↦ absurd hy h),
      splitCouplingMeasure_def]
  · simp only [hlt, dite_false, Kernel.coe_mk, Kernel.const_apply, splitCouplingMeasure_def,
      ENNReal.ofReal_of_nonpos (by linarith : 1 - ε ≤ 0), zero_smul, add_zero]

/-- Off the diagonal and outside `C × C`, `smallSetCouplingKernel` evaluates to `(κ x).prod (κ y)`.
-/
theorem smallSetCouplingKernel_apply_of_not_mem_of_ne {x y : E} (hnot : ¬ (x ∈ C ∧ y ∈ C))
    (hne : x ≠ y) :
    smallSetCouplingKernel κ C hC ε ν hmin (x, y) = (κ x).prod (κ y) := by
  classical
  rw [smallSetCouplingKernel, Kernel.piecewise_apply,
    ite_eq_right (fun h ↦ absurd h (show (x, y) ∉ diagonal E from fun h ↦ hne h)),
    Kernel.piecewise_apply, ite_eq_right (fun h ↦ absurd h (show (x, y) ∉ C ×ˢ C from hnot)),
    Kernel.parallelComp_apply]

/-- At every pair `p : E × E`, `smallSetCouplingKernel` couples `κ p.1` and `κ p.2`. -/
theorem isCoupling_smallSetCouplingKernel_apply (p : E × E) :
    IsCoupling (smallSetCouplingKernel κ C hC ε ν hmin p) (κ p.1) (κ p.2) := by
  rcases p with ⟨x, y⟩
  by_cases hxy : x = y
  · subst hxy
    rw [smallSetCouplingKernel_apply_diag, (κ x).measurePreserving_diagonal.map_eq]
    exact (κ x).isCoupling_diagonalCoupling
  · by_cases hmem : x ∈ C ∧ y ∈ C
    · rw [smallSetCouplingKernel_apply_of_mem_of_ne κ C hC ε ν hmin hmem.1 hmem.2 hxy]
      exact isCoupling_splitCouplingMeasure hmin.eps_nonneg (hmin.eps_le_one ⟨x, hmem.1⟩)
        (hmin.smul_le hmem.1) (hmin.smul_le hmem.2)
    · rw [smallSetCouplingKernel_apply_of_not_mem_of_ne κ C hC ε ν hmin hmem hxy]
      exact isCoupling_prod (κ x) (κ y)

/-- `smallSetCouplingKernel` is a Markov kernel on `E × E`. -/
theorem isMarkovKernel_smallSetCouplingKernel :
    IsMarkovKernel (smallSetCouplingKernel κ C hC ε ν hmin) :=
  ⟨fun p ↦ (isCoupling_smallSetCouplingKernel_apply κ C hC ε ν hmin p).isProbabilityMeasure⟩

/-- On `C × C`, the off-diagonal probability under `smallSetCouplingKernel` is at most
`ENNReal.ofReal (1 - ε)`. -/
theorem smallSetCouplingKernel_compl_diagonal_le_of_mem {x y : E} (hx : x ∈ C) (hy : y ∈ C) :
    smallSetCouplingKernel κ C hC ε ν hmin (x, y) (diagonal E)ᶜ ≤ ENNReal.ofReal (1 - ε) := by
  by_cases hxy : x = y
  · subst hxy
    rw [smallSetCouplingKernel_apply_diag, (κ x).measurePreserving_diagonal.map_eq,
      Measure.diagonalCoupling_apply (κ x) measurableSet_diagonal.compl]; simp
  · rw [smallSetCouplingKernel_apply_of_mem_of_ne κ C hC ε ν hmin hx hy hxy]
    exact splitCouplingMeasure_compl_diagonal_le hmin.eps_nonneg (hmin.eps_le_one ⟨x, hx⟩)
      (hmin.smul_le hx) (hmin.smul_le hy)

/-- Pushing a coupling `γ` of `μ₁, μ₂` along `smallSetCouplingKernel` couples `κ ∘ₘ μ₁` and
`κ ∘ₘ μ₂`. -/
theorem isCoupling_smallSetCouplingKernel_comp {γ : Measure (E × E)} {μ₁ μ₂ : Measure E}
    (hγ : IsCoupling γ μ₁ μ₂) :
    IsCoupling (smallSetCouplingKernel κ C hC ε ν hmin ∘ₘ γ) (κ ∘ₘ μ₁) (κ ∘ₘ μ₂) :=
  isCoupling_comp_of_forall (isCoupling_smallSetCouplingKernel_apply κ C hC ε ν hmin) hγ

/-- Iterating `smallSetCouplingKernel` `m` times preserves couplings of `(κ ^ m) ∘ₘ μ₁` and
`(κ ^ m) ∘ₘ μ₂`. -/
theorem isCoupling_smallSetCouplingKernel_pow_comp {γ : Measure (E × E)} {μ₁ μ₂ : Measure E}
    (hγ : IsCoupling γ μ₁ μ₂) (m : ℕ) :
    IsCoupling
      (((smallSetCouplingKernel κ C hC ε ν hmin ^ m : Kernel (E × E) (E × E))) ∘ₘ γ)
      (((κ ^ m : Kernel E E)) ∘ₘ μ₁) (((κ ^ m : Kernel E E)) ∘ₘ μ₂) := by
  induction m with
  | zero => simpa only [pow_zero, Kernel.one_def, Measure.id_comp] using hγ
  | succ m ih =>
    rw [kernel_pow_succ_left, kernel_pow_succ_left, ← Measure.comp_assoc, ← Measure.comp_assoc,
      ← Measure.comp_assoc]
    exact isCoupling_smallSetCouplingKernel_comp κ C hC ε ν hmin ih

end SmallSetCouplingKernel

end Kernel

/-! ### Univariate and Bivariate Drift Conditions -/

section DriftDefinitions

variable {E : Type*} [MeasurableSpace E]

/-- **Univariate Foster–Lyapunov drift condition (`[1, ∞)` in `ℝ`)**: geometric drift toward `C`
with Lyapunov function `V : E → [1, ∞)` and parameters `0 ≤ lam < 1`, `0 ≤ b`. -/
def SatisfiesUnivariateDrift (κ : Kernel E E) (C : Set E) (V : E → ℝ) (lam b : ℝ) : Prop :=
  0 ≤ lam ∧ lam < 1 ∧ 0 ≤ b ∧ Measurable V ∧ (∀ x, 1 ≤ V x) ∧ (∀ x, Integrable V (κ x)) ∧
    (∀ x ∈ C, ∫ y, V y ∂(κ x) ≤ lam * V x + b) ∧ (∀ x ∉ C, ∫ y, V y ∂(κ x) ≤ lam * V x)

/-- Definitional unfolding of `SatisfiesUnivariateDrift`. -/
theorem satisfiesUnivariateDrift_def (κ : Kernel E E) (C : Set E) (V : E → ℝ) (lam b : ℝ) :
    SatisfiesUnivariateDrift κ C V lam b =
      (0 ≤ lam ∧ lam < 1 ∧ 0 ≤ b ∧ Measurable V ∧ (∀ x, 1 ≤ V x) ∧ (∀ x, Integrable V (κ x)) ∧
        (∀ x ∈ C, ∫ y, V y ∂(κ x) ≤ lam * V x + b) ∧ (∀ x ∉ C, ∫ y, V y ∂(κ x) ≤ lam * V x)) := rfl

@[simp, grind =]
theorem satisfiesUnivariateDrift_iff {κ : Kernel E E} {C : Set E} {V : E → ℝ} {lam b : ℝ} :
    SatisfiesUnivariateDrift κ C V lam b ↔
      0 ≤ lam ∧ lam < 1 ∧ 0 ≤ b ∧ Measurable V ∧ (∀ x, 1 ≤ V x) ∧ (∀ x, Integrable V (κ x)) ∧
        (∀ x ∈ C, ∫ y, V y ∂(κ x) ≤ lam * V x + b) ∧ (∀ x ∉ C, ∫ y, V y ∂(κ x) ≤ lam * V x) :=
  Iff.rfl

/-- Indicator-function characterization of `SatisfiesUnivariateDrift`. -/
theorem satisfiesUnivariateDrift_iff_indicator {κ : Kernel E E} {C : Set E} {V : E → ℝ}
    {lam b : ℝ} :
    SatisfiesUnivariateDrift κ C V lam b ↔
      0 ≤ lam ∧ lam < 1 ∧ 0 ≤ b ∧ Measurable V ∧ (∀ x, 1 ≤ V x) ∧ (∀ x, Integrable V (κ x)) ∧
        ∀ x, ∫ y, V y ∂(κ x) ≤ lam * V x + C.indicator (fun _ ↦ b) x := by
  refine ⟨fun h ↦ ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, fun x ↦ by
    by_cases hx : x ∈ C
    · simpa [hx] using h.2.2.2.2.2.2.1 x hx
    · simpa [hx] using h.2.2.2.2.2.2.2 x hx⟩,
    fun h ↦ ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1,
      fun x hx ↦ by simpa [hx] using h.2.2.2.2.2.2 x,
      fun x hx ↦ by simpa [hx] using h.2.2.2.2.2.2 x⟩⟩

section UnivariateProjections
variable {κ : Kernel E E} {C : Set E} {V : E → ℝ} {lam b : ℝ}
theorem SatisfiesUnivariateDrift.lam_nonneg (h : SatisfiesUnivariateDrift κ C V lam b) :
    0 ≤ lam := h.1

theorem SatisfiesUnivariateDrift.lam_lt_one (h : SatisfiesUnivariateDrift κ C V lam b) :
    lam < 1 := h.2.1

theorem SatisfiesUnivariateDrift.b_nonneg (h : SatisfiesUnivariateDrift κ C V lam b) :
    0 ≤ b := h.2.2.1

theorem SatisfiesUnivariateDrift.measurable (h : SatisfiesUnivariateDrift κ C V lam b) :
    Measurable V := h.2.2.2.1

theorem SatisfiesUnivariateDrift.one_le (h : SatisfiesUnivariateDrift κ C V lam b) (x : E) :
    1 ≤ V x := h.2.2.2.2.1 x

theorem SatisfiesUnivariateDrift.integrable (h : SatisfiesUnivariateDrift κ C V lam b) (x : E) :
    Integrable V (κ x) := h.2.2.2.2.2.1 x

theorem SatisfiesUnivariateDrift.integral_le_of_mem (h : SatisfiesUnivariateDrift κ C V lam b)
    {x : E} (hx : x ∈ C) : ∫ y, V y ∂(κ x) ≤ lam * V x + b := h.2.2.2.2.2.2.1 x hx

theorem SatisfiesUnivariateDrift.integral_le_of_notMem (h : SatisfiesUnivariateDrift κ C V lam b)
    {x : E} (hx : x ∉ C) : ∫ y, V y ∂(κ x) ≤ lam * V x := h.2.2.2.2.2.2.2 x hx

/-- Global additive drift inequality `∫ y, V y ∂(κ x) ≤ lam * V x + b`. -/
theorem SatisfiesUnivariateDrift.integral_le_add (h : SatisfiesUnivariateDrift κ C V lam b)
    (x : E) : ∫ y, V y ∂(κ x) ≤ lam * V x + b := by
  by_cases hx : x ∈ C
  · exact h.integral_le_of_mem hx
  · linarith [h.integral_le_of_notMem hx, h.b_nonneg]
end UnivariateProjections

/-- **Bivariate drift condition (`[1, ∞)` in `ℝ`)**: geometric contraction of `h : E × E → [1, ∞)`
by `α⁻¹` (`1 < α`) under independent transitions `(κ x).prod (κ y)` outside `C × C`. -/
def SatisfiesBivariateDrift (κ : Kernel E E) (C : Set E) (h : E × E → ℝ) (α : ℝ) : Prop :=
  1 < α ∧ Measurable h ∧ (∀ p, 1 ≤ h p) ∧ (∀ x y, Integrable h ((κ x).prod (κ y))) ∧
    (∀ x y, ¬ (x ∈ C ∧ y ∈ C) → ∫ p, h p ∂((κ x).prod (κ y)) ≤ α⁻¹ * h (x, y))

theorem satisfiesBivariateDrift_def (κ : Kernel E E) (C : Set E) (h : E × E → ℝ) (α : ℝ) :
    SatisfiesBivariateDrift κ C h α =
      (1 < α ∧ Measurable h ∧ (∀ p, 1 ≤ h p) ∧ (∀ x y, Integrable h ((κ x).prod (κ y))) ∧
        (∀ x y, ¬ (x ∈ C ∧ y ∈ C) → ∫ p, h p ∂((κ x).prod (κ y)) ≤ α⁻¹ * h (x, y))) := rfl

@[simp, grind =]
theorem satisfiesBivariateDrift_iff {κ : Kernel E E} {C : Set E} {h : E × E → ℝ} {α : ℝ} :
    SatisfiesBivariateDrift κ C h α ↔
      1 < α ∧ Measurable h ∧ (∀ p, 1 ≤ h p) ∧ (∀ x y, Integrable h ((κ x).prod (κ y))) ∧
        (∀ x y, ¬ (x ∈ C ∧ y ∈ C) → ∫ p, h p ∂((κ x).prod (κ y)) ≤ α⁻¹ * h (x, y)) := Iff.rfl

section BivariateProjections
variable {κ : Kernel E E} {C : Set E} {h : E × E → ℝ} {α : ℝ}
theorem SatisfiesBivariateDrift.one_lt_alpha (hd : SatisfiesBivariateDrift κ C h α) : 1 < α := hd.1

theorem SatisfiesBivariateDrift.measurable (hd : SatisfiesBivariateDrift κ C h α) :
    Measurable h := hd.2.1

theorem SatisfiesBivariateDrift.one_le (hd : SatisfiesBivariateDrift κ C h α) (p : E × E) :
    1 ≤ h p := hd.2.2.1 p

theorem SatisfiesBivariateDrift.integrable (hd : SatisfiesBivariateDrift κ C h α) (x y : E) :
    Integrable h ((κ x).prod (κ y)) := hd.2.2.2.1 x y

theorem SatisfiesBivariateDrift.integral_le (hd : SatisfiesBivariateDrift κ C h α) {x y : E}
    (hxy : ¬ (x ∈ C ∧ y ∈ C)) : ∫ p, h p ∂((κ x).prod (κ y)) ≤ α⁻¹ * h (x, y) := hd.2.2.2.2 x y hxy
end BivariateProjections

/-- **Extended univariate drift condition (`[1, ∞]` in `ℝ≥0∞`)**: allows `V` to take `∞` while
requiring `lam < 1`, `b ≠ ∞`, `1 ≤ V x`, and `∫⁻ y, V y ∂(κ x) ≤ lam * V x + b 1_C(x)`. -/
def SatisfiesUnivariateDriftENNReal (κ : Kernel E E) (C : Set E) (V : E → ℝ≥0∞)
    (lam b : ℝ≥0∞) : Prop :=
  lam < 1 ∧ b ≠ ∞ ∧ Measurable V ∧ (∀ x, 1 ≤ V x) ∧
    (∀ x ∈ C, ∫⁻ y, V y ∂(κ x) ≤ lam * V x + b) ∧ (∀ x ∉ C, ∫⁻ y, V y ∂(κ x) ≤ lam * V x)

theorem satisfiesUnivariateDriftENNReal_def (κ : Kernel E E) (C : Set E) (V : E → ℝ≥0∞)
    (lam b : ℝ≥0∞) :
    SatisfiesUnivariateDriftENNReal κ C V lam b =
      (lam < 1 ∧ b ≠ ∞ ∧ Measurable V ∧ (∀ x, 1 ≤ V x) ∧
        (∀ x ∈ C, ∫⁻ y, V y ∂(κ x) ≤ lam * V x + b) ∧
        (∀ x ∉ C, ∫⁻ y, V y ∂(κ x) ≤ lam * V x)) := rfl

@[simp, grind =]
theorem satisfiesUnivariateDriftENNReal_iff {κ : Kernel E E} {C : Set E} {V : E → ℝ≥0∞}
    {lam b : ℝ≥0∞} :
    SatisfiesUnivariateDriftENNReal κ C V lam b ↔
      lam < 1 ∧ b ≠ ∞ ∧ Measurable V ∧ (∀ x, 1 ≤ V x) ∧
        (∀ x ∈ C, ∫⁻ y, V y ∂(κ x) ≤ lam * V x + b) ∧
        (∀ x ∉ C, ∫⁻ y, V y ∂(κ x) ≤ lam * V x) := Iff.rfl

/-- Indicator-function characterization of `SatisfiesUnivariateDriftENNReal`. -/
theorem satisfiesUnivariateDriftENNReal_iff_indicator {κ : Kernel E E} {C : Set E}
    {V : E → ℝ≥0∞} {lam b : ℝ≥0∞} :
    SatisfiesUnivariateDriftENNReal κ C V lam b ↔
      lam < 1 ∧ b ≠ ∞ ∧ Measurable V ∧ (∀ x, 1 ≤ V x) ∧
        ∀ x, ∫⁻ y, V y ∂(κ x) ≤ lam * V x + C.indicator (fun _ ↦ b) x := by
  refine ⟨fun h ↦ ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, fun x ↦ by
    by_cases hx : x ∈ C
    · simpa [hx] using h.2.2.2.2.1 x hx
    · simpa [hx] using h.2.2.2.2.2 x hx⟩,
    fun h ↦ ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1,
      fun x hx ↦ by simpa [hx] using h.2.2.2.2 x,
      fun x hx ↦ by simpa [hx] using h.2.2.2.2 x⟩⟩

section UnivariateENNRealProjections
variable {κ : Kernel E E} {C : Set E} {V : E → ℝ≥0∞} {lam b : ℝ≥0∞}
theorem SatisfiesUnivariateDriftENNReal.lam_lt_one
    (h : SatisfiesUnivariateDriftENNReal κ C V lam b) : lam < 1 := h.1

theorem SatisfiesUnivariateDriftENNReal.b_ne_top
    (h : SatisfiesUnivariateDriftENNReal κ C V lam b) : b ≠ ∞ := h.2.1

theorem SatisfiesUnivariateDriftENNReal.measurable
    (h : SatisfiesUnivariateDriftENNReal κ C V lam b) : Measurable V := h.2.2.1

theorem SatisfiesUnivariateDriftENNReal.one_le
    (h : SatisfiesUnivariateDriftENNReal κ C V lam b) (x : E) : 1 ≤ V x := h.2.2.2.1 x

theorem SatisfiesUnivariateDriftENNReal.lintegral_le_of_mem
    (h : SatisfiesUnivariateDriftENNReal κ C V lam b) {x : E} (hx : x ∈ C) :
    ∫⁻ y, V y ∂(κ x) ≤ lam * V x + b := h.2.2.2.2.1 x hx

theorem SatisfiesUnivariateDriftENNReal.lintegral_le_of_notMem
    (h : SatisfiesUnivariateDriftENNReal κ C V lam b) {x : E} (hx : x ∉ C) :
    ∫⁻ y, V y ∂(κ x) ≤ lam * V x := h.2.2.2.2.2 x hx

/-- Global additive drift inequality in `ℝ≥0∞`. -/
theorem SatisfiesUnivariateDriftENNReal.lintegral_le_add
    (h : SatisfiesUnivariateDriftENNReal κ C V lam b) (x : E) :
    ∫⁻ y, V y ∂(κ x) ≤ lam * V x + b := by
  by_cases hx : x ∈ C
  · exact h.lintegral_le_of_mem hx
  · exact (h.lintegral_le_of_notMem hx).trans le_self_add
end UnivariateENNRealProjections

/-- **Extended bivariate drift condition (`[1, ∞]` in `ℝ≥0∞`)**: allows `h` to take `∞` while
requiring `1 < α < ∞`, `1 ≤ h p`, and contraction outside `C × C`. -/
def SatisfiesBivariateDriftENNReal (κ : Kernel E E) (C : Set E) (h : E × E → ℝ≥0∞)
    (α : ℝ≥0∞) : Prop :=
  1 < α ∧ α ≠ ∞ ∧ Measurable h ∧ (∀ p, 1 ≤ h p) ∧
    (∀ x y, ¬ (x ∈ C ∧ y ∈ C) → ∫⁻ p, h p ∂((κ x).prod (κ y)) ≤ α⁻¹ * h (x, y))

theorem satisfiesBivariateDriftENNReal_def (κ : Kernel E E) (C : Set E) (h : E × E → ℝ≥0∞)
    (α : ℝ≥0∞) :
    SatisfiesBivariateDriftENNReal κ C h α =
      (1 < α ∧ α ≠ ∞ ∧ Measurable h ∧ (∀ p, 1 ≤ h p) ∧
        (∀ x y, ¬ (x ∈ C ∧ y ∈ C) → ∫⁻ p, h p ∂((κ x).prod (κ y)) ≤ α⁻¹ * h (x, y))) := rfl

@[simp, grind =]
theorem satisfiesBivariateDriftENNReal_iff {κ : Kernel E E} {C : Set E} {h : E × E → ℝ≥0∞}
    {α : ℝ≥0∞} :
    SatisfiesBivariateDriftENNReal κ C h α ↔
      1 < α ∧ α ≠ ∞ ∧ Measurable h ∧ (∀ p, 1 ≤ h p) ∧
        (∀ x y, ¬ (x ∈ C ∧ y ∈ C) → ∫⁻ p, h p ∂((κ x).prod (κ y)) ≤ α⁻¹ * h (x, y)) := Iff.rfl

section BivariateENNRealProjections
variable {κ : Kernel E E} {C : Set E} {h : E × E → ℝ≥0∞} {α : ℝ≥0∞}
theorem SatisfiesBivariateDriftENNReal.one_lt_alpha
    (hd : SatisfiesBivariateDriftENNReal κ C h α) : 1 < α := hd.1

theorem SatisfiesBivariateDriftENNReal.alpha_ne_top
    (hd : SatisfiesBivariateDriftENNReal κ C h α) : α ≠ ∞ := hd.2.1

theorem SatisfiesBivariateDriftENNReal.measurable
    (hd : SatisfiesBivariateDriftENNReal κ C h α) : Measurable h := hd.2.2.1

theorem SatisfiesBivariateDriftENNReal.one_le
    (hd : SatisfiesBivariateDriftENNReal κ C h α) (p : E × E) : 1 ≤ h p := hd.2.2.2.1 p

theorem SatisfiesBivariateDriftENNReal.lintegral_le
    (hd : SatisfiesBivariateDriftENNReal κ C h α) {x y : E} (hxy : ¬ (x ∈ C ∧ y ∈ C)) :
    ∫⁻ p, h p ∂((κ x).prod (κ y)) ≤ α⁻¹ * h (x, y) := hd.2.2.2.2 x y hxy
end BivariateENNRealProjections

end DriftDefinitions

/-! ### Stationary Moment Bounds and Univariate-to-Bivariate Transfer -/

section DriftTransfer

variable {E : Type*} [MeasurableSpace E]

/-- **Stationary moment bound under univariate drift (`ℝ`)**: if `π` is a `κ`-invariant
probability measure and `V` is `π`-integrable, then `∫ x, V x ∂π ≤ b / (1 - lam)`. -/
theorem SatisfiesUnivariateDrift.integral_le_of_invariant {κ : Kernel E E} {C : Set E}
    {V : E → ℝ} {lam b : ℝ} (h : SatisfiesUnivariateDrift κ C V lam b) {π : Measure E}
    [IsProbabilityMeasure π] (hπ : κ.Invariant π) (hV : Integrable V π) :
    ∫ x, V x ∂π ≤ b / (1 - lam) := by
  have hV_comp : Integrable V ((κ ∘ₖ Kernel.const Unit π) ()) := by
    rw [← Measure.comp_eq_comp_const_apply, hπ.def]; exact hV
  have heq : ∫ x, V x ∂π = ∫ x, ∫ y, V y ∂(κ x) ∂π := by
    conv_lhs => rw [← hπ.def]
    rw [Measure.comp_eq_comp_const_apply, Kernel.integral_comp hV_comp, Kernel.const_apply]
  have hle : ∫ x, ∫ y, V y ∂(κ x) ∂π ≤ ∫ x, (lam * V x + b) ∂π :=
    integral_mono (by simpa [Kernel.const_apply] using hV_comp.integral_comp)
      ((hV.const_mul lam).add (integrable_const b)) h.integral_le_add
  rw [integral_add (hV.const_mul lam) (integrable_const b), integral_const_mul,
    integral_const, probReal_univ, one_smul, ← heq] at hle
  rw [le_div_iff₀ (sub_pos.mpr h.lam_lt_one)]; linarith

/-- **Stationary moment bound under extended univariate drift (`ℝ≥0∞`)**: if `π` is a
`κ`-invariant probability measure with finite `∫⁻ x, V x ∂π`, then
`∫⁻ x, V x ∂π ≤ b / (1 - lam)`. -/
theorem SatisfiesUnivariateDriftENNReal.lintegral_le_of_invariant {κ : Kernel E E} {C : Set E}
    {V : E → ℝ≥0∞} {lam b : ℝ≥0∞} (h : SatisfiesUnivariateDriftENNReal κ C V lam b)
    {π : Measure E} [IsProbabilityMeasure π] (hπ : κ.Invariant π)
    (hV : ∫⁻ x, V x ∂π ≠ ∞) : ∫⁻ x, V x ∂π ≤ b / (1 - lam) := by
  have hle : ∫⁻ x, V x ∂π ≤ lam * ∫⁻ x, V x ∂π + b := by
    calc ∫⁻ x, V x ∂π = ∫⁻ x, ∫⁻ y, V y ∂(κ x) ∂π := by
          conv_lhs => rw [← hπ.def]
          exact Measure.lintegral_bind κ.aemeasurable h.measurable.aemeasurable
      _ ≤ ∫⁻ x, (lam * V x + b) ∂π := lintegral_mono h.lintegral_le_add
      _ = lam * (∫⁻ x, V x ∂π) + b := by
          rw [lintegral_add_right _ measurable_const, lintegral_const_mul _ h.measurable,
            lintegral_const, measure_univ, mul_one]
  have hsub : (1 - lam) * ∫⁻ x, V x ∂π ≤ b := by
    rw [ENNReal.sub_mul (fun _ _ ↦ hV), one_mul]; exact tsub_le_iff_left.mpr hle
  rwa [ENNReal.le_div_iff_mul_le (Or.inl (tsub_pos_of_lt h.lam_lt_one).ne')
    (Or.inl (tsub_le_self.trans_lt ENNReal.one_lt_top).ne), mul_comm]

/-- **Univariate-to-bivariate drift transfer (`ℝ`)**: if a Markov kernel `κ` on a nonempty space
satisfies univariate drift with `(C, V, lam, b)` and `d ≤ V x` outside `C` with
`b / (1 - lam) - 1 < d`, then `(V p.1 + V p.2) / 2` satisfies bivariate drift with rate
`(lam + b / (1 + d))⁻¹ > 1`. -/
theorem SatisfiesUnivariateDrift.satisfiesBivariateDrift [Nonempty E] {κ : Kernel E E}
    [IsMarkovKernel κ] {C : Set E} {V : E → ℝ} {lam b d : ℝ}
    (h : SatisfiesUnivariateDrift κ C V lam b) (hd : ∀ x ∉ C, d ≤ V x)
    (hd_gt : b / (1 - lam) - 1 < d) :
    lam + b / (1 + d) < 1 ∧ 1 < (lam + b / (1 + d))⁻¹ ∧
      SatisfiesBivariateDrift κ C (fun p ↦ (V p.1 + V p.2) / 2) ((lam + b / (1 + d))⁻¹) := by
  have h1lam : 0 < 1 - lam := sub_pos.mpr h.lam_lt_one
  have h1d : 0 < 1 + d := by linarith [div_nonneg h.b_nonneg h1lam.le]
  have hlt1 : lam + b / (1 + d) < 1 := by
    have hb_lt : b < (1 - lam) * (1 + d) := by
      have h1 : b / (1 - lam) < 1 + d := by linarith
      rwa [div_lt_iff₀ h1lam, mul_comm] at h1
    linarith [(div_lt_iff₀ h1d).mpr hb_lt]
  have hpos : 0 < lam + b / (1 + d) := by
    obtain ⟨x₀⟩ := ‹Nonempty E›
    have h1 : 1 ≤ lam * V x₀ + b :=
      (by simpa [probReal_univ] using
        integral_mono (integrable_const (1 : ℝ)) (h.integrable x₀) h.one_le :
          (1 : ℝ) ≤ ∫ y, V y ∂(κ x₀)).trans (h.integral_le_add x₀)
    by_contra hle; push Not at hle
    have hlam0 : lam = 0 := by linarith [h.lam_nonneg, div_nonneg h.b_nonneg h1d.le]
    have hb0 : b = 0 := by
      have : b ≤ 0 := (div_le_iff₀ h1d).mp (by linarith) |>.trans_eq (zero_mul _)
      linarith [h.b_nonneg]
    rw [hlam0, hb0, zero_mul, zero_add] at h1; linarith
  have hone_lt : 1 < (lam + b / (1 + d))⁻¹ := (one_lt_inv₀ hpos).mpr hlt1
  refine ⟨hlt1, hone_lt, hone_lt,
    ((h.measurable.comp measurable_fst).add (h.measurable.comp measurable_snd)).div_const 2,
    fun p ↦ by linarith [h.one_le p.1, h.one_le p.2],
    fun x y ↦ (((h.integrable x).comp_fst (κ y)).add ((h.integrable y).comp_snd (κ x))).div_const 2,
    fun x y hxy ↦ ?_⟩
  have h1 : Integrable (fun p : E × E ↦ V p.1) ((κ x).prod (κ y)) := (h.integrable x).comp_fst _
  have h2 : Integrable (fun p : E × E ↦ V p.2) ((κ x).prod (κ y)) := (h.integrable y).comp_snd _
  have hint_eq : ∫ p, (V p.1 + V p.2) / 2 ∂((κ x).prod (κ y)) =
      (∫ z, V z ∂(κ x) + ∫ w, V w ∂(κ y)) / 2 := by
    rw [integral_div, integral_add h1 h2, integral_prod _ h1, integral_prod _ h2]
    simp [probReal_univ]
  have hsum_le : ∫ z, V z ∂(κ x) + ∫ w, V w ∂(κ y) ≤ lam * V x + lam * V y + b := by
    by_cases hx : x ∈ C
    · linarith [h.integral_le_of_mem hx, h.integral_le_of_notMem (fun hy ↦ hxy ⟨hx, hy⟩)]
    · linarith [h.integral_le_of_notMem hx, h.integral_le_add y]
  have hV_ge : 1 + d ≤ V x + V y := by
    by_cases hx : x ∈ C
    · linarith [h.one_le x, hd y (fun hy ↦ hxy ⟨hx, hy⟩)]
    · linarith [hd x hx, h.one_le y]
  have hb_step : b / 2 ≤ b / (1 + d) * ((V x + V y) / 2) := by
    calc b / 2 = b / 2 * 1 := (mul_one _).symm
      _ ≤ b / 2 * ((V x + V y) / (1 + d)) :=
          mul_le_mul_of_nonneg_left ((one_le_div h1d).mpr hV_ge) (div_nonneg h.b_nonneg zero_le_two)
      _ = b / (1 + d) * ((V x + V y) / 2) := by ring
  rw [hint_eq, inv_inv]; linarith

/-- **Extended univariate-to-bivariate drift transfer (`ℝ≥0∞`)**: handles Lyapunov functions
`V : E → [1, ∞]` that may take `∞` (including on `Cᶜ`). Given `d : ℝ` with
`ENNReal.ofReal d ≤ V x` outside `C` and `b.toReal / (1 - lam.toReal) - 1 < d`, the average
`(V p.1 + V p.2) / 2` satisfies `SatisfiesBivariateDriftENNReal` with rate
`(lam + b / ENNReal.ofReal (1 + d))⁻¹ ∈ (1, ∞)`. -/
theorem SatisfiesUnivariateDriftENNReal.satisfiesBivariateDriftENNReal [Nonempty E]
    {κ : Kernel E E} [IsMarkovKernel κ] {C : Set E} {V : E → ℝ≥0∞} {lam b : ℝ≥0∞} {d : ℝ}
    (h : SatisfiesUnivariateDriftENNReal κ C V lam b) (hd : ∀ x ∉ C, ENNReal.ofReal d ≤ V x)
    (hd_gt : b.toReal / (1 - lam.toReal) - 1 < d) :
    lam + b / ENNReal.ofReal (1 + d) < 1 ∧ 1 < (lam + b / ENNReal.ofReal (1 + d))⁻¹ ∧
      (lam + b / ENNReal.ofReal (1 + d))⁻¹ ≠ ∞ ∧
      SatisfiesBivariateDriftENNReal κ C (fun p ↦ (V p.1 + V p.2) / 2)
        ((lam + b / ENNReal.ofReal (1 + d))⁻¹) := by
  have hlam_ne : lam ≠ ∞ := (h.lam_lt_one.trans ENNReal.one_lt_top).ne
  have h1lam : 0 < 1 - lam.toReal := sub_pos.mpr (by
    simpa [ENNReal.toReal_one] using ENNReal.toReal_strict_mono ENNReal.one_ne_top h.lam_lt_one)
  have h1d : 0 < 1 + d := by linarith [div_nonneg (ENNReal.toReal_nonneg (a := b)) h1lam.le]
  have hc_ne0 : ENNReal.ofReal (1 + d) ≠ 0 := (ENNReal.ofReal_pos.mpr h1d).ne'
  have hreal_lt1 : lam.toReal + b.toReal / (1 + d) < 1 := by
    have hb_lt : b.toReal < (1 - lam.toReal) * (1 + d) := by
      have h1 : b.toReal / (1 - lam.toReal) < 1 + d := by linarith
      rwa [div_lt_iff₀ h1lam, mul_comm] at h1
    linarith [(div_lt_iff₀ h1d).mpr hb_lt]
  have hlt1 : lam + b / ENNReal.ofReal (1 + d) < 1 := by
    have hof : lam + b / ENNReal.ofReal (1 + d) =
        ENNReal.ofReal (lam.toReal + b.toReal / (1 + d)) := by
      rw [ENNReal.ofReal_add ENNReal.toReal_nonneg (div_nonneg ENNReal.toReal_nonneg h1d.le),
        ENNReal.ofReal_toReal hlam_ne, ENNReal.ofReal_div_of_pos h1d,
        ENNReal.ofReal_toReal h.b_ne_top]
    rw [hof, ← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr hreal_lt1
  have hne0 : lam + b / ENNReal.ofReal (1 + d) ≠ 0 := by
    obtain ⟨x₀⟩ := ‹Nonempty E›
    have h1 : (1 : ℝ≥0∞) ≤ lam * V x₀ + b :=
      (by simpa using lintegral_mono (μ := κ x₀) h.one_le : (1 : ℝ≥0∞) ≤ _).trans
        (h.lintegral_le_add x₀)
    intro hzero
    rcases add_eq_zero.mp hzero with ⟨rfl, hdiv0⟩
    rcases ENNReal.div_eq_zero_iff.mp hdiv0 with rfl | htop
    · simp at h1
    · exact ENNReal.ofReal_ne_top htop
  have hone_lt : 1 < (lam + b / ENNReal.ofReal (1 + d))⁻¹ := by
    simpa [inv_one] using ENNReal.inv_lt_inv.mpr hlt1
  have hinv_netop : (lam + b / ENNReal.ofReal (1 + d))⁻¹ ≠ ∞ := ENNReal.inv_ne_top.mpr hne0
  refine ⟨hlt1, hone_lt, hinv_netop, hone_lt, hinv_netop,
    ((h.measurable.comp measurable_fst).add (h.measurable.comp measurable_snd)).div_const 2,
    fun p ↦ (by rw [one_add_one_eq_two, ENNReal.div_self two_ne_zero ENNReal.ofNat_ne_top] :
      (1 : ℝ≥0∞) = (1 + 1) / 2).trans_le
      (ENNReal.div_le_div_right (add_le_add (h.one_le p.1) (h.one_le p.2)) 2), fun x y hxy ↦ ?_⟩
  have hprod : ∫⁻ p, (V p.1 + V p.2) / 2 ∂((κ x).prod (κ y)) =
      ((∫⁻ z, V z ∂(κ x)) + ∫⁻ w, V w ∂(κ y)) / 2 := by
    simp_rw [div_eq_mul_inv]
    rw [lintegral_mul_const (f := fun p : E × E ↦ V p.1 + V p.2) _
        ((h.measurable.comp measurable_fst).add (h.measurable.comp measurable_snd)),
      lintegral_add_left (f := fun p : E × E ↦ V p.1) (h.measurable.comp measurable_fst),
      lintegral_prod (fun p : E × E ↦ V p.1) (h.measurable.comp measurable_fst).aemeasurable,
      lintegral_prod (fun p : E × E ↦ V p.2) (h.measurable.comp measurable_snd).aemeasurable]; simp
  have hsum_le : (∫⁻ z, V z ∂(κ x)) + ∫⁻ w, V w ∂(κ y) ≤ lam * V x + lam * V y + b := by
    by_cases hx : x ∈ C
    · exact (add_le_add (h.lintegral_le_of_mem hx)
        (h.lintegral_le_of_notMem (fun hy ↦ hxy ⟨hx, hy⟩))).trans_eq (by ac_rfl)
    · exact (add_le_add (h.lintegral_le_of_notMem hx) (h.lintegral_le_add y)).trans_eq (by ac_rfl)
  have hV_ge : ENNReal.ofReal (1 + d) ≤ V x + V y := by
    have hof_le : ENNReal.ofReal (1 + d) ≤ 1 + ENNReal.ofReal d :=
      ENNReal.ofReal_one ▸ ENNReal.ofReal_add_le
    by_cases hx : x ∈ C
    · exact hof_le.trans (add_le_add (h.one_le x) (hd y (fun hy ↦ hxy ⟨hx, hy⟩)))
    · exact hof_le.trans ((add_le_add (h.one_le y) (hd x hx)).trans_eq (add_comm _ _))
  have hb_step : b / 2 ≤ (b / ENNReal.ofReal (1 + d)) * ((V x + V y) / 2) := by
    calc b / 2 = (b / ENNReal.ofReal (1 + d)) * (ENNReal.ofReal (1 + d) / 2) := by
          simp only [div_eq_mul_inv]
          rw [← mul_assoc, mul_assoc b, ENNReal.inv_mul_cancel hc_ne0 ENNReal.ofReal_ne_top,
            mul_one]
      _ ≤ (b / ENNReal.ofReal (1 + d)) * ((V x + V y) / 2) :=
          mul_le_mul_right (ENNReal.div_le_div_right hV_ge 2) _
  rw [hprod, inv_inv, add_mul]
  calc ((∫⁻ z, V z ∂(κ x)) + ∫⁻ w, V w ∂(κ y)) / 2
      ≤ (lam * V x + lam * V y + b) / 2 := ENNReal.div_le_div_right hsum_le 2
    _ = lam * ((V x + V y) / 2) + b / 2 := by
        rw [ENNReal.add_div, ← mul_add]; simp only [div_eq_mul_inv, mul_assoc]
    _ ≤ lam * ((V x + V y) / 2) + (b / ENNReal.ofReal (1 + d)) * ((V x + V y) / 2) :=
        add_le_add le_rfl hb_step

end DriftTransfer

/-! ### Bivariate Residual Operator and Rosenthal Constant -/

section ResidualAndConst

variable {E : Type*} [MeasurableSpace E]

/-- **Bivariate residual operator** `\bar{R} h (x, y)`: expected value of `h` under the product of
the `n₀`-step Doeblin residual measures from `x` and `y`. -/
def Kernel.bivariateResidualApply (κ : Kernel E E) (n₀ : ℕ) (ν : Measure E) (ε : ℝ)
    (h : E × E → ℝ) (x y : E) : ℝ :=
  ∫ p, h p ∂((doeblinResidualMeasure ((κ ^ n₀) x) ν ε).prod
    (doeblinResidualMeasure ((κ ^ n₀) y) ν ε))

/-- Definitional unfolding of `Kernel.bivariateResidualApply`. -/
theorem Kernel.bivariateResidualApply_def (κ : Kernel E E) (n₀ : ℕ) (ν : Measure E) (ε : ℝ)
    (h : E × E → ℝ) (x y : E) :
    Kernel.bivariateResidualApply κ n₀ ν ε h x y =
      ∫ p, h p ∂((doeblinResidualMeasure ((κ ^ n₀) x) ν ε).prod
        (doeblinResidualMeasure ((κ ^ n₀) y) ν ε)) := rfl

/-- **Rosenthal constant** `B_{n₀} = max 1 (α ^ n₀ * (1 - ε) * M)`. -/
def rosenthalDriftConst (α : ℝ) (n₀ : ℕ) (ε M : ℝ) : ℝ := max 1 (α ^ n₀ * (1 - ε) * M)

/-- Definitional unfolding of `rosenthalDriftConst`. -/
theorem rosenthalDriftConst_def (α : ℝ) (n₀ : ℕ) (ε M : ℝ) :
    rosenthalDriftConst α n₀ ε M = max 1 (α ^ n₀ * (1 - ε) * M) := rfl

/-- `rosenthalDriftConst` is always at least `1`. -/
theorem one_le_rosenthalDriftConst (α : ℝ) (n₀ : ℕ) (ε M : ℝ) :
    1 ≤ rosenthalDriftConst α n₀ ε M := le_max_left _ _

/-- `rosenthalDriftConst` is always strictly positive. -/
theorem rosenthalConst_pos (α : ℝ) (n₀ : ℕ) (ε M : ℝ) :
    0 < rosenthalDriftConst α n₀ ε M := zero_lt_one.trans_le (one_le_rosenthalDriftConst α n₀ ε M)

/-- `α ^ n₀ * (1 - ε) * M ≤ rosenthalDriftConst α n₀ ε M`. -/
theorem le_rosenthalConst (α : ℝ) (n₀ : ℕ) (ε M : ℝ) :
    α ^ n₀ * (1 - ε) * M ≤ rosenthalDriftConst α n₀ ε M := le_max_right _ _

/-- `rosenthalDriftConst` is monotone in `M` whenever `0 ≤ α` and `ε ≤ 1`. -/
theorem rosenthalConst_mono_M {α : ℝ} (hα : 0 ≤ α) (n₀ : ℕ) {ε M₁ M₂ : ℝ}
    (hε1 : ε ≤ 1) (hM : M₁ ≤ M₂) :
    rosenthalDriftConst α n₀ ε M₁ ≤ rosenthalDriftConst α n₀ ε M₂ :=
  max_le_max_left 1 (mul_le_mul_of_nonneg_left hM
    (mul_nonneg (pow_nonneg hα n₀) (sub_nonneg.mpr hε1)))

/-- `rosenthalDriftConst` is monotone in `α` on `[0, ∞)` whenever `ε ≤ 1` and `0 ≤ M`. -/
theorem rosenthalConst_mono_α {α₁ α₂ : ℝ} (hα₁ : 0 ≤ α₁) (hα : α₁ ≤ α₂) (n₀ : ℕ) {ε M : ℝ}
    (hε1 : ε ≤ 1) (hM : 0 ≤ M) :
    rosenthalDriftConst α₁ n₀ ε M ≤ rosenthalDriftConst α₂ n₀ ε M :=
  max_le_max_left 1 (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hα₁ hα n₀) (sub_nonneg.mpr hε1)) hM)

private lemma doeblinResidualMeasure_eq_zero_of_eq_one {μ ν : Measure E} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (hdom : ENNReal.ofReal 1 • ν ≤ μ) :
    doeblinResidualMeasure μ ν 1 = 0 := by
  rw [ENNReal.ofReal_one, one_smul] at hdom
  have heq : ν = μ := eq_of_le_of_univ_eq hdom (by simp)
  ext A _; rw [doeblinResidualMeasure_apply, heq, ENNReal.ofReal_one, one_smul, sub_self]; simp

private lemma bivariateResidual_ae_mem_prod {κ : Kernel E E} [IsMarkovKernel κ]
    {n₀ : ℕ} {C : Set E} {ε : ℝ} {ν : Measure E}
    (hmin : IsSmallSetDoeblinMinorized (κ ^ n₀) C ε ν) (hε_lt : ε < 1)
    {D : Set E} (hD : MeasurableSet D) (hsupp : ∀ x ∈ C, ((κ ^ n₀) x) Dᶜ = 0)
    {x y : E} (hx : x ∈ C) (hy : y ∈ C) :
    ∀ᵐ p ∂((doeblinResidualMeasure ((κ ^ n₀) x) ν ε).prod
      (doeblinResidualMeasure ((κ ^ n₀) y) ν ε)), p ∈ D ×ˢ D := by
  have := hmin.isProbabilityMeasure
  have := isProbabilityMeasure_doeblinResidualMeasure hmin.eps_nonneg hε_lt (hmin.smul_le hx)
  have := isProbabilityMeasure_doeblinResidualMeasure hmin.eps_nonneg hε_lt (hmin.smul_le hy)
  have hnx : doeblinResidualMeasure ((κ ^ n₀) x) ν ε Dᶜ = 0 := by
    rw [doeblinResidualMeasure_apply_of_le (hmin.smul_le hx) hD.compl, hsupp x hx]; simp
  have hny : doeblinResidualMeasure ((κ ^ n₀) y) ν ε Dᶜ = 0 := by
    rw [doeblinResidualMeasure_apply_of_le (hmin.smul_le hy) hD.compl, hsupp y hy]; simp
  have hsub : (D ×ˢ D)ᶜ ⊆ (Dᶜ ×ˢ (univ : Set E)) ∪ ((univ : Set E) ×ˢ Dᶜ) := by
    rintro ⟨a, b⟩ hab; simp only [mem_compl_iff, mem_prod, not_and_or] at hab
    exact hab.imp (fun ha ↦ ⟨ha, mem_univ b⟩) (fun hb ↦ ⟨mem_univ a, hb⟩)
  have hnp : ((doeblinResidualMeasure ((κ ^ n₀) x) ν ε).prod
      (doeblinResidualMeasure ((κ ^ n₀) y) ν ε)) (D ×ˢ D)ᶜ = 0 :=
    le_antisymm ((measure_mono hsub).trans ((measure_union_le _ _).trans (by
      simp [Measure.prod_prod, hnx, hny]))) zero_le
  rw [ae_iff]; exact hnp

/-- **Support-bound integrability for the bivariate residual measure**: if `(κ ^ n₀) x` is
supported on a measurable set `D` for all `x ∈ C` and `0 ≤ h ≤ M` on `D × D`, then `h` is
integrable against the product of the `n₀`-step Doeblin residual measures for all `x, y ∈ C`. -/
theorem Kernel.integrable_bivariateResidual_of_support {κ : Kernel E E} [IsMarkovKernel κ]
    {n₀ : ℕ} {C : Set E} {ε : ℝ} {ν : Measure E}
    (hmin : IsSmallSetDoeblinMinorized (κ ^ n₀) C ε ν) {h : E × E → ℝ}
    (hh_meas : Measurable h) (hh_nonneg : ∀ p, 0 ≤ h p) {D : Set E} (hD : MeasurableSet D)
    (hsupp : ∀ x ∈ C, ((κ ^ n₀) x) Dᶜ = 0) {M : ℝ} (hM : ∀ p ∈ D ×ˢ D, h p ≤ M)
    {x y : E} (hx : x ∈ C) (hy : y ∈ C) :
    Integrable h ((doeblinResidualMeasure ((κ ^ n₀) x) ν ε).prod
      (doeblinResidualMeasure ((κ ^ n₀) y) ν ε)) := by
  have := hmin.isProbabilityMeasure
  rcases eq_or_lt_of_le (hmin.eps_le_one ⟨x, hx⟩) with rfl | hlt
  · rw [doeblinResidualMeasure_eq_zero_of_eq_one (hmin.smul_le hx), Measure.zero_prod]
    exact integrable_zero_measure
  · have := isProbabilityMeasure_doeblinResidualMeasure hmin.eps_nonneg hlt (hmin.smul_le hx)
    have := isProbabilityMeasure_doeblinResidualMeasure hmin.eps_nonneg hlt (hmin.smul_le hy)
    refine Integrable.mono' (integrable_const M) hh_meas.aestronglyMeasurable ?_
    filter_upwards [bivariateResidual_ae_mem_prod hmin hlt hD hsupp hx hy] with p hp
    rw [Real.norm_eq_abs, abs_of_nonneg (hh_nonneg p)]; exact hM p hp

/-- **Support-supremum bound for `\bar{R} h`**: if `(κ ^ n₀) x` is supported on a measurable set
`D` for all `x ∈ C` and `0 ≤ h ≤ M` on `D × D` (`0 ≤ M`), then
`Kernel.bivariateResidualApply κ n₀ ν ε h x y ≤ M` for all `x, y ∈ C`. -/
theorem Kernel.bivariateResidualApply_le_of_support {κ : Kernel E E} [IsMarkovKernel κ]
    {n₀ : ℕ} {C : Set E} {ε : ℝ} {ν : Measure E}
    (hmin : IsSmallSetDoeblinMinorized (κ ^ n₀) C ε ν) {h : E × E → ℝ}
    (hh_meas : Measurable h) (hh_nonneg : ∀ p, 0 ≤ h p) {D : Set E} (hD : MeasurableSet D)
    (hsupp : ∀ x ∈ C, ((κ ^ n₀) x) Dᶜ = 0) {M : ℝ} (hM_nonneg : 0 ≤ M)
    (hM : ∀ p ∈ D ×ˢ D, h p ≤ M) {x y : E} (hx : x ∈ C) (hy : y ∈ C) :
    Kernel.bivariateResidualApply κ n₀ ν ε h x y ≤ M := by
  have := hmin.isProbabilityMeasure
  rcases eq_or_lt_of_le (hmin.eps_le_one ⟨x, hx⟩) with rfl | hlt
  · rw [Kernel.bivariateResidualApply,
      doeblinResidualMeasure_eq_zero_of_eq_one (hmin.smul_le hx), Measure.zero_prod]
    simpa using hM_nonneg
  · have := isProbabilityMeasure_doeblinResidualMeasure hmin.eps_nonneg hlt (hmin.smul_le hx)
    have := isProbabilityMeasure_doeblinResidualMeasure hmin.eps_nonneg hlt (hmin.smul_le hy)
    have hint := Kernel.integrable_bivariateResidual_of_support hmin hh_meas hh_nonneg hD hsupp
      hM hx hy
    exact (integral_mono_ae hint (integrable_const M)
      ((bivariateResidual_ae_mem_prod hmin hlt hD hsupp hx hy).mono fun p hp ↦ hM p hp)).trans_eq
      (by simp [probReal_univ])

end ResidualAndConst

/-! ### Rosenthal's Drift-and-Minorization Convergence Theorem -/

section RosenthalTheorem

variable {E : Type*} [MeasurableSpace E]

private lemma integrable_and_integral_comp_le {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] {K : Kernel α β} {μ : Measure α}
    {f : β → ℝ} {g : α → ℝ} (hf_meas : Measurable f) (hf_nonneg : ∀ y, 0 ≤ f y)
    (hK_int : ∀ᵐ x ∂μ, Integrable f (K x)) (hK_le : ∀ᵐ x ∂μ, ∫ y, f y ∂(K x) ≤ g x)
    (hg_int : Integrable g μ) :
    Integrable f (K ∘ₘ μ) ∧ ∫ y, f y ∂(K ∘ₘ μ) ≤ ∫ x, g x ∂μ := by
  have hnorm_eq : ∀ x, ∫ y, ‖f y‖ ∂(K x) = ∫ y, f y ∂(K x) := fun x ↦
    integral_congr_ae (Eventually.of_forall fun y ↦ by
      dsimp only; rw [Real.norm_eq_abs, abs_of_nonneg (hf_nonneg y)])
  have hint_inner : Integrable (fun x ↦ ∫ y, ‖f y‖ ∂(K x)) μ := by
    refine Integrable.mono' hg_int
      (hf_meas.norm.stronglyMeasurable.integral_kernel).aestronglyMeasurable ?_
    filter_upwards [hK_le] with x hx
    rw [hnorm_eq x, Real.norm_eq_abs, abs_of_nonneg (integral_nonneg hf_nonneg)]; exact hx
  have hcomp_int : Integrable f ((K ∘ₖ Kernel.const Unit μ) ()) :=
    (ProbabilityTheory.integrable_comp_iff hf_meas.aestronglyMeasurable).mpr
      (by simpa [Kernel.const_apply] using ⟨hK_int, hint_inner⟩)
  refine ⟨by rwa [Measure.comp_eq_comp_const_apply], ?_⟩
  rw [Measure.comp_eq_comp_const_apply, Kernel.integral_comp hcomp_int, Kernel.const_apply]
  exact integral_mono_ae (by simpa only [hnorm_eq] using hint_inner) hg_int hK_le

/-- A bivariate drift condition on a nonempty measurable space forces the small set `C` to be
nonempty. -/
theorem SatisfiesBivariateDrift.nonempty_smallSet [Nonempty E] {κ : Kernel E E} [IsMarkovKernel κ]
    {C : Set E} {h : E × E → ℝ} {α : ℝ} (hd : SatisfiesBivariateDrift κ C h α) :
    C.Nonempty := by
  by_contra hne; rw [Set.not_nonempty_iff_eq_empty] at hne
  obtain ⟨x₀⟩ := ‹Nonempty E›
  let K : Kernel (E × E) (E × E) := κ ∥ₖ κ
  let μ : ℕ → Measure (E × E) := fun m ↦
    ((K ^ m : Kernel (E × E) (E × E))) ∘ₘ Measure.dirac (x₀, x₀)
  have hbound : ∀ m, Integrable h (μ m) ∧ ∫ p, h p ∂(μ m) ≤ (α⁻¹) ^ m * h (x₀, x₀) := fun m ↦ by
    induction m with
    | zero =>
      have h0 : μ 0 = Measure.dirac (x₀, x₀) := by simp [μ, Kernel.one_def]
      rw [h0, pow_zero, one_mul]
      refine ⟨⟨hd.measurable.aestronglyMeasurable, ?_⟩,
        by rw [integral_dirac' _ _ hd.measurable.stronglyMeasurable]⟩
      rw [hasFiniteIntegral_iff_eNorm, lintegral_dirac' _ hd.measurable.eNorm]; exact eNorm_lt_top
    | succ m ih =>
      have hstep : μ (m + 1) = K ∘ₘ μ m := by
        simp only [μ, kernel_pow_succ_left, ← Measure.comp_assoc]
      rw [hstep]
      have hcomp := integrable_and_integral_comp_le (K := K) (μ := μ m) hd.measurable
        (fun p ↦ zero_le_one.trans (hd.one_le p))
        (Eventually.of_forall fun p ↦ by
          rw [Kernel.parallelComp_apply]; exact hd.integrable p.1 p.2)
        (Eventually.of_forall fun p ↦ by
          rw [Kernel.parallelComp_apply]; exact hd.integral_le (by simp [hne]))
        (ih.1.const_mul α⁻¹)
      refine ⟨hcomp.1, hcomp.2.trans ?_⟩
      rw [integral_const_mul, pow_succ', mul_assoc]
      exact mul_le_mul_of_nonneg_left ih.2 (inv_nonneg.mpr (zero_le_one.trans hd.one_lt_alpha.le))
  have h1_le : ∀ m, 1 ≤ (α⁻¹) ^ m * h (x₀, x₀) := fun m ↦
    (by simpa [probReal_univ] using
      integral_mono (integrable_const (1 : ℝ)) (hbound m).1 hd.one_le :
        (1 : ℝ) ≤ ∫ p, h p ∂(μ m)).trans (hbound m).2
  have htend : Tendsto (fun m : ℕ ↦ (α⁻¹) ^ m * h (x₀, x₀)) atTop (𝓝 0) := by
    simpa only [zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr (zero_le_one.trans hd.one_lt_alpha.le))
        (inv_lt_one_of_one_lt₀ hd.one_lt_alpha)).mul_const (h (x₀, x₀))
  linarith [ge_of_tendsto htend (Eventually.of_forall h1_le)]

private lemma tvDist_div_two_pow_comp_marginal_le_real_univ {κ : Kernel E E} [IsMarkovKernel κ]
    (γ : Measure (E × E)) (n : ℕ) :
    tvDist ((κ ^ n : Kernel E E) ∘ₘ γ.fst) ((κ ^ n : Kernel E E) ∘ₘ γ.snd) / 2 ≤ γ.real univ := by
  have h1 : (((κ ^ n : Kernel E E) ∘ₘ γ.fst).real univ) = γ.real univ := by
    simp [Measure.real, Measure.fst_apply .univ]
  have h2 : (((κ ^ n : Kernel E E) ∘ₘ γ.snd).real univ) = γ.real univ := by
    simp [Measure.real, Measure.snd_apply .univ]
  have hle := tvDist_le_add (μ := (κ ^ n : Kernel E E) ∘ₘ γ.fst)
    (ν := (κ ^ n : Kernel E E) ∘ₘ γ.snd)
  rw [h1, h2] at hle; linarith

private lemma ae_mem_fst_restrict_prod {C : Set E} (hC : MeasurableSet C) (γ : Measure (E × E)) :
    ∀ᵐ x ∂(γ.restrict (C ×ˢ C)).fst, x ∈ C := by
  rw [ae_iff]; change (γ.restrict (C ×ˢ C)).fst Cᶜ = 0
  rw [Measure.fst_apply hC.compl, Measure.restrict_apply (measurable_fst hC.compl),
    show (Prod.fst ⁻¹' Cᶜ) ∩ (C ×ˢ C) = ∅ by ext ⟨a, b⟩; simp; tauto, measure_empty]

private lemma ae_mem_snd_restrict_prod {C : Set E} (hC : MeasurableSet C) (γ : Measure (E × E)) :
    ∀ᵐ y ∂(γ.restrict (C ×ˢ C)).snd, y ∈ C := by
  rw [ae_iff]; change (γ.restrict (C ×ˢ C)).snd Cᶜ = 0
  rw [Measure.snd_apply hC.compl, Measure.restrict_apply (measurable_snd hC.compl),
    show (Prod.snd ⁻¹' Cᶜ) ∩ (C ×ˢ C) = ∅ by ext ⟨a, b⟩; simp; tauto, measure_empty]

private lemma comp_restrict_minorization_decomp {κ : Kernel E E} [IsMarkovKernel κ] {n₀ : ℕ}
    {C : Set E} (hC : MeasurableSet C) [DecidablePred (· ∈ C)] {ε : ℝ} {ν : Measure E}
    [IsProbabilityMeasure ν] (hmin : IsSmallSetDoeblinMinorized (κ ^ n₀) C ε ν) (hε1 : ε < 1)
    {μ : Measure E} (hμC : ∀ᵐ x ∂μ, x ∈ C) :
    (κ ^ n₀ : Kernel E E) ∘ₘ μ =
      (ENNReal.ofReal ε * μ univ) • ν + ENNReal.ofReal (1 - ε) •
        (Kernel.doeblinResidualKernel (Kernel.piecewise hC (κ ^ n₀) (Kernel.const E ν))
          (Kernel.const E ν) ε (smallSetResidualDom (κ ^ n₀) hC hmin hε1.le) ∘ₘ μ) := by
  set q := Kernel.doeblinResidualKernel (Kernel.piecewise hC (κ ^ n₀) (Kernel.const E ν))
    (Kernel.const E ν) ε (smallSetResidualDom (κ ^ n₀) hC hmin hε1.le)
  ext A hA
  rw [Measure.bind_apply hA (κ ^ n₀).aemeasurable, _root_.add_apply, _root_.smul_apply,
    _root_.smul_apply, smul_eq_mul, smul_eq_mul, Measure.bind_apply hA q.aemeasurable]
  have hcongr : (fun x ↦ (κ ^ n₀) x A) =ᵐ[μ]
      fun x ↦ ENNReal.ofReal ε * ν A + ENNReal.ofReal (1 - ε) * q x A := by
    filter_upwards [hμC] with x hx
    have hsplit := smul_add_smul_doeblinResidualMeasure hε1.le (hmin.smul_le hx)
    have hqx : q x = doeblinResidualMeasure ((κ ^ n₀) x) ν ε := by
      rw [Kernel.doeblinResidualKernel_apply, Kernel.const_apply, Kernel.piecewise_apply,
        ite_eq_left_iff.mpr (fun h ↦ absurd hx h)]
    rw [hqx]
    simpa [_root_.add_apply, _root_.smul_apply, smul_eq_mul] using
      congrArg (fun m : Measure E ↦ m A) hsplit.symm
  rw [lintegral_congr_ae hcongr, lintegral_add_left measurable_const, lintegral_const,
    lintegral_const_mul _ (q.measurable_coe hA)]; ring

private lemma rosenthal_step_out {κ : Kernel E E} [IsMarkovKernel κ]
    {n₀ n j : ℕ} (hn_pos : 1 ≤ n) {C : Set E} (hC : MeasurableSet C)
    {ε α M : ℝ} {h : E × E → ℝ} (hdrift : SatisfiesBivariateDrift κ C h α)
    {γ : Measure (E × E)} [IsFiniteMeasure γ] (hγ_int : Integrable h γ)
    (hih : ∀ (γ' : Measure (E × E)) [IsFiniteMeasure γ'], Integrable h γ' →
      tvDist ((κ ^ (n - 1) : Kernel E E) ∘ₘ γ'.fst) ((κ ^ (n - 1) : Kernel E E) ∘ₘ γ'.snd) / 2 ≤
        (1 - ε) ^ j * γ'.real univ +
          (α⁻¹) ^ (((n - 1 : ℕ) : ℤ) + 1 - (n₀ : ℤ)) * (rosenthalDriftConst α n₀ ε M) ^ (j - 1) *
            ∫ p, h p ∂γ') :
    let γ_out := γ.restrict (C ×ˢ C)ᶜ
    tvDist ((κ ^ n : Kernel E E) ∘ₘ γ_out.fst) ((κ ^ n : Kernel E E) ∘ₘ γ_out.snd) / 2 ≤
      (1 - ε) ^ j * γ_out.real univ +
        (α⁻¹) ^ ((n : ℤ) + 1 - (n₀ : ℤ)) * (rosenthalDriftConst α n₀ ε M) ^ (j - 1) *
          ∫ p, h p ∂γ_out := by
  intro γ_out
  set B := rosenthalDriftConst α n₀ ε M
  have hinv_pos : 0 < α⁻¹ := inv_pos.mpr (zero_lt_one.trans hdrift.one_lt_alpha)
  have hpow_step : (κ ^ n : Kernel E E) = (κ ^ (n - 1) : Kernel E E) ∘ₖ κ := by
    simpa only [Nat.sub_add_cancel hn_pos, pow_one] using Kernel.pow_add κ (n - 1) 1
  set γ' : Measure (E × E) := (κ ∥ₖ κ) ∘ₘ γ_out
  have hγ'_comp := integrable_and_integral_comp_le (K := κ ∥ₖ κ) (μ := γ_out)
    hdrift.measurable (fun p ↦ zero_le_one.trans (hdrift.one_le p))
    (Eventually.of_forall fun p ↦ by
      rw [Kernel.parallelComp_apply]; exact hdrift.integrable p.1 p.2)
    ((ae_restrict_mem (hC.prod hC).compl).mono fun p hp ↦ by
      rw [Kernel.parallelComp_apply]; exact hdrift.integral_le hp)
    (hγ_int.restrict.const_mul α⁻¹)
  rw [hpow_step, ← Measure.comp_assoc, ← Measure.comp_assoc,
    ← fst_parallelComp_comp κ κ γ_out, ← snd_parallelComp_comp κ κ γ_out]
  refine (hih γ' hγ'_comp.1).trans ?_
  have hzpow : (α⁻¹) ^ (((n - 1 : ℕ) : ℤ) + 1 - (n₀ : ℤ)) * α⁻¹ =
      (α⁻¹) ^ ((n : ℤ) + 1 - (n₀ : ℤ)) := by
    rw [← zpow_add_one₀ hinv_pos.ne']; congr 1; omega
  have hB_pos : 0 < B := rosenthalConst_pos α n₀ ε M
  have hmul_le :
      (α⁻¹) ^ (((n - 1 : ℕ) : ℤ) + 1 - (n₀ : ℤ)) * B ^ (j - 1) * ∫ p, h p ∂γ' ≤
        (α⁻¹) ^ ((n : ℤ) + 1 - (n₀ : ℤ)) * B ^ (j - 1) * ∫ p, h p ∂γ_out := by
    calc (α⁻¹) ^ (((n - 1 : ℕ) : ℤ) + 1 - (n₀ : ℤ)) * B ^ (j - 1) * ∫ p, h p ∂γ'
        ≤ (α⁻¹) ^ (((n - 1 : ℕ) : ℤ) + 1 - (n₀ : ℤ)) * B ^ (j - 1) *
            (α⁻¹ * ∫ p, h p ∂γ_out) := by
          gcongr; simpa [integral_const_mul] using hγ'_comp.2
      _ = ((α⁻¹) ^ (((n - 1 : ℕ) : ℤ) + 1 - (n₀ : ℤ)) * α⁻¹) * B ^ (j - 1) *
            ∫ p, h p ∂γ_out := by ring
      _ = (α⁻¹) ^ ((n : ℤ) + 1 - (n₀ : ℤ)) * B ^ (j - 1) * ∫ p, h p ∂γ_out := by rw [hzpow]
  rw [show γ'.real univ = γ_out.real univ by simp [γ', Measure.real]]; linarith

private lemma rosenthal_step_in {κ : Kernel E E} [IsMarkovKernel κ]
    {n₀ n j : ℕ} (hn_ge : n₀ ≤ n) (hj : 1 ≤ j) {C : Set E} (hC : MeasurableSet C)
    {ε α M : ℝ} {ν : Measure E} {h : E × E → ℝ}
    (hmin : IsSmallSetDoeblinMinorized (κ ^ n₀) C ε ν) (hε1 : ε ≤ 1)
    (hdrift : SatisfiesBivariateDrift κ C h α)
    (hres_int : ∀ x ∈ C, ∀ y ∈ C, Integrable h ((doeblinResidualMeasure ((κ ^ n₀) x) ν ε).prod
      (doeblinResidualMeasure ((κ ^ n₀) y) ν ε)))
    (hres_le : ∀ x ∈ C, ∀ y ∈ C, Kernel.bivariateResidualApply κ n₀ ν ε h x y ≤ M)
    {γ : Measure (E × E)} [IsFiniteMeasure γ] (hγ_int : Integrable h γ)
    (hih : 2 ≤ j → ∀ (γ'' : Measure (E × E)) [IsFiniteMeasure γ''], Integrable h γ'' →
      tvDist ((κ ^ (n - n₀) : Kernel E E) ∘ₘ γ''.fst)
          ((κ ^ (n - n₀) : Kernel E E) ∘ₘ γ''.snd) / 2 ≤
        (1 - ε) ^ (j - 1) * γ''.real univ +
          (α⁻¹) ^ (((n - n₀ : ℕ) : ℤ) + 1 - (n₀ : ℤ)) *
            (rosenthalDriftConst α n₀ ε M) ^ (j - 1 - 1) * ∫ p, h p ∂γ'') :
    let γ_in := γ.restrict (C ×ˢ C)
    tvDist ((κ ^ n : Kernel E E) ∘ₘ γ_in.fst) ((κ ^ n : Kernel E E) ∘ₘ γ_in.snd) / 2 ≤
      (1 - ε) ^ j * γ_in.real univ +
        (α⁻¹) ^ ((n : ℤ) + 1 - (n₀ : ℤ)) * (rosenthalDriftConst α n₀ ε M) ^ (j - 1) *
          ∫ p, h p ∂γ_in := by
  intro γ_in
  have := hmin.isProbabilityMeasure
  set B := rosenthalDriftConst α n₀ ε M
  have hinv_pos : 0 < α⁻¹ := inv_pos.mpr (zero_lt_one.trans hdrift.one_lt_alpha)
  have hB_pos : 0 < B := rosenthalConst_pos α n₀ ε M
  have hnonneg : ∀ p, 0 ≤ h p := fun p ↦ zero_le_one.trans (hdrift.one_le p)
  have hint_nonneg : 0 ≤ ∫ p, h p ∂γ_in := integral_nonneg hnonneg
  have h1ε_nonneg : 0 ≤ 1 - ε := sub_nonneg.mpr hε1
  have hpow_n₀ : (κ ^ n : Kernel E E) = (κ ^ (n - n₀) : Kernel E E) ∘ₖ (κ ^ n₀) := by
    simpa only [Nat.sub_add_cancel hn_ge] using Kernel.pow_add κ (n - n₀) n₀
  rcases eq_or_lt_of_le hε1 with rfl | hε_lt
  · have hcomp_eq : ∀ (μ : Measure E), (∀ᵐ x ∂μ, x ∈ C) →
        (κ ^ n₀ : Kernel E E) ∘ₘ μ = μ univ • ν := fun μ hμC ↦ by
      ext A hA
      rw [Measure.bind_apply hA (κ ^ n₀).aemeasurable, _root_.smul_apply, smul_eq_mul,
        lintegral_congr_ae (hμC.mono fun x hx ↦ by
          have heq : ν = (κ ^ n₀) x :=
            eq_of_le_of_univ_eq (by simpa using hmin.smul_le hx) (by simp)
          rw [← heq]), lintegral_const, mul_comm]
    rw [hpow_n₀, ← Measure.comp_assoc, ← Measure.comp_assoc,
      hcomp_eq γ_in.fst (ae_mem_fst_restrict_prod hC γ),
      hcomp_eq γ_in.snd (ae_mem_snd_restrict_prod hC γ),
      show γ_in.fst univ = γ_in.snd univ by simp [Measure.fst_apply .univ, Measure.snd_apply .univ],
      tvDist_self, zero_div]
    positivity
  · classical
    set κ' : Kernel E E := Kernel.piecewise hC (κ ^ n₀) (Kernel.const E ν)
    set q : Kernel E E := Kernel.doeblinResidualKernel κ' (Kernel.const E ν) ε
      (smallSetResidualDom (κ ^ n₀) hC hmin hε_lt.le)
    have hq_markov : IsMarkovKernel q := ⟨fun x ↦ by
      have : IsProbabilityMeasure (κ' x) := by
        rw [Kernel.piecewise_apply]; split_ifs <;> infer_instance
      rw [Kernel.doeblinResidualKernel_apply, Kernel.const_apply]
      exact isProbabilityMeasure_doeblinResidualMeasure hmin.eps_nonneg hε_lt
        (smallSetResidualDom (κ ^ n₀) hC hmin hε_lt.le x)⟩
    set ξ : Measure E := (ENNReal.ofReal ε * γ_in univ) • ((κ ^ (n - n₀) : Kernel E E) ∘ₘ ν)
    have : IsFiniteMeasure ξ :=
      ⟨by simp [ξ, ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top γ_in univ)]⟩
    have hfin : ∀ μ : Measure E, [IsFiniteMeasure μ] →
        IsFiniteMeasure (ENNReal.ofReal (1 - ε) • μ) := fun μ _ ↦
      ⟨by simp [ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top μ univ)]⟩
    have := hfin ((κ ^ (n - n₀) : Kernel E E) ∘ₘ (q ∘ₘ γ_in.fst))
    have := hfin ((κ ^ (n - n₀) : Kernel E E) ∘ₘ (q ∘ₘ γ_in.snd))
    have htv_eq :
        tvDist ((κ ^ n : Kernel E E) ∘ₘ γ_in.fst) ((κ ^ n : Kernel E E) ∘ₘ γ_in.snd) / 2 =
          (1 - ε) * (tvDist ((κ ^ (n - n₀) : Kernel E E) ∘ₘ (q ∘ₘ γ_in.fst))
            ((κ ^ (n - n₀) : Kernel E E) ∘ₘ (q ∘ₘ γ_in.snd)) / 2) := by
      rw [hpow_n₀, ← Measure.comp_assoc, ← Measure.comp_assoc,
        comp_restrict_minorization_decomp hC hmin hε_lt (ae_mem_fst_restrict_prod hC γ),
        comp_restrict_minorization_decomp hC hmin hε_lt (ae_mem_snd_restrict_prod hC γ),
        show γ_in.fst univ = γ_in univ by simp [Measure.fst_apply .univ],
        show γ_in.snd univ = γ_in univ by simp [Measure.snd_apply .univ]]
      simp_rw [Measure.comp_add, Measure.comp_smul]
      change tvDist (ξ + ENNReal.ofReal (1 - ε) • ((κ ^ (n - n₀) : Kernel E E) ∘ₘ (q ∘ₘ γ_in.fst)))
        (ξ + ENNReal.ofReal (1 - ε) • ((κ ^ (n - n₀) : Kernel E E) ∘ₘ (q ∘ₘ γ_in.snd))) / 2 = _
      rw [tvDist_add_left_cancel, tvDist_smul ENNReal.ofReal_ne_top,
        ENNReal.toReal_ofReal h1ε_nonneg, mul_div_assoc]
    rw [htv_eq]
    by_cases hj1 : j = 1
    · subst hj1
      have htriv : tvDist ((κ ^ (n - n₀) : Kernel E E) ∘ₘ (q ∘ₘ γ_in.fst))
          ((κ ^ (n - n₀) : Kernel E E) ∘ₘ (q ∘ₘ γ_in.snd)) / 2 ≤ γ_in.real univ := by
        rw [← fst_parallelComp_comp q q γ_in, ← snd_parallelComp_comp q q γ_in]
        simpa [Measure.real] using
          tvDist_div_two_pow_comp_marginal_le_real_univ (κ := κ) ((q ∥ₖ q) ∘ₘ γ_in) (n - n₀)
      simpa only [pow_one] using (mul_le_mul_of_nonneg_left htriv h1ε_nonneg).trans
        (le_add_of_nonneg_right (by positivity))
    · have hj2 : 2 ≤ j := by omega
      set γ'' : Measure (E × E) := (q ∥ₖ q) ∘ₘ γ_in
      have hq_C : ∀ p : E × E, p ∈ C ×ˢ C → (q ∥ₖ q) p =
          (doeblinResidualMeasure ((κ ^ n₀) p.1) ν ε).prod
            (doeblinResidualMeasure ((κ ^ n₀) p.2) ν ε) := fun p hp ↦ by
        rw [Kernel.parallelComp_apply, Kernel.doeblinResidualKernel_apply,
          Kernel.doeblinResidualKernel_apply, Kernel.const_apply, Kernel.const_apply,
          Kernel.piecewise_apply, Kernel.piecewise_apply,
          ite_eq_left_iff.mpr (fun h ↦ absurd hp.1 h), ite_eq_left_iff.mpr (fun h ↦ absurd hp.2 h)]
      have hγ''_comp := integrable_and_integral_comp_le (K := q ∥ₖ q) (μ := γ_in)
        hdrift.measurable hnonneg
        ((ae_restrict_mem (hC.prod hC)).mono fun p hp ↦ by
          rw [hq_C p hp]; exact hres_int _ hp.1 _ hp.2)
        ((ae_restrict_mem (hC.prod hC)).mono fun p hp ↦ by
          rw [hq_C p hp]; exact hres_le _ hp.1 _ hp.2)
        (integrable_const M)
      rw [← fst_parallelComp_comp q q γ_in, ← snd_parallelComp_comp q q γ_in]
      have hzpow_n₀ : (α⁻¹) ^ (((n - n₀ : ℕ) : ℤ) + 1 - (n₀ : ℤ)) =
          (α⁻¹) ^ ((n : ℤ) + 1 - (n₀ : ℤ)) * α ^ n₀ := by
        rw [show (((n - n₀ : ℕ) : ℤ) + 1 - (n₀ : ℤ)) = ((n : ℤ) + 1 - (n₀ : ℤ)) - (n₀ : ℤ) by omega,
          zpow_sub₀ hinv_pos.ne', div_eq_mul_inv, zpow_natCast, inv_pow, inv_inv]
      have hstep1 : tvDist ((κ ^ (n - n₀) : Kernel E E) ∘ₘ γ''.fst)
            ((κ ^ (n - n₀) : Kernel E E) ∘ₘ γ''.snd) / 2 ≤
          (1 - ε) ^ (j - 1) * γ_in.real univ +
            (α⁻¹) ^ (((n - n₀ : ℕ) : ℤ) + 1 - (n₀ : ℤ)) * B ^ (j - 1 - 1) *
              (M * γ_in.real univ) := by
        refine (hih hj2 γ'' hγ''_comp.1).trans ?_
        rw [show γ''.real univ = γ_in.real univ by simp [γ'', Measure.real]]
        gcongr; simpa [integral_const, smul_eq_mul, mul_comm] using hγ''_comp.2
      refine (mul_le_mul_of_nonneg_left hstep1 h1ε_nonneg).trans ?_
      rw [mul_add, ← mul_assoc, show (1 - ε) * (1 - ε) ^ (j - 1) = (1 - ε) ^ j by
        conv_rhs => rw [← Nat.sub_add_cancel hj, pow_succ'], hzpow_n₀]
      refine add_le_add le_rfl ?_
      calc (1 - ε) * ((α⁻¹) ^ ((n : ℤ) + 1 - (n₀ : ℤ)) * α ^ n₀ * B ^ (j - 1 - 1) *
              (M * γ_in.real univ))
          = (α⁻¹) ^ ((n : ℤ) + 1 - (n₀ : ℤ)) * ((α ^ n₀ * (1 - ε) * M) *
              B ^ (j - 1 - 1)) * γ_in.real univ := by ring
        _ ≤ (α⁻¹) ^ ((n : ℤ) + 1 - (n₀ : ℤ)) * (B * B ^ (j - 1 - 1)) * γ_in.real univ := by
            gcongr; exact le_rosenthalConst α n₀ ε M
        _ = (α⁻¹) ^ ((n : ℤ) + 1 - (n₀ : ℤ)) * B ^ (j - 1) * γ_in.real univ := by
            rw [show B * B ^ (j - 1 - 1) = B ^ (j - 1) by
              conv_rhs => rw [← (show j - 1 - 1 + 1 = j - 1 by omega), pow_succ']]
        _ ≤ (α⁻¹) ^ ((n : ℤ) + 1 - (n₀ : ℤ)) * B ^ (j - 1) * ∫ p, h p ∂γ_in := by
            gcongr
            simpa using integral_mono (μ := γ_in) (integrable_const (1 : ℝ))
              hγ_int.restrict hdrift.one_le

/-- **Rosenthal's drift-and-minorization convergence theorem (master joint-measure form)**:
on any measurable space `(E, mE)` (without `[MeasurableEq E]`), if `κ ^ n₀` (`1 ≤ n₀`) satisfies
small-set Doeblin minorization on a measurable set `C`, `κ` satisfies bivariate drift with `(h, α)`,
and `\bar{R} h ≤ M` on `C × C`, then for every finite joint measure `γ` on `E × E` with
`Integrable h γ`, every `n : ℕ`, and every `1 ≤ j`,
`tvDist ((κ ^ n) ∘ₘ γ.fst) ((κ ^ n) ∘ₘ γ.snd) / 2 ≤ (1 - ε)^j * γ.real univ +
  (α⁻¹)^(n + 1 - n₀) * (rosenthalDriftConst α n₀ ε M)^(j - 1) * ∫ p, h p ∂γ`. -/
theorem rosenthal_tvDist_div_two_pow_comp_marginal_le {κ : Kernel E E} [IsMarkovKernel κ]
    {n₀ : ℕ} (hn₀ : 1 ≤ n₀) {C : Set E} (hC : MeasurableSet C) {ε : ℝ} {ν : Measure E}
    {h : E × E → ℝ} {α M : ℝ}
    (hmin : IsSmallSetDoeblinMinorized (κ ^ n₀) C ε ν) (hdrift : SatisfiesBivariateDrift κ C h α)
    (hres_int : ∀ x ∈ C, ∀ y ∈ C, Integrable h ((doeblinResidualMeasure ((κ ^ n₀) x) ν ε).prod
      (doeblinResidualMeasure ((κ ^ n₀) y) ν ε)))
    (hres_le : ∀ x ∈ C, ∀ y ∈ C, Kernel.bivariateResidualApply κ n₀ ν ε h x y ≤ M) (n : ℕ) :
    ∀ (γ : Measure (E × E)) [IsFiniteMeasure γ], Integrable h γ → ∀ j : ℕ, 1 ≤ j →
      tvDist ((κ ^ n : Kernel E E) ∘ₘ γ.fst) ((κ ^ n : Kernel E E) ∘ₘ γ.snd) / 2 ≤
        (1 - ε) ^ j * γ.real univ +
          (α⁻¹) ^ ((n : ℤ) + 1 - (n₀ : ℤ)) * (rosenthalDriftConst α n₀ ε M) ^ (j - 1) *
            ∫ p, h p ∂γ := by
  set B := rosenthalDriftConst α n₀ ε M
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro γ _ hγ_int j hj
    by_cases hγ0 : γ = 0
    · subst hγ0; simp
    have hE_ne : Nonempty E := by
      by_contra hE; have : IsEmpty E := not_nonempty_iff.mp hE
      exact hγ0 (Measure.eq_zero_of_isEmpty γ)
    have hε1 : ε ≤ 1 := hmin.eps_le_one hdrift.nonempty_smallSet
    by_cases hlt : n < n₀
    · have hα_ge1 : 1 ≤ (α⁻¹) ^ ((n : ℤ) + 1 - (n₀ : ℤ)) := by
        rw [show (n : ℤ) + 1 - (n₀ : ℤ) = -((n₀ - (n + 1) : ℕ) : ℤ) by omega,
          zpow_neg, zpow_natCast, inv_pow, inv_inv]
        exact one_le_pow₀ hdrift.one_lt_alpha.le
      have hreal_le_int : γ.real univ ≤ ∫ p, h p ∂γ := by
        simpa using integral_mono (integrable_const (1 : ℝ)) hγ_int hdrift.one_le
      have hdrift_ge : γ.real univ ≤ (α⁻¹) ^ ((n : ℤ) + 1 - (n₀ : ℤ)) * B ^ (j - 1) *
          ∫ p, h p ∂γ :=
        hreal_le_int.trans (by
          simpa only [one_mul] using mul_le_mul_of_nonneg_right
            (one_le_mul_of_one_le_of_one_le hα_ge1
              (one_le_pow₀ (one_le_rosenthalDriftConst α n₀ ε M)))
            (integral_nonneg fun p ↦ zero_le_one.trans (hdrift.one_le p)))
      linarith [tvDist_div_two_pow_comp_marginal_le_real_univ (κ := κ) γ n,
        mul_nonneg (pow_nonneg (sub_nonneg.mpr hε1) j) (measureReal_nonneg (μ := γ) (s := univ))]
    · have hn_ge : n₀ ≤ n := not_lt.mp hlt
      have hS : MeasurableSet (C ×ˢ C) := hC.prod hC
      set γ_in := γ.restrict (C ×ˢ C)
      set γ_out := γ.restrict (C ×ˢ C)ᶜ
      have hsplit : γ_in + γ_out = γ := Measure.restrict_add_restrict_compl hS
      have htv_split :
          tvDist ((κ ^ n : Kernel E E) ∘ₘ γ.fst) ((κ ^ n : Kernel E E) ∘ₘ γ.snd) / 2 ≤
            tvDist ((κ ^ n : Kernel E E) ∘ₘ γ_in.fst) ((κ ^ n : Kernel E E) ∘ₘ γ_in.snd) / 2 +
              tvDist ((κ ^ n : Kernel E E) ∘ₘ γ_out.fst)
                ((κ ^ n : Kernel E E) ∘ₘ γ_out.snd) / 2 := by
        rw [show γ.fst = γ_in.fst + γ_out.fst by
              rw [← hsplit, Measure.fst, Measure.map_add _ _ measurable_fst]; rfl,
          show γ.snd = γ_in.snd + γ_out.snd by
              rw [← hsplit, Measure.snd, Measure.map_add _ _ measurable_snd]; rfl,
          Measure.comp_add, Measure.comp_add]
        linarith [tvDist_add_le ((κ ^ n : Kernel E E) ∘ₘ γ_in.fst)
          ((κ ^ n : Kernel E E) ∘ₘ γ_out.fst) ((κ ^ n : Kernel E E) ∘ₘ γ_in.snd)
          ((κ ^ n : Kernel E E) ∘ₘ γ_out.snd)]
      have hreal_split : γ.real univ = γ_in.real univ + γ_out.real univ := by
        rw [← hsplit, Measure.real, _root_.add_apply,
          ENNReal.toReal_add (measure_ne_top γ_in _) (measure_ne_top γ_out _)]; rfl
      have hout := rosenthal_step_out (hn₀.trans hn_ge) hC hdrift hγ_int
        (fun γ' _ hγ' ↦ ih (n - 1) (by omega) γ' hγ' j hj)
      have hin := rosenthal_step_in hn_ge hj hC hmin hε1 hdrift hres_int hres_le hγ_int
        (fun hj2 γ'' _ hγ'' ↦ ih (n - n₀) (by omega) γ'' hγ'' (j - 1) (by omega))
      calc tvDist ((κ ^ n : Kernel E E) ∘ₘ γ.fst) ((κ ^ n : Kernel E E) ∘ₘ γ.snd) / 2
          ≤ _ := htv_split
        _ ≤ _ := add_le_add hin hout
        _ = (1 - ε) ^ j * γ.real univ +
              (α⁻¹) ^ ((n : ℤ) + 1 - (n₀ : ℤ)) * B ^ (j - 1) * ∫ p, h p ∂γ := by
            rw [hreal_split, (integral_add_compl hS hγ_int).symm]; ring

section RosenthalCorollaries

variable {κ : Kernel E E} [IsMarkovKernel κ] {n₀ : ℕ} {C : Set E} {ε : ℝ} {ν : Measure E}
  {h : E × E → ℝ} {α M : ℝ}
  (hn₀ : 1 ≤ n₀) (hC : MeasurableSet C) (hmin : IsSmallSetDoeblinMinorized (κ ^ n₀) C ε ν)
  (hdrift : SatisfiesBivariateDrift κ C h α)
  (hres_int : ∀ x ∈ C, ∀ y ∈ C, Integrable h ((doeblinResidualMeasure ((κ ^ n₀) x) ν ε).prod
    (doeblinResidualMeasure ((κ ^ n₀) y) ν ε)))
  (hres_le : ∀ x ∈ C, ∀ y ∈ C, Kernel.bivariateResidualApply κ n₀ ν ε h x y ≤ M)

include hn₀ hC hmin hdrift hres_int hres_le in
/-- **Rosenthal convergence bound for arbitrary initial probability measures `μ₀, ν₀`**. -/
theorem rosenthal_tvDist_div_two_pow_comp_le {μ₀ ν₀ : Measure E} [IsProbabilityMeasure μ₀]
    [IsProbabilityMeasure ν₀] (hint : Integrable h (μ₀.prod ν₀)) (n j : ℕ) (hj : 1 ≤ j) :
    tvDist ((κ ^ n : Kernel E E) ∘ₘ μ₀) ((κ ^ n : Kernel E E) ∘ₘ ν₀) / 2 ≤
      (1 - ε) ^ j + (α⁻¹) ^ ((n : ℤ) + 1 - (n₀ : ℤ)) * (rosenthalDriftConst α n₀ ε M) ^ (j - 1) *
        ∫ p, h p ∂(μ₀.prod ν₀) := by
  simpa [Measure.fst_prod, Measure.snd_prod, probReal_univ] using
    rosenthal_tvDist_div_two_pow_comp_marginal_le hn₀ hC hmin hdrift hres_int hres_le
      n (μ₀.prod ν₀) hint j hj

include hn₀ hC hmin hdrift hres_int hres_le in
/-- **Rosenthal convergence bound toward a `κ`-invariant probability measure `π`**. -/
theorem rosenthal_tvDist_div_two_pow_comp_invariant_le {μ₀ π : Measure E} [IsProbabilityMeasure μ₀]
    [IsProbabilityMeasure π] (hπ : κ.Invariant π) (hint : Integrable h (μ₀.prod π)) (n j : ℕ)
    (hj : 1 ≤ j) :
    tvDist ((κ ^ n : Kernel E E) ∘ₘ μ₀) π / 2 ≤
      (1 - ε) ^ j + (α⁻¹) ^ ((n : ℤ) + 1 - (n₀ : ℤ)) * (rosenthalDriftConst α n₀ ε M) ^ (j - 1) *
        ∫ p, h p ∂(μ₀.prod π) := by
  simpa only [hπ.pow_comp n] using
    rosenthal_tvDist_div_two_pow_comp_le hn₀ hC hmin hdrift hres_int hres_le
      (μ₀ := μ₀) (ν₀ := π) hint n j hj

include hn₀ hC hmin hdrift hres_int hres_le in
/-- **Rosenthal convergence bound from a starting state `x : E` toward an invariant probability
measure `π`**. -/
theorem rosenthal_tvDist_div_two_pow_apply_invariant_le {π : Measure E} [IsProbabilityMeasure π]
    (hπ : κ.Invariant π) (x : E) (hint : Integrable (fun y ↦ h (x, y)) π) (n j : ℕ) (hj : 1 ≤ j) :
    tvDist ((κ ^ n : Kernel E E) x) π / 2 ≤
      (1 - ε) ^ j + (α⁻¹) ^ ((n : ℤ) + 1 - (n₀ : ℤ)) * (rosenthalDriftConst α n₀ ε M) ^ (j - 1) *
        ∫ y, h (x, y) ∂π := by
  have hmap_int : Integrable h ((Measure.dirac x).prod π) := by
    rw [dirac_prod_eq_map]
    exact (integrable_map_measure hdrift.measurable.aestronglyMeasurable
      measurable_prodMk_left.aemeasurable).mpr hint
  have hmap_eq : ∫ p, h p ∂((Measure.dirac x).prod π) = ∫ y, h (x, y) ∂π := by
    rw [dirac_prod_eq_map, integral_map measurable_prodMk_left.aemeasurable
      hdrift.measurable.aestronglyMeasurable]
  have hmain := rosenthal_tvDist_div_two_pow_comp_invariant_le hn₀ hC hmin hdrift hres_int hres_le
    (μ₀ := Measure.dirac x) hπ hmap_int n j hj
  rwa [comp_dirac_apply, hmap_eq] at hmain

include hn₀ hC hmin hdrift hres_int hres_le in
/-- **Natural-exponent Rosenthal convergence bound**: when `n₀ ≤ n + 1`, `(n : ℤ) + 1 - n₀`
simplifies to the natural exponent `n + 1 - n₀`. -/
theorem rosenthal_tvDist_div_two_pow_comp_le_nat {μ₀ ν₀ : Measure E} [IsProbabilityMeasure μ₀]
    [IsProbabilityMeasure ν₀] (hint : Integrable h (μ₀.prod ν₀)) {n : ℕ} (hn : n₀ ≤ n + 1)
    (j : ℕ) (hj : 1 ≤ j) :
    tvDist ((κ ^ n : Kernel E E) ∘ₘ μ₀) ((κ ^ n : Kernel E E) ∘ₘ ν₀) / 2 ≤
      (1 - ε) ^ j + (α⁻¹) ^ (n + 1 - n₀) * (rosenthalDriftConst α n₀ ε M) ^ (j - 1) *
        ∫ p, h p ∂(μ₀.prod ν₀) := by
  have hmain := rosenthal_tvDist_div_two_pow_comp_le hn₀ hC hmin hdrift hres_int hres_le
    hint n j hj
  rwa [show ((n : ℤ) + 1 - (n₀ : ℤ)) = ((n + 1 - n₀ : ℕ) : ℤ) by omega, zpow_natCast] at hmain

end RosenthalCorollaries

/-- **One-step (`n₀ = 1`) Rosenthal convergence bound** with exact exponent `(α⁻¹) ^ n`. -/
theorem rosenthal_tvDist_div_two_pow_comp_le_one {κ : Kernel E E} [IsMarkovKernel κ]
    {C : Set E} (hC : MeasurableSet C) {ε : ℝ} {ν : Measure E} {h : E × E → ℝ} {α M : ℝ}
    (hmin : IsSmallSetDoeblinMinorized κ C ε ν) (hdrift : SatisfiesBivariateDrift κ C h α)
    (hres_int : ∀ x ∈ C, ∀ y ∈ C, Integrable h ((doeblinResidualMeasure (κ x) ν ε).prod
      (doeblinResidualMeasure (κ y) ν ε)))
    (hres_le : ∀ x ∈ C, ∀ y ∈ C, Kernel.bivariateResidualApply κ 1 ν ε h x y ≤ M)
    {μ₀ ν₀ : Measure E} [IsProbabilityMeasure μ₀] [IsProbabilityMeasure ν₀]
    (hint : Integrable h (μ₀.prod ν₀)) (n j : ℕ) (hj : 1 ≤ j) :
    tvDist ((κ ^ n : Kernel E E) ∘ₘ μ₀) ((κ ^ n : Kernel E E) ∘ₘ ν₀) / 2 ≤
      (1 - ε) ^ j +
        (α⁻¹) ^ n * (rosenthalDriftConst α 1 ε M) ^ (j - 1) * ∫ p, h p ∂(μ₀.prod ν₀) := by
  simpa using rosenthal_tvDist_div_two_pow_comp_le_nat (n₀ := 1) le_rfl hC (by simpa using hmin)
    hdrift (by simpa using hres_int) hres_le hint (Nat.le_add_left 1 n) j hj

end RosenthalTheorem

/-! ### Sharpness Counterexample, `[1, ∞]` Separation, and Nontrivial Witnesses -/

section WitnessesAndSharpness

/-- **`[1, ∞]` vs `[1, ∞)` separation witness on `Fin 2`**: constructs a Markov kernel `κ` on
`Fin 2` and an extended Lyapunov function `V : Fin 2 → ℝ≥0∞` (`V 0 = 1`, `V 1 = ∞`) satisfying
`SatisfiesUnivariateDriftENNReal` and `SatisfiesBivariateDriftENNReal` for `(V p.1 + V p.2) / 2`
while no real-valued function matches `(V p.1 + V p.2) / 2` via `ENNReal.ofReal`. -/
theorem exists_satisfiesUnivariateDriftENNReal_not_real_bivariate :
    ∃ (κ : Kernel (Fin 2) (Fin 2)) (C : Set (Fin 2)) (V : Fin 2 → ℝ≥0∞) (lam b : ℝ≥0∞)
      (d : ℝ),
      IsMarkovKernel κ ∧ SatisfiesUnivariateDriftENNReal κ C V lam b ∧
      (∀ x ∉ C, ENNReal.ofReal d ≤ V x) ∧ b.toReal / (1 - lam.toReal) - 1 < d ∧
      SatisfiesBivariateDriftENNReal κ C (fun p ↦ (V p.1 + V p.2) / 2)
        ((lam + b / ENNReal.ofReal (1 + d))⁻¹) ∧
      ¬ ∃ hℝ : Fin 2 × Fin 2 → ℝ, ∀ p, ENNReal.ofReal (hℝ p) = (V p.1 + V p.2) / 2 := by
  let κ : Kernel (Fin 2) (Fin 2) := Kernel.const (Fin 2) (Measure.dirac (0 : Fin 2))
  let C : Set (Fin 2) := {0}
  let V : Fin 2 → ℝ≥0∞ := fun i ↦ if i = 0 then 1 else ∞
  let lam : ℝ≥0∞ := (1 / 2 : ℝ≥0∞)
  let b : ℝ≥0∞ := (1 / 2 : ℝ≥0∞)
  have hlam_lt : lam < 1 := by
    change (1 : ℝ≥0∞) / 2 < 1
    rw [ENNReal.div_lt_iff (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top), one_mul]
    exact ENNReal.one_lt_two
  have hu : SatisfiesUnivariateDriftENNReal κ C V lam b := by
    refine ⟨hlam_lt, ENNReal.div_ne_top ENNReal.one_ne_top two_ne_zero, measurable_of_countable V,
      fun x ↦ by dsimp [V]; split_ifs <;> simp, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
    · have hx0 : x = 0 := hx; subst hx0
      simp only [κ, Kernel.const_apply, lintegral_dirac, V, ↓reduceIte, mul_one, lam, b]
      rw [ENNReal.add_halves]
    · have hx1 : x ≠ 0 := hx
      simp only [κ, Kernel.const_apply, lintegral_dirac, V, ↓reduceIte, hx1, lam]
      rw [ENNReal.mul_top (ENNReal.div_pos one_ne_zero ENNReal.ofNat_ne_top).ne']; exact le_top
  have hd_le : ∀ x ∉ C, ENNReal.ofReal (1 : ℝ) ≤ V x := fun x hx ↦ by
    have hx1 : x ≠ 0 := hx; simp [V, hx1]
  have hd_gt : b.toReal / (1 - lam.toReal) - 1 < (1 : ℝ) := by simp [lam, b]; norm_num
  refine ⟨κ, C, V, lam, b, 1, inferInstance, hu, hd_le, hd_gt,
    (hu.satisfiesBivariateDriftENNReal hd_le hd_gt).2.2.2, ?_⟩
  rintro ⟨hℝ, hh⟩
  have h01 := hh (0, 1)
  rw [show (V 0 + V 1) / 2 = ∞ by simp [V, ENNReal.div_eq_inv_mul]] at h01
  exact ENNReal.ofReal_ne_top h01

/-- **Sharpness counterexample on `Fin 4` (`n₀ = 2`)**: exhibits a 4-state Markov kernel `κ`,
nonempty proper small set `C`, `0 < ε < 1`, probability measure `ν`, bivariate Lyapunov function
`h ≥ 1`, rate `α > 1`, residual bound `M`, invariant probability measure `π`, and starting state
`x : Fin 4` satisfying all `2`-step minorization and bivariate drift hypotheses, where at
`n = 1, j = 1` the unshifted bound `(1 - ε)^j + (α⁻¹)^n * B^(j - 1) * ∫ y, h (x, y) ∂π` strictly
fails (`1/2 < 1`), while the shifted bound `(α⁻¹)^(n + 1 - n₀)` holds. -/
theorem exists_rosenthal_unshifted_counterexample_fin4 :
    ∃ (κ : Kernel (Fin 4) (Fin 4)) (C : Set (Fin 4)) (ε : ℝ) (ν π : Measure (Fin 4))
      (h : Fin 4 × Fin 4 → ℝ) (α M : ℝ) (x : Fin 4),
      IsMarkovKernel κ ∧ MeasurableSet C ∧ IsProbabilityMeasure π ∧
      C.Nonempty ∧ C ≠ univ ∧ 0 < ε ∧ ε < 1 ∧ IsSmallSetDoeblinMinorized (κ ^ 2) C ε ν ∧
      SatisfiesBivariateDrift κ C h α ∧
      (∀ u ∈ C, ∀ v ∈ C, Integrable h ((doeblinResidualMeasure ((κ ^ 2) u) ν ε).prod
        (doeblinResidualMeasure ((κ ^ 2) v) ν ε))) ∧
      (∀ u ∈ C, ∀ v ∈ C, Kernel.bivariateResidualApply κ 2 ν ε h u v ≤ M) ∧ κ.Invariant π ∧
      (1 - ε) ^ 1 + (α⁻¹) ^ 1 * (rosenthalDriftConst α 2 ε M) ^ (1 - 1) * ∫ y, h (x, y) ∂π <
        tvDist ((κ ^ 1 : Kernel (Fin 4) (Fin 4)) x) π / 2 := by
  let f : Fin 4 → Fin 4 := fun i ↦ if i = 1 then 2 else 0
  let κ : Kernel (Fin 4) (Fin 4) := Kernel.deterministic f (measurable_of_countable f)
  let C : Set (Fin 4) := {0, 1, 2}
  let ε : ℝ := 3 / 4
  let ν : Measure (Fin 4) := Measure.dirac 0
  let h : Fin 4 × Fin 4 → ℝ := fun p ↦ if p.1 = 3 ∨ p.2 = 3 then 4 else 1
  have hκ2 : ∀ i : Fin 4, (κ ^ 2) i = ν := fun i ↦ by
    have hf2 : f (f i) = 0 := by fin_cases i <;> decide
    rw [show (κ ^ 2 : Kernel (Fin 4) (Fin 4)) = κ ∘ₖ κ by
        simpa [pow_one] using Kernel.pow_add κ 1 1,
      Kernel.comp_apply, Kernel.deterministic_apply, comp_dirac_apply,
      Kernel.deterministic_apply, hf2]
  have hdom : ENNReal.ofReal ε • ν ≤ ν := Measure.le_iff.2 fun B _ ↦ by
    simpa [_root_.smul_apply] using
      mul_le_mul_left (ENNReal.ofReal_le_one.mpr (by norm_num [ε])) (ν B)
  have hmin : IsSmallSetDoeblinMinorized (κ ^ 2) C ε ν :=
    isSmallSetDoeblinMinorized_iff.mpr ⟨by norm_num [ε], inferInstance, fun u _ B _ ↦ by
      rw [hκ2 u]; simpa [_root_.smul_apply] using Measure.measure_mono_left hdom B⟩
  have hdrift : SatisfiesBivariateDrift κ C h 4 := by
    refine ⟨by norm_num, measurable_of_countable h, fun p ↦ by dsimp [h]; split_ifs <;> norm_num,
      fun _ _ ↦ Integrable.of_finite, fun u v huv ↦ ?_⟩
    rw [show (κ u).prod (κ v) = Measure.dirac (f u, f v) by
      simp only [κ, Kernel.deterministic_apply, Measure.dirac_prod_dirac], integral_dirac]
    have hfu : f u ≠ 3 := by fin_cases u <;> decide
    have hfv : f v ≠ 3 := by fin_cases v <;> decide
    have huv3 : u = 3 ∨ v = 3 := by fin_cases u <;> fin_cases v <;> simp_all [C]
    simp only [h, hfu, hfv, or_self, ↓reduceIte, huv3]; norm_num
  have hres_int : ∀ u ∈ C, ∀ v ∈ C, Integrable h ((doeblinResidualMeasure ((κ ^ 2) u) ν ε).prod
      (doeblinResidualMeasure ((κ ^ 2) v) ν ε)) := fun u hu v hv ↦ by
    have := isProbabilityMeasure_doeblinResidualMeasure (by norm_num [ε]) (by norm_num [ε])
      (hmin.smul_le hu)
    have := isProbabilityMeasure_doeblinResidualMeasure (by norm_num [ε]) (by norm_num [ε])
      (hmin.smul_le hv)
    exact Integrable.of_finite
  have hres_le : ∀ u ∈ C, ∀ v ∈ C,
      Kernel.bivariateResidualApply κ 2 ν ε h u v ≤ 1 := fun u _ v _ ↦ by
    have hq : doeblinResidualMeasure ν ν ε = ν := by
      ext A hA
      rw [doeblinResidualMeasure_apply_of_le hdom hA,
        show ν A - ENNReal.ofReal ε * ν A = ENNReal.ofReal (1 - ε) * ν A by
          rw [ENNReal.ofReal_sub 1 (by norm_num [ε]), ENNReal.ofReal_one,
            ENNReal.sub_mul (fun _ _ ↦ measure_ne_top ν A), one_mul],
        ← mul_assoc, ENNReal.inv_mul_cancel
          (ENNReal.ofReal_pos.mpr (by norm_num [ε])).ne' ENNReal.ofReal_ne_top, one_mul]
    rw [Kernel.bivariateResidualApply, hκ2 u, hκ2 v, hq, Measure.dirac_prod_dirac, integral_dirac]
    norm_num [h]
  have hinv : κ.Invariant ν := by
    rw [Kernel.Invariant, comp_dirac_apply, Kernel.deterministic_apply]; simp [f, ν]
  have htv_ge : 1 ≤ tvDist ((κ ^ 1 : Kernel (Fin 4) (Fin 4)) 1) ν / 2 := by
    rw [show ((κ ^ 1 : Kernel (Fin 4) (Fin 4)) 1) = Measure.dirac (2 : Fin 4) by
      rw [pow_one]; simp only [κ, Kernel.deterministic_apply, f, ↓reduceIte]]
    have habs := abs_measureReal_sub_le_tvDist_div_two (μ := Measure.dirac (2 : Fin 4)) (ν := ν)
      (by simp) (measurableSet_singleton (2 : Fin 4))
    simpa [ν, Measure.real] using habs
  refine ⟨κ, C, ε, ν, ν, h, 4, 1, 1, inferInstance, MeasurableSet.of_discrete, inferInstance,
    ⟨0, by simp [C]⟩, fun hCu ↦ by
      have : (3 : Fin 4) ∈ C := hCu.symm ▸ mem_univ (3 : Fin 4); simp [C] at this,
    by norm_num [ε], by norm_num [ε], hmin, hdrift, hres_int, hres_le, hinv, ?_⟩
  rw [show ∫ y, h (1, y) ∂ν = 1 by simp [ν, h]]
  exact (show (1 - ε) ^ 1 + ((4 : ℝ)⁻¹) ^ 1 * (rosenthalDriftConst 4 2 ε 1) ^ (1 - 1) * 1 < 1 by
    norm_num [ε]).trans_le htv_ge

private lemma exists_univariate_witness_aux {X : Type*} [MeasurableSpace X] [Nontrivial X]
    [MeasurableSingletonClass X] :
    ∃ (κ : Kernel X X) (C : Set X) (V : X → ℝ),
      IsMarkovKernel κ ∧ C.Nonempty ∧ C ≠ univ ∧
        SatisfiesUnivariateDrift κ C V (1 / 2) (1 / 2) ∧ ∀ x ∉ C, (4 : ℝ) ≤ V x := by
  classical
  obtain ⟨x₀, x₁, hne⟩ := exists_pair_ne X
  let κ : Kernel X X := Kernel.const X (Measure.dirac x₀)
  let V : X → ℝ := fun x ↦ if x = x₀ then 1 else 4
  refine ⟨κ, {x₀}, V, inferInstance, ⟨x₀, rfl⟩,
    fun hCu ↦ hne.symm (show x₁ ∈ ({x₀} : Set X) from hCu.symm ▸ mem_univ x₁),
    ⟨by norm_num, by norm_num, by norm_num,
      Measurable.ite (measurableSet_singleton x₀) measurable_const measurable_const,
      fun x ↦ by dsimp [V]; split_ifs <;> norm_num, fun _ ↦ integrable_dirac (by simp),
      fun x hx ↦ by have hx0 : x = x₀ := hx; subst hx0; simp [κ, V]; norm_num,
      fun x hx ↦ by have hx0 : x ≠ x₀ := hx; simp [κ, V, hx0]; norm_num⟩,
    fun x hx ↦ by have hx0 : x ≠ x₀ := hx; simp [V, hx0]⟩

/-- Positive univariate drift witness on any nontrivial space with measurable singletons,
with a nontrivial proper small set `C`. -/
theorem exists_satisfiesUnivariateDrift {X : Type*} [MeasurableSpace X] [Nontrivial X]
    [MeasurableSingletonClass X] :
    ∃ (κ : Kernel X X) (C : Set X) (V : X → ℝ) (lam b : ℝ),
      IsMarkovKernel κ ∧ C.Nonempty ∧ C ≠ univ ∧ SatisfiesUnivariateDrift κ C V lam b := by
  obtain ⟨κ, C, V, hmk, hne, hnu, hu, _⟩ := exists_univariate_witness_aux (X := X)
  exact ⟨κ, C, V, 1 / 2, 1 / 2, hmk, hne, hnu, hu⟩

/-- Negative univariate drift witness on any nontrivial measurable space: `Kernel.id` fails
univariate drift whenever `C ≠ Set.univ`. -/
theorem exists_not_satisfiesUnivariateDrift {X : Type*} [MeasurableSpace X] [Nontrivial X] :
    ∃ (κ : Kernel X X) (C : Set X),
      IsMarkovKernel κ ∧ C.Nonempty ∧ C ≠ univ ∧
        ∀ (V : X → ℝ) (lam b : ℝ), ¬ SatisfiesUnivariateDrift κ C V lam b := by
  obtain ⟨x₀, x₁, hne⟩ := exists_pair_ne X
  refine ⟨Kernel.id, {x₀}, inferInstance, ⟨x₀, rfl⟩,
    fun hCu ↦ hne.symm (show x₁ ∈ ({x₀} : Set X) from hCu.symm ▸ mem_univ x₁), fun V lam b hu ↦ ?_⟩
  have hle := hu.integral_le_of_notMem (show x₁ ∉ ({x₀} : Set X) by simpa using hne.symm)
  rw [Kernel.id_apply, integral_dirac' _ _ hu.measurable.stronglyMeasurable] at hle
  nlinarith [hu.one_le x₁, hu.lam_lt_one]

/-- Positive bivariate drift witness on any nontrivial space with measurable singletons,
with a nontrivial proper small set `C`. -/
theorem exists_satisfiesBivariateDrift {X : Type*} [MeasurableSpace X] [Nontrivial X]
    [MeasurableSingletonClass X] :
    ∃ (κ : Kernel X X) (C : Set X) (h : X × X → ℝ) (α : ℝ),
      IsMarkovKernel κ ∧ C.Nonempty ∧ C ≠ univ ∧ SatisfiesBivariateDrift κ C h α := by
  obtain ⟨κ, C, V, hmk, hne, hnu, hu, hd⟩ := exists_univariate_witness_aux (X := X)
  exact ⟨κ, C, fun p ↦ (V p.1 + V p.2) / 2, ((1 / 2 + (1 / 2) / (1 + 4))⁻¹), hmk, hne, hnu,
    (hu.satisfiesBivariateDrift (d := 4) hd (by norm_num)).2.2⟩

/-- Negative bivariate drift witness on any nontrivial measurable space: `Kernel.id` fails
bivariate drift whenever `C ≠ Set.univ`. -/
theorem exists_not_satisfiesBivariateDrift {X : Type*} [MeasurableSpace X] [Nontrivial X] :
    ∃ (κ : Kernel X X) (C : Set X),
      IsMarkovKernel κ ∧ C.Nonempty ∧ C ≠ univ ∧
        ∀ (h : X × X → ℝ) (α : ℝ), ¬ SatisfiesBivariateDrift κ C h α := by
  obtain ⟨x₀, x₁, hne⟩ := exists_pair_ne X
  refine ⟨Kernel.id, {x₀}, inferInstance, ⟨x₀, rfl⟩,
    fun hCu ↦ hne.symm (show x₁ ∈ ({x₀} : Set X) from hCu.symm ▸ mem_univ x₁), fun h α hbiv ↦ ?_⟩
  have hle := hbiv.integral_le (show ¬ (x₁ ∈ ({x₀} : Set X) ∧ x₁ ∈ ({x₀} : Set X)) from
    fun hc ↦ hne.symm hc.1)
  rw [Kernel.id_apply, Measure.dirac_prod_dirac,
    integral_dirac' _ _ hbiv.measurable.stronglyMeasurable] at hle
  nlinarith [hbiv.one_le (x₁, x₁), inv_lt_one_of_one_lt₀ hbiv.one_lt_alpha]

end WitnessesAndSharpness

end ProbabilityTheory
