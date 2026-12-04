module

public import PaperLib.ModelTheory.Saturation.HyperfinitePartition
public import PaperLib.ModelTheory.Saturation.SIntegrability
public import PaperLib.Probability.Martingale.DoobMeyer.CadlagModification
public import PaperLib.Probability.Martingale.DoobMeyer.RaoUniformIntegrability

import PaperLib.ModelTheory.Saturation.LoebStandardization
import PaperLib.Probability.StochasticProcess.Modification
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Order.Filter.FilterProduct

/-!
# Natural Increasing Processes and the Nonstandard Doob–Meyer Decomposition on `[0, 1]`

Pathwise Stieltjes measures and left-limit extensions on `Set.Icc (0 : ℝ) 1`, natural increasing
processes (`PaperLib.ProbabilityTheory.IsNaturalProcess`), hyperfinite Riemann–Stieltjes
expectation identities, unconditional nonstandard Doob–Meyer decomposition for Class D
submartingales, and existence and uniqueness of the càdlàg natural Doob–Meyer decomposition under
the usual conditions. All declarations compile under standard Lean axioms.

## Main definitions

- `PaperLib.ProbabilityTheory.stieltjesOfUnit`: clamped `StieltjesFunction ℝ` extension of a
  monotone right-continuous function on `Set.Icc (0 : ℝ) 1`.
- `PaperLib.ProbabilityTheory.leftLimUnit`: clamped left-limit extension on `ℝ` of a function on
  `Set.Icc (0 : ℝ) 1`.
- `PaperLib.ProbabilityTheory.IsNaturalProcess`: Meyer's natural increasing process predicate on
  `Set.Icc (0 : ℝ) 1`.

## Main results

- `PaperLib.ProbabilityTheory.stieltjesOfUnit_apply_of_mem_Icc`,
  `PaperLib.ProbabilityTheory.stieltjesOfUnit_apply_of_le_zero`,
  `PaperLib.ProbabilityTheory.stieltjesOfUnit_apply_of_one_le`,
  `PaperLib.ProbabilityTheory.stieltjesOfUnit_measure_Ioc`,
  `PaperLib.ProbabilityTheory.isFiniteMeasure_stieltjesOfUnit`: evaluation, mass, and finiteness
  of the clamped Stieltjes measure on `[0, 1]`.
- `PaperLib.ProbabilityTheory.leftLimUnit_eq_leftLim`,
  `PaperLib.ProbabilityTheory.tendsto_leftLimUnit_of_isCadlag`,
  `PaperLib.ProbabilityTheory.abs_leftLimUnit_le`,
  `PaperLib.ProbabilityTheory.measurable_leftLimUnit_of_isCadlag`: left-limit convergence,
  uniform bounds, and Borel measurability for càdlàg paths.
- `PaperLib.ProbabilityTheory.isNaturalProcess_iff`,
  `PaperLib.ProbabilityTheory.IsNaturalProcess.stronglyAdapted`,
  `PaperLib.ProbabilityTheory.IsNaturalProcess.mono`,
  `PaperLib.ProbabilityTheory.IsNaturalProcess.isCadlag`,
  `PaperLib.ProbabilityTheory.IsNaturalProcess.zero`,
  `PaperLib.ProbabilityTheory.IsNaturalProcess.integrable_one`,
  `PaperLib.ProbabilityTheory.IsNaturalProcess.integral_stieltjes_eq`,
  `PaperLib.ProbabilityTheory.IsNaturalProcess.congr_indistinguishable`: basic API and
  indistinguishability invariance for natural processes.
- `PaperLib.ProbabilityTheory.integral_leftRiemannStieltjesSum_eq_integral_mul_partitionCompensator`
  (discrete summation by parts), `PaperLib.ProbabilityTheory.integrable_stieltjes_leftLimUnit`,
  `PaperLib.ProbabilityTheory.infinitesimallyClose_integral_leftRiemannStieltjesSum`: Bochner
  integrability and hyperfinite Riemann–Stieltjes expectation standardization.
- `PaperLib.ProbabilityTheory.exists_nonstandard_submartingale_decomp`,
  `PaperLib.ProbabilityTheory.exists_natural_doobMeyer_with_standardization`,
  `PaperLib.ProbabilityTheory.exists_natural_doobMeyer`,
  `PaperLib.ProbabilityTheory.natural_doobMeyer_unique`: unconditional nonstandard decomposition
  and existence and uniqueness of the càdlàg natural Doob–Meyer decomposition.

## References

- P.-A. Meyer, *A decomposition theorem for supermartingales*, Illinois J. Math. 6 (1962),
  doi:10.1215/ijm/1255632318.
- P.-A. Meyer, *Decomposition of supermartingales: The uniqueness theorem*, Illinois J. Math. 7
  (1963), doi:10.1215/ijm/1255637477.
- C. Doléans, *Existence du processus croissant naturel associé à un potentiel de la classe (D)*,
  Z. Wahrsch. Verw. Gebiete 9 (1968), doi:10.1007/bf00531754.
- C. Dellacherie and P.-A. Meyer, *Probabilities and Potential B: Theory of Martingales*,
  North-Holland (1982), doi:10.1016/s0304-0208(08)x7175-0.
- D. Revuz and M. Yor, *Continuous Martingales and Brownian Motion*, 3rd ed., Springer (1999),
  doi:10.1007/978-3-662-06400-9.
- P. E. Protter, *Stochastic Integration and Differential Equations*, 2nd ed., Springer (2005),
  doi:10.1007/978-3-662-10061-5.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace
open PaperLib.MeasureTheory.Filtration
open scoped ENNReal NNReal Topology unitInterval

namespace PaperLib.ProbabilityTheory

/-! ### Stieltjes Measures and Left-Limit Extensions on `[0, 1]` -/

section StieltjesAndLeftLim

private lemma le_one_Icc (s : I) : s ≤ (1 : I) := s.2.2

private def clampUnit (x : ℝ) : I :=
  ⟨min 1 (max 0 x), ⟨le_min zero_le_one (le_max_left 0 x), min_le_left 1 _⟩⟩

private lemma continuous_clampUnit : Continuous clampUnit :=
  (continuous_const.min (continuous_const.max continuous_id)).subtype_mk _

private lemma monotone_clampUnit : Monotone clampUnit := fun _ _ hab ↦
  Subtype.mk_le_mk.mpr (min_le_min_left 1 (max_le_max_left 0 hab))

private lemma clampUnit_of_mem_Icc {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) : clampUnit x = ⟨x, hx⟩ :=
  Subtype.ext (by simp [clampUnit, max_eq_right hx.1, min_eq_right hx.2])

private lemma clampUnit_of_le_zero {x : ℝ} (hx : x ≤ 0) : clampUnit x = 0 :=
  Subtype.ext (by simp [clampUnit, max_eq_left hx])

private lemma clampUnit_of_one_le {x : ℝ} (hx : 1 ≤ x) : clampUnit x = 1 :=
  Subtype.ext (by
    change min 1 (max 0 x) = 1; rw [max_eq_right (zero_le_one.trans hx), min_eq_left hx])

private lemma rcIci {f : I → ℝ} (hf : IsCadlag f) (t : I) : ContinuousWithinAt f (Set.Ici t) t :=
  continuousWithinAt_Ioi_iff_Ici.mp (hf.isRightContinuous t)

section StieltjesOfUnit
variable (f : Set.Icc (0 : ℝ) 1 → ℝ) (hf_mono : Monotone f)
  (hf_rc : ∀ t, ContinuousWithinAt f (Set.Ici t) t)

/-- The `StieltjesFunction ℝ` obtained by extending a monotone right-continuous function
`f : Set.Icc (0 : ℝ) 1 → ℝ` constantly as `f 0` on `(-∞, 0]` and `f 1` on `[1, ∞)`. -/
noncomputable def stieltjesOfUnit : StieltjesFunction ℝ where
  toFun x := f ⟨min 1 (max 0 x), ⟨le_min zero_le_one (le_max_left 0 x), min_le_left 1 _⟩⟩
  mono' _ _ hab := hf_mono (Subtype.mk_le_mk.mpr (min_le_min_left 1 (max_le_max_left 0 hab)))
  right_continuous' x :=
    (hf_rc ⟨min 1 (max 0 x), ⟨le_min zero_le_one (le_max_left 0 x), min_le_left 1 _⟩⟩).comp
      ((continuous_const.min (continuous_const.max continuous_id)).subtype_mk _).continuousWithinAt
      fun _ hy ↦ show min 1 (max 0 x) ≤ min 1 (max 0 _) from
        min_le_min_left 1 (max_le_max_left 0 hy)

/-- Evaluation of `PaperLib.ProbabilityTheory.stieltjesOfUnit` on `Set.Icc (0 : ℝ) 1`. -/
@[simp, grind =] lemma stieltjesOfUnit_apply_of_mem_Icc {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    stieltjesOfUnit f hf_mono hf_rc x = f ⟨x, hx⟩ := by
  change f (clampUnit x) = f ⟨x, hx⟩; rw [clampUnit_of_mem_Icc hx]

/-- `PaperLib.ProbabilityTheory.stieltjesOfUnit` is constant and equal to `f 0` on `(-∞, 0]`. -/
lemma stieltjesOfUnit_apply_of_le_zero {x : ℝ} (hx : x ≤ 0) :
    stieltjesOfUnit f hf_mono hf_rc x = f 0 := by
  change f (clampUnit x) = f 0; rw [clampUnit_of_le_zero hx]

/-- `PaperLib.ProbabilityTheory.stieltjesOfUnit` is constant and equal to `f 1` on `[1, ∞)`. -/
lemma stieltjesOfUnit_apply_of_one_le {x : ℝ} (hx : 1 ≤ x) :
    stieltjesOfUnit f hf_mono hf_rc x = f 1 := by
  change f (clampUnit x) = f 1; rw [clampUnit_of_one_le hx]

/-- Total mass of `PaperLib.ProbabilityTheory.stieltjesOfUnit` on `(0, 1]` equals
`ENNReal.ofReal (f 1 - f 0)`. -/
@[grind =] theorem stieltjesOfUnit_measure_Ioc :
    (stieltjesOfUnit f hf_mono hf_rc).measure (Set.Ioc (0 : ℝ) 1) = ENNReal.ofReal (f 1 - f 0) := by
  rw [StieltjesFunction.measure_Ioc, stieltjesOfUnit_apply_of_one_le f hf_mono hf_rc le_rfl,
    stieltjesOfUnit_apply_of_le_zero f hf_mono hf_rc le_rfl]

/-- The Borel measure associated with `PaperLib.ProbabilityTheory.stieltjesOfUnit` is finite. -/
theorem isFiniteMeasure_stieltjesOfUnit :
    IsFiniteMeasure (stieltjesOfUnit f hf_mono hf_rc).measure :=
  (stieltjesOfUnit f hf_mono hf_rc).isFiniteMeasure_of_forall_abs_le (C := max |f 0| |f 1|)
    fun x ↦ by
      change |f (clampUnit x)| ≤ _
      exact abs_le.mpr
        ⟨by linarith [hf_mono (unitInterval.nonneg' (t := clampUnit x)),
              neg_abs_le (f 0), le_max_left |f 0| |f 1|],
         by linarith [hf_mono (le_one_Icc (clampUnit x)),
              le_abs_self (f 1), le_max_right |f 0| |f 1|]⟩

end StieltjesOfUnit

/-- The clamped left-limit extension on `ℝ` of a function `g : Set.Icc (0 : ℝ) 1 → ℝ`, defined as
`Function.leftLim` of its constant extension outside `[0, 1]`. -/
noncomputable def leftLimUnit (g : Set.Icc (0 : ℝ) 1 → ℝ) (t : ℝ) : ℝ :=
  Function.leftLim (fun x : ℝ ↦ g ⟨min 1 (max 0 x),
    ⟨le_min zero_le_one (le_max_left 0 x), min_le_left 1 _⟩⟩) t

private lemma tendsto_clampUnit_nhdsLT {t : ℝ} (ht : t ∈ Set.Ioc (0 : ℝ) 1) :
    Tendsto clampUnit (𝓝[<] t) (𝓝[<] (⟨t, ht.1.le, ht.2⟩ : I)) :=
  tendsto_nhdsWithin_iff.mpr ⟨(clampUnit_of_mem_Icc ⟨ht.1.le, ht.2⟩) ▸
    continuous_clampUnit.continuousWithinAt, by
      filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds ht.1), self_mem_nhdsWithin]
        with x (hx0 : 0 < x) (hxt : x < t)
      change min 1 (max 0 x) < t
      rw [max_eq_right hx0.le, min_eq_right (hxt.le.trans ht.2)]; exact hxt⟩

private lemma isCadlag_comp_clampUnit {g : I → ℝ} (hg : IsCadlag g) :
    IsCadlag (fun x : ℝ ↦ g (clampUnit x)) := by
  refine ⟨fun x ↦ ((rcIci hg (clampUnit x)).comp continuous_clampUnit.continuousWithinAt
      fun _ hy ↦ monotone_clampUnit hy).mono Ioi_subset_Ici_self, fun t ↦ ?_⟩
  by_cases ht0 : t ≤ 0
  · exact ⟨g 0, tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun _ (hxt : _ < t) ↦ by
      dsimp only; rw [clampUnit_of_le_zero (hxt.le.trans ht0)])⟩
  · push Not at ht0
    by_cases ht1 : t ≤ 1
    · exact ⟨Function.leftLim g ⟨t, ht0.le, ht1⟩,
        (hg.tendsto_nhdsLT_leftLim ⟨t, ht0.le, ht1⟩).comp (tendsto_clampUnit_nhdsLT ⟨ht0, ht1⟩)⟩
    · exact ⟨g 1, tendsto_const_nhds.congr' (mem_of_superset
        (nhdsWithin_le_nhds (Ioi_mem_nhds (not_le.mp ht1))) fun _ (hx1 : 1 < _) ↦ by
          change g 1 = g (clampUnit _); rw [clampUnit_of_one_le hx1.le])⟩

/-- On `(0, 1]`, `PaperLib.ProbabilityTheory.leftLimUnit` agrees with `Function.leftLim g` for any
càdlàg function `g : Set.Icc (0 : ℝ) 1 → ℝ`. -/
theorem leftLimUnit_eq_leftLim {g : Set.Icc (0 : ℝ) 1 → ℝ} (hg : IsCadlag g)
    {t : ℝ} (ht : t ∈ Set.Ioc (0 : ℝ) 1) :
    leftLimUnit g t = Function.leftLim g ⟨t, ht.1.le, ht.2⟩ :=
  leftLim_eq_of_tendsto ((hg.tendsto_nhdsLT_leftLim ⟨t, ht.1.le, ht.2⟩).comp
    (tendsto_clampUnit_nhdsLT ht))

/-- Left-limit convergence of the clamped extension of a càdlàg path on `[0, 1]` toward
`PaperLib.ProbabilityTheory.leftLimUnit` at every `t : ℝ`. -/
theorem tendsto_leftLimUnit_of_isCadlag {g : Set.Icc (0 : ℝ) 1 → ℝ} (hg : IsCadlag g) (t : ℝ) :
    Tendsto (fun x : ℝ ↦ g ⟨min 1 (max 0 x),
      ⟨le_min zero_le_one (le_max_left 0 x), min_le_left 1 _⟩⟩) (𝓝[<] t) (𝓝 (leftLimUnit g t)) :=
  (isCadlag_comp_clampUnit hg).tendsto_nhdsLT_leftLim t

/-- Uniform bound for `PaperLib.ProbabilityTheory.leftLimUnit` of a uniformly bounded càdlàg
path. -/
theorem abs_leftLimUnit_le {g : Set.Icc (0 : ℝ) 1 → ℝ} (hg : IsCadlag g)
    {C : ℝ} (hC : ∀ s, |g s| ≤ C) (t : ℝ) : |leftLimUnit g t| ≤ C :=
  le_of_tendsto ((isCadlag_comp_clampUnit hg).tendsto_nhdsLT_leftLim t).abs
    (eventually_nhdsWithin_of_forall fun x _ ↦ hC (clampUnit x))

private lemma tendsto_add_inv_nat (x : ℝ) :
    Tendsto (fun n : ℕ ↦ x + 1 / ((n : ℝ) + 1)) atTop (𝓝 x) := by
  simpa only [add_zero] using
    (tendsto_const_nhds (x := x)).add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))

/-- `PaperLib.ProbabilityTheory.leftLimUnit g` is Borel measurable on `ℝ` for every càdlàg path
`g` on `[0, 1]`. -/
theorem measurable_leftLimUnit_of_isCadlag {g : Set.Icc (0 : ℝ) 1 → ℝ} (hg : IsCadlag g) :
    Measurable (leftLimUnit g) := by
  have hg_cad := isCadlag_comp_clampUnit hg
  have hg_meas : Measurable (fun x : ℝ ↦ g (clampUnit x)) :=
    measurable_of_tendsto_metrizable
      (f := fun (n : ℕ) (x : ℝ) ↦ g (clampUnit ((⌈x * ((n : ℝ) + 1)⌉ : ℝ) / ((n : ℝ) + 1))))
      (fun n ↦ (measurable_of_countable
        (fun k : ℤ ↦ g (clampUnit ((k : ℝ) / ((n : ℝ) + 1))))).comp
        (measurable_id.mul_const _).ceil)
      (tendsto_pi_nhds.mpr fun x ↦ (continuousWithinAt_Ioi_iff_Ici.mp
        (hg_cad.isRightContinuous x)).tendsto.comp (tendsto_nhdsWithin_iff.mpr
          ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (tendsto_add_inv_nat x)
              (fun n ↦ (le_div_iff₀ (by positivity : (0 : ℝ) < n + 1)).mpr (Int.le_ceil _))
              (fun n ↦ by
                rw [div_le_iff₀ (by positivity : (0 : ℝ) < n + 1), add_mul,
                  one_div_mul_cancel (by positivity : ((n : ℝ) + 1) ≠ 0)]
                exact (Int.ceil_lt_add_one (x * ((n : ℝ) + 1))).le),
           .of_forall fun n ↦ (le_div_iff₀ (by positivity : (0 : ℝ) < n + 1)).mpr (Int.le_ceil _)⟩))
  exact measurable_of_tendsto_metrizable
    (f := fun (n : ℕ) (t : ℝ) ↦ g (clampUnit (t - 1 / ((n : ℝ) + 1))))
    (fun _ ↦ hg_meas.comp (measurable_id.sub measurable_const))
    (tendsto_pi_nhds.mpr fun t ↦ (hg_cad.tendsto_nhdsLT_leftLim t).comp
      (tendsto_nhdsWithin_iff.mpr ⟨by simpa only [sub_zero] using
        ((tendsto_const_nhds (x := t)).sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))),
        .of_forall fun n ↦ sub_lt_self t (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1))⟩))

end StieltjesAndLeftLim

/-! ### Natural Increasing Processes on `[0, 1]` -/

section NaturalProcess

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- A strongly adapted increasing càdlàg process `A` on `Set.Icc (0 : ℝ) 1` with `A 0 = 0` and
`Integrable (A 1) P` is **natural** with respect to `(ℱ, P)` if for every bounded càdlàg
`(ℱ, P)`-martingale `N`,
`∫ ω, (∫ t in Set.Ioc 0 1, leftLimUnit (N · ω) t ∂μ_{A(ω)}) ∂P = ∫ ω, N 1 ω * A 1 ω ∂P`. -/
def IsNaturalProcess (ℱ : Filtration (Set.Icc (0 : ℝ) 1) mΩ) (P : Measure Ω)
    (A : Set.Icc (0 : ℝ) 1 → Ω → ℝ) : Prop :=
  StronglyAdapted ℱ A ∧
    ∃ (hmono : ∀ ω, Monotone (fun t ↦ A t ω)) (hcad : ∀ ω, IsCadlag (fun t ↦ A t ω)),
      (∀ ω, A 0 ω = 0) ∧ Integrable (A 1) P ∧
        ∀ (N : Set.Icc (0 : ℝ) 1 → Ω → ℝ), Martingale N ℱ P → (∀ ω, IsCadlag (fun t ↦ N t ω)) →
          ∀ C : ℝ, (∀ t ω, |N t ω| ≤ C) →
          (∫ ω, (∫ t in Set.Ioc (0 : ℝ) 1, leftLimUnit (fun s ↦ N s ω) t
              ∂(stieltjesOfUnit (fun s ↦ A s ω) (hmono ω)
                (fun t ↦ continuousWithinAt_Ioi_iff_Ici.mp
                  ((hcad ω).isRightContinuous t))).measure) ∂P) = ∫ ω, N 1 ω * A 1 ω ∂P

/-- Characterization of `PaperLib.ProbabilityTheory.IsNaturalProcess`. -/
@[grind =] lemma isNaturalProcess_iff (ℱ : Filtration (Set.Icc (0 : ℝ) 1) mΩ) (P : Measure Ω)
    (A : Set.Icc (0 : ℝ) 1 → Ω → ℝ) :
    IsNaturalProcess ℱ P A ↔
      StronglyAdapted ℱ A ∧
        ∃ (hmono : ∀ ω, Monotone (fun t ↦ A t ω)) (hcad : ∀ ω, IsCadlag (fun t ↦ A t ω)),
          (∀ ω, A 0 ω = 0) ∧ Integrable (A 1) P ∧
            ∀ (N : Set.Icc (0 : ℝ) 1 → Ω → ℝ), Martingale N ℱ P → (∀ ω, IsCadlag (fun t ↦ N t ω)) →
              ∀ C : ℝ, (∀ t ω, |N t ω| ≤ C) →
              (∫ ω, (∫ t in Set.Ioc (0 : ℝ) 1, leftLimUnit (fun s ↦ N s ω) t
                  ∂(stieltjesOfUnit (fun s ↦ A s ω) (hmono ω)
                    (fun t ↦ continuousWithinAt_Ioi_iff_Ici.mp
                      ((hcad ω).isRightContinuous t))).measure) ∂P) =
                ∫ ω, N 1 ω * A 1 ω ∂P := by exact Iff.rfl

variable {ℱ : Filtration (Set.Icc (0 : ℝ) 1) mΩ} {P : Measure Ω} {A : Set.Icc (0 : ℝ) 1 → Ω → ℝ}

/-- Every natural process is strongly adapted to the filtration `ℱ`. -/
theorem IsNaturalProcess.stronglyAdapted (hA : IsNaturalProcess ℱ P A) :
    StronglyAdapted ℱ A := hA.1

/-- Every natural process has pointwise nondecreasing sample paths. -/
theorem IsNaturalProcess.mono (hA : IsNaturalProcess ℱ P A) (ω : Ω) :
    Monotone (fun t ↦ A t ω) := hA.2.choose ω

/-- Every natural process has pointwise càdlàg sample paths. -/
theorem IsNaturalProcess.isCadlag (hA : IsNaturalProcess ℱ P A) (ω : Ω) :
    IsCadlag (fun t ↦ A t ω) := hA.2.choose_spec.choose ω

/-- Every natural process vanishes identically at `t = 0`. -/
theorem IsNaturalProcess.zero (hA : IsNaturalProcess ℱ P A) (ω : Ω) : A 0 ω = 0 :=
  hA.2.choose_spec.choose_spec.1 ω

/-- Every natural process has integrable terminal value `A 1`. -/
theorem IsNaturalProcess.integrable_one (hA : IsNaturalProcess ℱ P A) : Integrable (A 1) P :=
  hA.2.choose_spec.choose_spec.2.1

/-- Defining Stieltjes expectation identity of a natural process against any bounded càdlàg
martingale `N`. -/
theorem IsNaturalProcess.integral_stieltjes_eq (hA : IsNaturalProcess ℱ P A)
    {N : Set.Icc (0 : ℝ) 1 → Ω → ℝ} (hN : Martingale N ℱ P)
    (hN_cad : ∀ ω, IsCadlag (fun t ↦ N t ω)) {C : ℝ} (hN_bdd : ∀ t ω, |N t ω| ≤ C) :
    (∫ ω, (∫ t in Set.Ioc (0 : ℝ) 1, leftLimUnit (fun s ↦ N s ω) t
        ∂(stieltjesOfUnit (fun s ↦ A s ω) (hA.mono ω)
          (fun t ↦ continuousWithinAt_Ioi_iff_Ici.mp
            ((hA.isCadlag ω).isRightContinuous t))).measure) ∂P) =
      ∫ ω, N 1 ω * A 1 ω ∂P :=
  hA.2.choose_spec.choose_spec.2.2 N hN hN_cad C hN_bdd

/-- Naturalness transfers across indistinguishability to any strongly adapted monotone càdlàg
process starting at `0`. -/
theorem IsNaturalProcess.congr_indistinguishable (hA : IsNaturalProcess ℱ P A)
    {A' : Set.Icc (0 : ℝ) 1 → Ω → ℝ} (hA'_adapt : StronglyAdapted ℱ A')
    (hA'_mono : ∀ ω, Monotone (fun t ↦ A' t ω)) (hA'_cad : ∀ ω, IsCadlag (fun t ↦ A' t ω))
    (hA'_zero : ∀ ω, A' 0 ω = 0) (hind : ∀ᵐ ω ∂P, ∀ t, A t ω = A' t ω) :
    IsNaturalProcess ℱ P A' :=
  ⟨hA'_adapt, hA'_mono, hA'_cad, hA'_zero, hA.integrable_one.congr (hind.mono fun _ h ↦ h 1),
    fun N hN hN_cad _ hN_bdd ↦
      (integral_congr_ae (hind.mono fun ω hω ↦ congrArg
        (fun S : StieltjesFunction ℝ ↦ ∫ t in Set.Ioc (0 : ℝ) 1,
          leftLimUnit (fun s ↦ N s ω) t ∂S.measure)
        (StieltjesFunction.ext fun x ↦ (hω (clampUnit x)).symm))).trans
      ((hA.integral_stieltjes_eq hN hN_cad hN_bdd).trans
        (integral_congr_ae (hind.mono fun _ h ↦ by dsimp only; rw [h 1])))⟩

private lemma isCadlag_stepHalf :
    IsCadlag (fun t : I ↦ if (1 / 2 : ℝ) ≤ (t : ℝ) then (1 : ℝ) else 0) :=
  ⟨fun t ↦ by
    by_cases ht : (1 / 2 : ℝ) ≤ (t : ℝ)
    · rw [ContinuousWithinAt, ite_eq_left ht]
      exact tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun _ (hs : t < _) ↦
        (ite_eq_left (ht.trans (Subtype.coe_lt_coe.mpr hs).le)).symm)
    · rw [ContinuousWithinAt, ite_eq_right ht]
      exact tendsto_const_nhds.congr' (mem_of_superset (nhdsWithin_le_nhds
        ((isOpen_lt continuous_subtype_val continuous_const).mem_nhds (not_le.mp ht)))
        fun _ (hs : (_ : ℝ) < _) ↦ (ite_eq_right (not_le_of_gt hs)).symm),
   fun t ↦ by
    by_cases ht : (1 / 2 : ℝ) < (t : ℝ)
    · exact ⟨1, tendsto_const_nhds.congr' (mem_of_superset (nhdsWithin_le_nhds
        ((isOpen_lt continuous_const continuous_subtype_val).mem_nhds
          (show (1 / 2 : ℝ) < (t : ℝ) from ht)))
        fun _ (hs : _ < (_ : ℝ)) ↦ (ite_eq_left hs.le).symm)⟩
    · exact ⟨0, tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun _ (hs : _ < t) ↦
        (ite_eq_right (not_le_of_gt ((Subtype.coe_lt_coe.mpr hs).trans_le (not_lt.mp ht)))).symm)⟩⟩

/-- Positive witness on the nontrivial carrier `Bool`: the deterministic ramp `A t ω = t` is a
strongly adapted natural process under the discrete filtration and `Measure.dirac true`. -/
private theorem exists_nontrivial_isNaturalProcess :
    ∃ (mΩ : MeasurableSpace Bool) (P : @Measure Bool mΩ)
      (ℱ : Filtration (Set.Icc (0 : ℝ) 1) mΩ) (A : Set.Icc (0 : ℝ) 1 → Bool → ℝ),
      @IsProbabilityMeasure Bool mΩ P ∧ StronglyAdapted ℱ A ∧ IsNaturalProcess ℱ P A := by
  let mB : MeasurableSpace Bool := ⊤; let P : Measure Bool := Measure.dirac true
  let ℱ : Filtration I mB := Filtration.const _ ⊤ le_rfl
  let A : I → Bool → ℝ := fun t _ ↦ (t : ℝ)
  refine ⟨mB, P, ℱ, A, Measure.dirac.isProbabilityMeasure, fun _ ↦ stronglyMeasurable_const,
    fun _ ↦ stronglyMeasurable_const, fun _ ↦ Subtype.mono_coe _,
    fun _ ↦ continuous_subtype_val.isCadlag, fun _ ↦ rfl, integrable_const 1, fun N hN _ _ _ ↦ ?_⟩
  have hN_const : ∀ s : I, N s true = N 1 true := fun s ↦ by
    have hsi := hN.setIntegral_eq (le_one_Icc s) (show MeasurableSet[ℱ s] Set.univ from .univ)
    simp only [P, Measure.restrict_univ, integral_dirac] at hsi; exact hsi
  have hll : ∀ t ∈ Set.Ioc (0 : ℝ) 1, leftLimUnit (fun s ↦ N s true) t = N 1 true := fun _ _ ↦
    leftLim_eq_of_tendsto (tendsto_const_nhds.congr' (.of_forall fun _ ↦ (hN_const _).symm))
  simp only [P, integral_dirac, A, Set.Icc.coe_one, mul_one]
  rw [setIntegral_congr_fun measurableSet_Ioc hll, setIntegral_const, smul_eq_mul, measureReal_def,
    stieltjesOfUnit_measure_Ioc, Set.Icc.coe_one, Set.Icc.coe_zero, sub_zero, ENNReal.ofReal_one,
    ENNReal.toReal_one, one_mul]

/-- Negative witness on the nontrivial carrier `Bool`: a surprise jump at `t = 1 / 2` under a fair
coin flip is strongly adapted, monotone, càdlàg, vanishes at `0`, and is integrable, yet fails to
be natural. -/
private theorem exists_nontrivial_not_isNaturalProcess :
    ∃ (mΩ : MeasurableSpace Bool) (P : @Measure Bool mΩ)
      (ℱ : Filtration (Set.Icc (0 : ℝ) 1) mΩ) (A : Set.Icc (0 : ℝ) 1 → Bool → ℝ),
      @IsProbabilityMeasure Bool mΩ P ∧ StronglyAdapted ℱ A ∧
      (∀ ω, Monotone (fun t ↦ A t ω)) ∧ (∀ ω, IsCadlag (fun t ↦ A t ω)) ∧
      (∀ ω, A 0 ω = 0) ∧ Integrable (A 1) P ∧ ¬ IsNaturalProcess ℱ P A := by
  let mB : MeasurableSpace Bool := ⊤
  let P : Measure Bool := (1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false
  have hP_prob : IsProbabilityMeasure P := ⟨by
    simp only [P, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
      Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul, mul_one]
    exact ENNReal.add_halves 1⟩
  let ℱ : Filtration I mB :=
    ⟨fun t ↦ if (t : ℝ) < 1 / 2 then ⊥ else ⊤, fun _ _ hst ↦ by
        dsimp only; split_ifs <;>
          [exact le_rfl; exact bot_le; linarith [Subtype.coe_le_coe.mpr hst]; exact le_rfl],
      fun _ ↦ by split_ifs <;> [exact bot_le; exact le_rfl]⟩
  let step : I → ℝ := fun t ↦ if (1 / 2 : ℝ) ≤ (t : ℝ) then 1 else 0
  let A : I → Bool → ℝ := fun t ω ↦ if ω then step t else 0
  have htop_sm : ∀ f : Bool → ℝ, StronglyMeasurable[(⊤ : MeasurableSpace Bool)] f :=
    fun _ ↦ Measurable.stronglyMeasurable fun _ _ ↦ trivial
  have hadapt : ∀ Y : I → Bool → ℝ,
      (∀ t : I, (t : ℝ) < 1 / 2 → Y t = fun _ ↦ 0) → StronglyAdapted ℱ Y := fun Y hY t ↦ by
    by_cases ht : (t : ℝ) < 1 / 2
    · rw [show ℱ t = ⊥ from ite_eq_left ht, hY t ht]; exact stronglyMeasurable_const
    · rw [show ℱ t = ⊤ from ite_eq_right ht]; exact htop_sm _
  have hA_adapt : StronglyAdapted ℱ A := hadapt A fun _ ht ↦
    funext fun ω ↦ by cases ω with | false => rfl | true => exact ite_eq_right (not_le_of_gt ht)
  have hA_mono : ∀ ω, Monotone (fun t ↦ A t ω) := fun ω s t hst ↦ by
    cases ω
    · exact le_rfl
    · dsimp only [A, step]; simp only [ite_true]; split_ifs with h1 h2 <;>
        [exact le_rfl; exact absurd (h1.trans (Subtype.coe_le_coe.mpr hst)) h2;
         exact zero_le_one; exact le_rfl]
  refine ⟨mB, P, ℱ, A, hP_prob, hA_adapt, hA_mono,
    fun ω ↦ by cases ω <;> [simp [A]; simpa [A, step] using isCadlag_stepHalf],
    fun ω ↦ by cases ω with | false => rfl | true =>
      exact ite_eq_right (by norm_num : ¬ (1 / 2 : ℝ) ≤ ((0 : I) : ℝ)),
    Integrable.of_bound ((hA_adapt 1).mono (ℱ.le 1)).aestronglyMeasurable 1
      (.of_forall fun ω ↦ by cases ω <;> dsimp [A, step] <;> norm_num), fun hnat ↦ ?_⟩
  let N : I → Bool → ℝ := fun t ω ↦ (if ω then (1 : ℝ) else -1) * step t
  have hN_adapt : StronglyAdapted ℱ N := hadapt N fun _ ht ↦
    funext fun _ ↦ by dsimp only [N, step]; rw [ite_eq_right (not_le_of_gt ht), mul_zero]
  have hN_bdd : ∀ t ω, |N t ω| ≤ 1 := fun _ ω ↦ by
    cases ω <;> dsimp [N, step] <;> split_ifs <;> norm_num
  have hN_int : ∀ t, Integrable (N t) P := fun t ↦
    Integrable.of_bound ((hN_adapt t).mono (ℱ.le t)).aestronglyMeasurable 1
      (.of_forall fun ω ↦ by simpa [Real.norm_eq_abs] using hN_bdd t ω)
  have hP_int : ∀ f : Bool → ℝ, ∫ ω, f ω ∂P = (1 / 2 : ℝ) * f true + (1 / 2 : ℝ) * f false :=
    fun f ↦ by
      have hi : ∀ b : Bool, Integrable f ((1 / 2 : ℝ≥0∞) • Measure.dirac b) :=
        fun _ ↦ (integrable_dirac (by simp)).smul_measure (by simp)
      change ∫ ω, f ω ∂((1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false)
        = _
      rw [integral_add_measure (hi true) (hi false), integral_smul_measure, integral_smul_measure,
        integral_dirac, integral_dirac]; simp [smul_eq_mul]
  have hN_mart : Martingale N ℱ P := ⟨hN_adapt, fun s t hst ↦ by
    by_cases hs : (s : ℝ) < 1 / 2
    · have hNs : N s = fun _ ↦ 0 := funext fun _ ↦ by
        dsimp only [N, step]; rw [ite_eq_right (not_le_of_gt hs), mul_zero]
      rw [show ℱ s = ⊥ from ite_eq_left hs]
      refine (ae_eq_condExp_of_forall_setIntegral_eq bot_le (hN_int t)
        (fun _ _ _ ↦ (hN_int s).integrableOn) (fun U hU _ ↦ ?_)
        (by rw [hNs]; exact stronglyMeasurable_const.aestronglyMeasurable)).symm
      rw [hNs, integral_zero]
      rcases MeasurableSpace.measurableSet_bot_iff.mp hU with rfl | rfl
      · simp
      · rw [setIntegral_univ, hP_int]; dsimp only [N]; simp
    · rw [show ℱ s = ⊤ from ite_eq_right hs, show N t = N s from funext fun _ ↦ by
        dsimp only [N, step]; rw [ite_eq_left ((not_lt.mp hs).trans (Subtype.coe_le_coe.mpr hst)),
          ite_eq_left (not_lt.mp hs)], condExp_of_stronglyMeasurable le_rfl (htop_sm _) (hN_int s)]⟩
  have heq := hnat.integral_stieltjes_eq hN_mart
    (fun _ ↦ isCadlag_stepHalf.continuous_comp (continuous_const.mul continuous_id)) hN_bdd
  have hlhs_false : (∫ t in Set.Ioc (0 : ℝ) 1, leftLimUnit (fun s ↦ N s false) t
      ∂(stieltjesOfUnit (fun s ↦ A s false) (hnat.mono false)
        (rcIci (hnat.isCadlag false))).measure) = 0 := by
    rw [Measure.restrict_eq_zero.mpr (by rw [stieltjesOfUnit_measure_Ioc]; simp [A]),
      integral_zero_measure]
  have hlhs_true : (∫ t in Set.Ioc (0 : ℝ) 1, leftLimUnit (fun s ↦ N s true) t
      ∂(stieltjesOfUnit (fun s ↦ A s true) (hnat.mono true)
        (rcIci (hnat.isCadlag true))).measure) = 0 := by
    refine integral_eq_zero_of_ae ((ae_restrict_iff' measurableSet_Ioc).mpr (ae_iff.mpr
      (measure_mono_null (t := Set.Ioc (1 / 2 : ℝ) 1) (fun t ht ↦ ?_) ?_)))
    · by_contra hnot; push Not at ht
      exact ht.2 (leftLim_eq_of_tendsto (tendsto_const_nhds.congr'
        (eventually_nhdsWithin_of_forall fun x (hxt : x < t) ↦ by
          dsimp only [N, step, Pi.zero_apply]
          rw [ite_eq_right (not_le_of_gt ((min_le_right 1 _).trans_lt
            (max_lt (by norm_num) (hxt.trans_le (le_of_not_gt fun h ↦ hnot ⟨h, ht.1.2⟩))))),
            mul_zero])))
    · rw [StieltjesFunction.measure_Ioc,
        stieltjesOfUnit_apply_of_mem_Icc _ _ _ ⟨by norm_num, by norm_num⟩,
        stieltjesOfUnit_apply_of_mem_Icc _ _ _ ⟨by norm_num, by norm_num⟩]
      have h1 : A ⟨1, by norm_num, by norm_num⟩ true = 1 := by dsimp [A, step]; norm_num
      have h2 : A ⟨1 / 2, by norm_num, by norm_num⟩ true = 1 := by dsimp [A, step]; norm_num
      rw [h1, h2, sub_self, ENNReal.ofReal_zero]
  rw [hP_int, hP_int, hlhs_true, hlhs_false] at heq; dsimp only [N, A, step] at heq; norm_num at heq

end NaturalProcess

/-! ### Hyperfinite Riemann–Stieltjes Expectations and Discrete Summation by Parts -/

section HyperfiniteRSExpectation

open _root_.Ultrafilter

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

private lemma abs_leftRiemannStieltjesSum_le {P : Finset I} (h0 : (0 : I) ∈ P) (h1 : (1 : I) ∈ P)
    {g f : I → ℝ} {C : ℝ} (hC : ∀ t, |g t| ≤ C) (hf_mono : Monotone f) (hf_zero : f 0 = 0) :
    |leftRiemannStieltjesSum P (fun x ↦ g (clampUnit x)) (fun x ↦ f (clampUnit x))| ≤
      max C 0 * f 1 := by
  have hpos : 0 < P.card := Finset.card_pos.mpr ⟨0, h0⟩
  have hfirst : P.orderEmbOfFin rfl ⟨0, hpos⟩ = 0 := by
    obtain ⟨_, hk0⟩ : (0 : I) ∈ range (P.orderEmbOfFin rfl) := P.range_orderEmbOfFin rfl ▸ h0
    exact le_antisymm (hk0 ▸ (P.orderEmbOfFin rfl).monotone (Nat.zero_le _)) unitInterval.nonneg'
  have hlast : P.orderEmbOfFin rfl ⟨P.card - 1, by omega⟩ = 1 := by
    obtain ⟨_, hk1⟩ : (1 : I) ∈ range (P.orderEmbOfFin rfl) := P.range_orderEmbOfFin rfl ▸ h1
    exact le_antisymm (le_one_Icc _)
      (hk1 ▸ (P.orderEmbOfFin rfl).monotone (Fin.le_iff_val_le_val.mpr (by dsimp only; omega)))
  have htele : (∑ j : Fin (P.card - 1),
      (f (partitionNodeRight P j) - f (partitionNodeLeft P j))) = f 1 := by
    let φ : ℕ → ℝ := fun n ↦ if hn : n < P.card then f (P.orderEmbOfFin rfl ⟨n, hn⟩) else 0
    have hstep : ∀ j : Fin (P.card - 1),
        f (partitionNodeRight P j) - f (partitionNodeLeft P j) = φ (j.1 + 1) - φ j.1 := fun j ↦ by
      simp only [φ, partitionNodeRight_apply, partitionNodeLeft_apply,
        dite_eq_left_of_eq_true (eq_true (show j.1 + 1 < P.card by omega)),
        dite_eq_left_of_eq_true (eq_true (show j.1 < P.card by omega))]
    simp_rw [hstep]
    rw [Fin.sum_univ_eq_sum_range (fun k ↦ φ (k + 1) - φ k), Finset.sum_range_sub]
    simp only [φ, dite_eq_left_of_eq_true (eq_true (show P.card - 1 < P.card by omega)),
      dite_eq_left_of_eq_true (eq_true hpos), hlast, hfirst, hf_zero, sub_zero]
  rw [leftRiemannStieltjesSum_def]
  refine (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_sum fun j _ ↦ ?_).trans_eq (by rw [← Finset.mul_sum, htele]))
  have hnn : 0 ≤ f (partitionNodeRight P j) - f (partitionNodeLeft P j) :=
    sub_nonneg.mpr (hf_mono (partitionNodeLeft_lt_right P j).le)
  rw [unitPartitionLeftNode_apply, unitPartitionRightNode_apply,
    ← partitionNodeLeft_apply, ← partitionNodeRight_apply,
    clampUnit_of_mem_Icc (partitionNodeLeft P j).2,
    clampUnit_of_mem_Icc (partitionNodeRight P j).2, abs_mul, abs_of_nonneg hnn]
  exact mul_le_mul_of_nonneg_right ((hC _).trans (le_max_left C 0)) hnn

private lemma aestronglyMeasurable_leftRiemannStieltjesSum {μ : Measure Ω} (P : Finset I)
    {N A : I → Ω → ℝ} (hN_meas : ∀ t, AEStronglyMeasurable (N t) μ)
    (hA_meas : ∀ t, AEStronglyMeasurable (A t) μ) :
    AEStronglyMeasurable (fun ω ↦ leftRiemannStieltjesSum P
      (fun x ↦ N (clampUnit x) ω) (fun x ↦ A (clampUnit x) ω)) μ := by
  simp_rw [leftRiemannStieltjesSum_def]
  exact Finset.aestronglyMeasurable_fun_sum _ fun _ _ ↦
    (hN_meas _).mul ((hA_meas _).sub (hA_meas _))

/-- Bochner integrability of the pathwise Stieltjes integral
`ω ↦ ∫ t in (0, 1], leftLimUnit (N · ω) t ∂μ_{A(ω)}` for bounded càdlàg `N` and monotone càdlàg
`A` vanishing at `0` with `Integrable (A 1) μ`. -/
theorem integrable_stieltjes_leftLimUnit {μ : Measure Ω}
    {N A : Set.Icc (0 : ℝ) 1 → Ω → ℝ} {C : ℝ}
    (hN_meas : ∀ t, AEStronglyMeasurable (N t) μ) (hN_cad : ∀ ω, IsCadlag (fun t ↦ N t ω))
    (hN_bdd : ∀ t ω, |N t ω| ≤ C)
    (hA_meas : ∀ t, AEStronglyMeasurable (A t) μ) (hA_mono : ∀ ω, Monotone (fun t ↦ A t ω))
    (hA_cad : ∀ ω, IsCadlag (fun t ↦ A t ω)) (hA_zero : ∀ ω, A 0 ω = 0)
    (hA_int : Integrable (A 1) μ) :
    Integrable (fun ω ↦ ∫ t in Set.Ioc (0 : ℝ) 1, leftLimUnit (fun s ↦ N s ω) t
      ∂(stieltjesOfUnit (fun s ↦ A s ω) (hA_mono ω)
        (fun t ↦ continuousWithinAt_Ioi_iff_Ici.mp
          ((hA_cad ω).isRightContinuous t))).measure) μ := by
  let Pseq : ℕ → Finset I :=
    fun n ↦ hyperfiniteUnitPartitionStage (Finset.univ.image (unitGridPoint n))
  have hmesh : Tendsto (fun n ↦ unitPartitionMesh (Pseq n)) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ unitPartitionMesh_nonneg _) (fun n ↦
      (unitPartitionMesh_hyperfiniteUnitPartitionStage_le _).trans (by
        rw [Finset.card_image_of_injOn (fun _ _ _ _ heq ↦ Fin.ext (Nat.cast_injective
          ((div_left_inj₀ (by positivity : (n : ℝ) + 1 ≠ 0)).mp
            (by simpa [coe_unitGridPoint] using congrArg Subtype.val heq)))),
          Finset.card_univ, Fintype.card_fin]
        exact one_div_le_one_div_of_le (by positivity) (by push_cast; linarith)))
      tendsto_one_div_add_atTop_nhds_zero_nat
  have hlim : ∀ ω, Tendsto (fun n ↦ leftRiemannStieltjesSum (Pseq n)
      (fun x ↦ N (clampUnit x) ω) (fun x ↦ A (clampUnit x) ω)) atTop
      (𝓝 (∫ t in Set.Ioc (0 : ℝ) 1, leftLimUnit (fun s ↦ N s ω) t
        ∂(stieltjesOfUnit (fun s ↦ A s ω) (hA_mono ω) (rcIci (hA_cad ω))).measure)) := fun ω ↦
    tendsto_leftRiemannStieltjesSum_seq (fun _ ↦ zero_mem_hyperfiniteUnitPartitionStage _)
      (fun _ ↦ one_mem_hyperfiniteUnitPartitionStage _) hmesh (fun x _ ↦ hN_bdd (clampUnit x) ω)
      (fun t _ ↦ tendsto_leftLimUnit_of_isCadlag (hN_cad ω) t)
      (stieltjesOfUnit (fun s ↦ A s ω) (hA_mono ω) (rcIci (hA_cad ω)))
  exact (hA_int.const_mul (max C 0)).mono'
    (aestronglyMeasurable_of_tendsto_ae atTop
      (fun n ↦ aestronglyMeasurable_leftRiemannStieltjesSum (Pseq n) hN_meas hA_meas)
      (.of_forall hlim))
    (.of_forall fun ω ↦ Real.norm_eq_abs _ ▸ le_of_tendsto (hlim ω).abs (.of_forall fun _ ↦
      abs_leftRiemannStieltjesSum_le (zero_mem_hyperfiniteUnitPartitionStage _)
        (one_mem_hyperfiniteUnitPartitionStage _) (fun t ↦ hN_bdd t ω) (hA_mono ω) (hA_zero ω)))

/-- **Discrete summation-by-parts identity**: for any submartingale decomposition `X = A + M` with
martingale `M`, any bounded martingale `N`, and any finite subset `P ⊆ [0, 1]`, the expected
left-endpoint Riemann–Stieltjes sum of `N` against `A` equals `∫ ω, N 1 ω * A^P_1 ω ∂μ`. -/
theorem integral_leftRiemannStieltjesSum_eq_integral_mul_partitionCompensator
    {ℱ : Filtration (Set.Icc (0 : ℝ) 1) mΩ} {μ : Measure Ω} [IsFiniteMeasure μ]
    {X A M N : Set.Icc (0 : ℝ) 1 → Ω → ℝ} {C : ℝ}
    (hX : Submartingale X ℱ μ) (hX_eq : ∀ t ω, X t ω = A t ω + M t ω)
    (hM : Martingale M ℱ μ) (hN : Martingale N ℱ μ) (hN_bdd : ∀ t ω, |N t ω| ≤ C)
    (P : Finset (Set.Icc (0 : ℝ) 1)) :
    ∫ ω, leftRiemannStieltjesSum P
        (fun x ↦ N ⟨min 1 (max 0 x), ⟨le_min zero_le_one (le_max_left 0 x), min_le_left 1 _⟩⟩ ω)
        (fun x ↦ A ⟨min 1 (max 0 x), ⟨le_min zero_le_one (le_max_left 0 x), min_le_left 1 _⟩⟩ ω)
        ∂μ =
      ∫ ω, N 1 ω * partitionCompensator ℱ μ X P 1 ω ∂μ := by
  have hmul_int : ∀ (t : I) {f : Ω → ℝ}, Integrable f μ → Integrable (fun ω ↦ N t ω * f ω) μ :=
    fun t {f} hf ↦ hf.bdd_mul ((hN.stronglyAdapted t).mono (ℱ.le t)).aestronglyMeasurable
      (.of_forall fun ω ↦ by simpa [Real.norm_eq_abs] using hN_bdd t ω)
  have hA_int : ∀ t, Integrable (A t) μ := fun t ↦
    ((hX.integrable t).sub (hM.integrable t)).congr
      (.of_forall fun ω ↦ by simp only [Pi.sub_apply]; linarith [hX_eq t ω])
  have hlhs_eq : (fun ω ↦ leftRiemannStieltjesSum P
        (fun x ↦ N (clampUnit x) ω) (fun x ↦ A (clampUnit x) ω)) =
      fun ω ↦ ∑ j : Fin (P.card - 1), N (partitionNodeLeft P j) ω *
        (A (partitionNodeRight P j) ω - A (partitionNodeLeft P j) ω) :=
    funext fun ω ↦ by
      rw [leftRiemannStieltjesSum_def]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [unitPartitionLeftNode_apply, unitPartitionRightNode_apply,
        ← partitionNodeLeft_apply, ← partitionNodeRight_apply,
        clampUnit_of_mem_Icc (partitionNodeLeft P j).2,
        clampUnit_of_mem_Icc (partitionNodeRight P j).2]
  have hrhs_eq : (fun ω ↦ N 1 ω * partitionCompensator ℱ μ X P 1 ω) =
      fun ω ↦ ∑ j : Fin (P.card - 1), N 1 ω * partitionCompensatorStep ℱ μ X P j ω :=
    funext fun ω ↦ by
      rw [partitionCompensator_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [ite_eq_left (le_one_Icc (partitionNodeRight P j))]
  change ∫ ω, leftRiemannStieltjesSum P
      (fun x ↦ N (clampUnit x) ω) (fun x ↦ A (clampUnit x) ω) ∂μ = _
  rw [hlhs_eq, hrhs_eq,
    integral_finsetSum (f := fun j ω ↦ N (partitionNodeLeft P j) ω *
      (A (partitionNodeRight P j) ω - A (partitionNodeLeft P j) ω)) _
      fun j _ ↦ hmul_int _ ((hA_int _).sub (hA_int _)),
    integral_finsetSum (f := fun j ω ↦ N 1 ω * partitionCompensatorStep ℱ μ X P j ω) _
      fun j _ ↦ hmul_int _ (integrable_partitionCompensatorStep ℱ μ X P j)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  let l := partitionNodeLeft P j; let r := partitionNodeRight P j
  have hA_step : μ[A r - A l | ℱ l] =ᵐ[μ] partitionCompensatorStep ℱ μ X P j := by
    rw [show A r - A l = (X r - X l) - (M r - M l) from
      funext fun ω ↦ by simp only [Pi.sub_apply]; linarith [hX_eq r ω, hX_eq l ω]]
    filter_upwards [condExp_sub ((hX.integrable r).sub (hX.integrable l))
        ((hM.integrable r).sub (hM.integrable l)) (ℱ l),
      condExp_sub (hM.integrable r) (hM.integrable l) (ℱ l),
      hM.condExp_ae_eq (partitionNodeLeft_lt_right P j).le, hM.condExp_ae_eq le_rfl,
      partitionCompensatorStep_ae_eq hX P j] with ω h1 h2 h3 h4 h5
    simp only [Pi.sub_apply] at h1 h2; linarith
  have hL : ∫ ω, N l ω * (A r ω - A l ω) ∂μ =
      ∫ ω, N l ω * partitionCompensatorStep ℱ μ X P j ω ∂μ := by
    change ∫ ω, (N l * (A r - A l)) ω ∂μ = _
    rw [← integral_condExp (ℱ.le l), integral_congr_ae (condExp_mul_of_stronglyMeasurable_left
      (hN.stronglyAdapted l) (hmul_int l ((hA_int r).sub (hA_int l))) ((hA_int r).sub (hA_int l)))]
    exact integral_congr_ae (hA_step.mono fun _ h ↦ by dsimp only [Pi.mul_apply]; rw [h])
  have hR : ∫ ω, N 1 ω * partitionCompensatorStep ℱ μ X P j ω ∂μ =
      ∫ ω, N l ω * partitionCompensatorStep ℱ μ X P j ω ∂μ := by
    change ∫ ω, (N 1 * partitionCompensatorStep ℱ μ X P j) ω ∂μ = _
    rw [← integral_condExp (ℱ.le l), integral_congr_ae (condExp_mul_of_stronglyMeasurable_right
      (stronglyMeasurable_partitionCompensatorStep ℱ μ X P j)
      (hmul_int 1 (integrable_partitionCompensatorStep ℱ μ X P j)) (hN.integrable 1))]
    exact integral_congr_ae ((hN.condExp_ae_eq (le_one_Icc l)).mono fun _ h ↦ by
      dsimp only [Pi.mul_apply, l]; rw [h])
  exact hL.trans hR.symm

/-- **Hyperfinite Riemann–Stieltjes expectation standardization**: along
`Ultrafilter.hyperfiniteUnitPartitionStage` and `Ultrafilter.directedUltrafilter`, the expected
left-endpoint Riemann–Stieltjes sums of a bounded càdlàg process `N` against a monotone càdlàg
process `A` with `A 0 = 0` and `Integrable (A 1) μ` are infinitesimally close to the standard
expected Stieltjes integral `∫ ω, (∫ t in (0, 1], leftLimUnit (N · ω) t ∂μ_{A(ω)}) ∂μ`. -/
theorem infinitesimallyClose_integral_leftRiemannStieltjesSum {μ : Measure Ω}
    {N A : Set.Icc (0 : ℝ) 1 → Ω → ℝ} {C : ℝ}
    (hN_meas : ∀ t, AEStronglyMeasurable (N t) μ) (hN_cad : ∀ ω, IsCadlag (fun t ↦ N t ω))
    (hN_bdd : ∀ t ω, |N t ω| ≤ C)
    (hA_meas : ∀ t, AEStronglyMeasurable (A t) μ) (hA_mono : ∀ ω, Monotone (fun t ↦ A t ω))
    (hA_cad : ∀ ω, IsCadlag (fun t ↦ A t ω)) (hA_zero : ∀ ω, A 0 ω = 0)
    (hA_int : Integrable (A 1) μ) :
    (directedUltrafilter (Set.Icc (0 : ℝ) 1)).InfinitesimallyClose
      ((fun i ↦ ∫ ω, leftRiemannStieltjesSum (hyperfiniteUnitPartitionStage i)
          (fun x ↦ N ⟨min 1 (max 0 x), ⟨le_min zero_le_one (le_max_left 0 x), min_le_left 1 _⟩⟩ ω)
          (fun x ↦ A ⟨min 1 (max 0 x), ⟨le_min zero_le_one (le_max_left 0 x), min_le_left 1 _⟩⟩ ω)
          ∂μ) : Germ _ ℝ)
      ((∫ ω, (∫ t in Set.Ioc (0 : ℝ) 1, leftLimUnit (fun s ↦ N s ω) t
          ∂(stieltjesOfUnit (fun s ↦ A s ω) (hA_mono ω)
            (fun t ↦ continuousWithinAt_Ioi_iff_Ici.mp
              ((hA_cad ω).isRightContinuous t))).measure) ∂μ : ℝ) : Germ _ ℝ) := by
  let U := directedUltrafilter I
  let Ival : ℝ := ∫ ω, (∫ t in Set.Ioc (0 : ℝ) 1, leftLimUnit (fun s ↦ N s ω) t
    ∂(stieltjesOfUnit (fun s ↦ A s ω) (hA_mono ω) (rcIci (hA_cad ω))).measure) ∂μ
  let f : Finset I → ℝ := fun i ↦ ∫ ω, leftRiemannStieltjesSum (hyperfiniteUnitPartitionStage i)
    (fun x ↦ N (clampUnit x) ω) (fun x ↦ A (clampUnit x) ω) ∂μ
  change U.InfinitesimallyClose (f : Germ _ ℝ) (Ival : Germ _ ℝ)
  rw [PaperLib.Ultrafilter.infinitesimallyClose_coe_const_iff_tendsto U f Ival, Metric.tendsto_nhds]
  intro ε hε; by_contra hnot
  have hge : ∀ᶠ i in (U : Filter _), ε ≤ |f i - Ival| :=
    (eventually_not.mpr hnot).mono fun i hi ↦ le_of_not_gt (Real.dist_eq (f i) Ival ▸ hi)
  choose seq hseq_ge hseq_mesh using fun n : ℕ ↦
    (hge.and (((Metric.tendsto_nhds.mp tendsto_mesh_hyperfiniteUnitPartitionStage)
      (1 / ((n : ℝ) + 1)) (by positivity)).mono fun _ hi ↦ by
        rwa [Real.dist_eq, sub_zero, abs_of_nonneg (unitPartitionMesh_nonneg _)] at hi)).exists
  have hconv : Tendsto (fun n ↦ f (seq n)) atTop (𝓝 Ival) :=
    tendsto_integral_of_dominated_convergence (fun ω ↦ max C 0 * A 1 ω)
      (fun _ ↦ aestronglyMeasurable_leftRiemannStieltjesSum _ hN_meas hA_meas)
      (hA_int.const_mul (max C 0))
      (fun _ ↦ .of_forall fun ω ↦ Real.norm_eq_abs _ ▸
        abs_leftRiemannStieltjesSum_le (zero_mem_hyperfiniteUnitPartitionStage _)
          (one_mem_hyperfiniteUnitPartitionStage _) (fun t ↦ hN_bdd t ω) (hA_mono ω) (hA_zero ω))
      (.of_forall fun ω ↦ tendsto_leftRiemannStieltjesSum_seq
        (fun _ ↦ zero_mem_hyperfiniteUnitPartitionStage _)
        (fun _ ↦ one_mem_hyperfiniteUnitPartitionStage _)
        (squeeze_zero (fun _ ↦ unitPartitionMesh_nonneg _) (fun n ↦ (hseq_mesh n).le)
          tendsto_one_div_add_atTop_nhds_zero_nat)
        (fun x _ ↦ hN_bdd (clampUnit x) ω) (fun t _ ↦ tendsto_leftLimUnit_of_isCadlag (hN_cad ω) t)
        (stieltjesOfUnit (fun s ↦ A s ω) (hA_mono ω) (rcIci (hA_cad ω))))
  obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.mp hconv) ε hε
  exact not_lt_of_ge (hseq_ge N₀) (Real.dist_eq (f (seq N₀)) Ival ▸ hN₀ N₀ le_rfl)

end HyperfiniteRSExpectation

/-! ### Unconditional Nonstandard Decomposition and Natural Doob–Meyer Theorem -/

section DoobMeyerDecomposition

open _root_.Ultrafilter

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

private lemma eq_of_infinitesimallyClose_const {ι : Type*} {U : Ultrafilter ι}
    {g : Germ (U : Filter ι) ℝ} {a b : ℝ} (ha : U.InfinitesimallyClose g (a : Germ _ ℝ))
    (hb : U.InfinitesimallyClose g (b : Germ _ ℝ)) : a = b := by
  by_contra hne
  exact not_infinitesimallyClose_const_of_ne U hne
    (PaperLib.Ultrafilter.InfinitesimallyClose.trans (infinitesimallyClose_symm U ha) hb)

private lemma infinitesimallyClose_partitionCompensator_stieltjes
    {ℱ : Filtration I mΩ} {P : Measure Ω} [IsFiniteMeasure P] {X A M N : I → Ω → ℝ} {C : ℝ}
    (hX : Submartingale X ℱ P) (hX_eq : ∀ t ω, X t ω = A t ω + M t ω)
    (hM : Martingale M ℱ P) (hN : Martingale N ℱ P) (hN_cad : ∀ ω, IsCadlag (fun t ↦ N t ω))
    (hN_bdd : ∀ t ω, |N t ω| ≤ C) (hA_adapt : StronglyAdapted ℱ A)
    (hA_mono : ∀ ω, Monotone (fun t ↦ A t ω)) (hA_cad : ∀ ω, IsCadlag (fun t ↦ A t ω))
    (hA_zero : ∀ ω, A 0 ω = 0) (hA_int : Integrable (A 1) P) :
    (directedUltrafilter I).InfinitesimallyClose
      ((fun i ↦ ∫ ω, N 1 ω *
          partitionCompensator ℱ P X (hyperfiniteUnitPartitionStage i) 1 ω ∂P) : Germ _ ℝ)
      ((∫ ω, (∫ t in Set.Ioc (0 : ℝ) 1, leftLimUnit (fun s ↦ N s ω) t
          ∂(stieltjesOfUnit (fun s ↦ A s ω) (hA_mono ω) (rcIci (hA_cad ω))).measure) ∂P : ℝ) :
        Germ _ ℝ) := by
  let U := directedUltrafilter I
  have hcl := infinitesimallyClose_integral_leftRiemannStieltjesSum
    (fun t ↦ ((hN.stronglyAdapted t).mono (ℱ.le t)).aestronglyMeasurable) hN_cad hN_bdd
    (fun t ↦ ((hA_adapt t).mono (ℱ.le t)).aestronglyMeasurable) hA_mono hA_cad hA_zero hA_int
  have hstage : ((fun i ↦ ∫ ω, leftRiemannStieltjesSum (hyperfiniteUnitPartitionStage i)
        (fun x ↦ N ⟨min 1 (max 0 x), ⟨le_min zero_le_one (le_max_left 0 x), min_le_left 1 _⟩⟩ ω)
        (fun x ↦ A ⟨min 1 (max 0 x), ⟨le_min zero_le_one (le_max_left 0 x), min_le_left 1 _⟩⟩ ω)
        ∂P) : Germ (U : Filter (Finset I)) ℝ) =
      ((fun i ↦ ∫ ω, N 1 ω *
        partitionCompensator ℱ P X (hyperfiniteUnitPartitionStage i) 1 ω ∂P) :
        Germ (U : Filter (Finset I)) ℝ) :=
    Germ.coe_eq.mpr (.of_forall fun i ↦
      integral_leftRiemannStieltjesSum_eq_integral_mul_partitionCompensator
        hX hX_eq hM hN hN_bdd (hyperfiniteUnitPartitionStage i))
  rwa [hstage] at hcl

/-- **Unconditional nonstandard Doob–Meyer decomposition**: every Class D submartingale `X` on
`Set.Icc (0 : ℝ) 1` over a finite measure space (without càdlàg paths or filtration usual
conditions) decomposes as `X = A + M` where `M` is a martingale, `A` is strongly adapted,
integrable, a.s. zero at `0`, a.s. nondecreasing, and realizes the Loeb–Radon–Nikodym
standardization of `PaperLib.ProbabilityTheory.partitionCompensator` along
`Ultrafilter.hyperfiniteUnitPartitionStage`. -/
theorem exists_nonstandard_submartingale_decomp {ℱ : Filtration (Set.Icc (0 : ℝ) 1) mΩ}
    {P : Measure Ω} [IsFiniteMeasure P] {X : Set.Icc (0 : ℝ) 1 → Ω → ℝ}
    (hX : Submartingale X ℱ P) (hD : IsClassD ℱ P X) :
    ∃ A M : Set.Icc (0 : ℝ) 1 → Ω → ℝ,
      (∀ t ω, X t ω = A t ω + M t ω) ∧ Martingale M ℱ P ∧ A 0 =ᵐ[P] 0 ∧
      (∀ s t, s ≤ t → A s ≤ᵐ[P] A t) ∧ (∀ t, StronglyMeasurable[ℱ t] (A t)) ∧
      (∀ t, Integrable (A t) P) ∧
      (∀ t (F : Set Ω), MeasurableSet F →
        (directedUltrafilter (Set.Icc (0 : ℝ) 1)).InfinitesimallyClose
          (PaperLib.Ultrafilter.internalSetIntegral (directedUltrafilter (Set.Icc (0 : ℝ) 1)) P
            (fun i ↦ partitionCompensator ℱ P X (hyperfiniteUnitPartitionStage i) t) (fun _ ↦ F))
          ((∫ ω in F, A t ω ∂P : ℝ) : Germ _ ℝ)) ∧
      (∀ Y : Ω → ℝ, Measurable Y → (∃ C : ℝ, ∀ ω, |Y ω| ≤ C) →
        (directedUltrafilter (Set.Icc (0 : ℝ) 1)).InfinitesimallyClose
          ((fun i ↦ ∫ ω, Y ω *
              partitionCompensator ℱ P X (hyperfiniteUnitPartitionStage i) 1 ω ∂P) : Germ _ ℝ)
          ((∫ ω, Y ω * A 1 ω ∂P : ℝ) : Germ _ ℝ)) := by
  let U := directedUltrafilter I
  let AP : Finset I → I → Ω → ℝ := fun i t ↦
    partitionCompensator ℱ P X (hyperfiniteUnitPartitionStage i) t
  have hmeas1 : ∀ᶠ i in (U : Filter _), Measurable (AP i 1) :=
    .of_forall fun _ ↦ measurable_partitionCompensator ℱ P X _ 1
  have hnn1 : ∀ᶠ i in (U : Filter _), ∀ ω, 0 ≤ AP i 1 ω :=
    .of_forall fun _ ω ↦ partitionCompensator_nonneg ℱ P X _ 1 ω
  have hsint1 : PaperLib.Ultrafilter.IsSIntegrable U P (fun i ↦ AP i 1) :=
    isSIntegrable_partitionCompensator_one hX hD
  let A1_raw : Ω → ℝ := U.standardizeRN P hmeas1 hnn1 hsint1
  have hA1_ce : A1_raw =ᵐ[P] P[A1_raw | ℱ 1] :=
    standardizeRN_ae_eq_condExp U (ℱ.le 1) P hmeas1 hnn1 hsint1 fun F _ ↦ by
      have hsame : PaperLib.Ultrafilter.internalSetIntegral U P (fun i ↦ AP i 1) (fun _ ↦ F) =
          PaperLib.Ultrafilter.internalSetIntegral U P
            (PaperLib.MeasureTheory.internalCondExp (ℱ 1) P (fun i ↦ AP i 1)) (fun _ ↦ F) := by
        simp only [PaperLib.Ultrafilter.internalSetIntegral_def]
        refine Germ.coe_eq.mpr (.of_forall fun _ ↦ ?_)
        dsimp only [PaperLib.MeasureTheory.internalCondExp_apply, AP]
        rw [condExp_of_stronglyMeasurable (ℱ.le 1)
          (stronglyMeasurable_partitionCompensator ℱ P X _ 1)
          (integrable_partitionCompensator ℱ P X _ 1)]
      have hns := mem_nearstandard_internalSetIntegral_internalCondExp (mB := ℱ 1)
        U P hmeas1 hsint1 (fun _ ↦ F)
      rw [hsame]
      exact PaperLib.Ultrafilter.InfinitesimallyClose.trans
        ((PaperLib.Ultrafilter.infinitesimallyClose_st_iff U).mpr hns)
        (infinitesimallyClose_symm U
          ((PaperLib.Ultrafilter.infinitesimallyClose_st_iff U).mpr hns))
  let A1 : Ω → ℝ := P[A1_raw | ℱ 1]
  let M : I → Ω → ℝ := fun t ↦ P[X 1 - A1 | ℱ t]
  let A : I → Ω → ℝ := fun t ω ↦ X t ω - M t ω
  have hA_int : ∀ t, Integrable (A t) P := fun t ↦ (hX.integrable t).sub integrable_condExp
  have hA1_ae : A 1 =ᵐ[P] A1_raw := by
    have hM1 : M 1 = X 1 - A1 := condExp_of_stronglyMeasurable (ℱ.le 1)
      ((hX.stronglyMeasurable 1).sub stronglyMeasurable_condExp)
      ((hX.integrable 1).sub integrable_condExp)
    filter_upwards [hA1_ce] with ω hω; simp only [A, hM1, Pi.sub_apply]; linarith
  have hclose_t : ∀ t (F : Set Ω), MeasurableSet F →
      U.InfinitesimallyClose
        (PaperLib.Ultrafilter.internalSetIntegral U P (fun i ↦ AP i t) (fun _ ↦ F))
        ((∫ ω in F, A t ω ∂P : ℝ) : Germ _ ℝ) := fun t F hF ↦ by
    let c : ℝ := ∫ ω in F, X t ω ∂P - ∫ ω in F, P[X 1 | ℱ t] ω ∂P
    have hdecomp : ∀ (B Z : Ω → ℝ), B =ᵐ[P] ((X t - P[X 1 | ℱ t]) + P[Z | ℱ t]) →
        ∫ ω in F, B ω ∂P = c + ∫ ω in F, P[Z | ℱ t] ω ∂P := fun B Z hBZ ↦ by
      rw [setIntegral_congr_ae hF (hBZ.mono fun _ h _ ↦ h)]
      simp only [Pi.add_apply]
      rw [integral_add ((hX.integrable t).sub integrable_condExp).integrableOn
          integrable_condExp.integrableOn]
      simp only [Pi.sub_apply]
      rw [integral_sub (hX.integrable t).integrableOn integrable_condExp.integrableOn]
    have hAt_eq : ∫ ω in F, A t ω ∂P = c + ∫ ω in F, P[A1_raw | ℱ t] ω ∂P := hdecomp (A t) A1_raw
      (by filter_upwards [condExp_sub (hX.integrable 1) integrable_condExp (ℱ t),
            condExp_congr_ae (m := ℱ t) hA1_ce.symm] with ω hsub h1
          simp only [A, M, Pi.add_apply, Pi.sub_apply] at hsub ⊢; linarith)
    have hgerm_eq : PaperLib.Ultrafilter.internalSetIntegral U P (fun i ↦ AP i t) (fun _ ↦ F) =
        (c : Germ _ ℝ) + PaperLib.Ultrafilter.internalSetIntegral U P
          (PaperLib.MeasureTheory.internalCondExp (ℱ t) P (fun i ↦ AP i 1)) (fun _ ↦ F) := by
      rw [PaperLib.Ultrafilter.internalSetIntegral_def,
        PaperLib.Ultrafilter.internalSetIntegral_def]
      exact Germ.coe_eq.mpr ((eventually_mem_hyperfiniteUnitPartitionStage t).mono fun i hti ↦
        hdecomp (AP i t) (AP i 1) (by
          filter_upwards [partitionCompensator_ae_eq_sub_condExp hX
              (zero_mem_hyperfiniteUnitPartitionStage i) (one_mem_hyperfiniteUnitPartitionStage i)
              hti, condExp_sub (hX.integrable 1) (integrable_partitionCompensator ℱ P X _ 1) (ℱ t)]
            with ω h1 h2; simp only [AP, Pi.add_apply, Pi.sub_apply] at h1 h2 ⊢; linarith))
    rw [hgerm_eq, hAt_eq, infinitesimallyClose_const_iff_mem_monadSet]
    exact add_mem_monadSet U (const_mem_monadSet U c) ((infinitesimallyClose_const_iff_mem_monadSet
      U).mp (infinitesimallyClose_internalSetIntegral_internalCondExp_standardizeRN
        U (ℱ.le t) P hmeas1 hnn1 hsint1 hF))
  have hA0 : A 0 =ᵐ[P] 0 :=
    Integrable.ae_eq_of_forall_setIntegral_eq (A 0) 0 (hA_int 0) (integrable_zero _ _ _)
      fun F hF _ ↦ by
        have hzero :
            PaperLib.Ultrafilter.internalSetIntegral U P (fun i ↦ AP i 0) (fun _ ↦ F) =
              ((0 : ℝ) : Germ _ ℝ) := by
          rw [PaperLib.Ultrafilter.internalSetIntegral_def]
          exact Germ.coe_eq.mpr (.of_forall fun _ ↦ by
            simp only [AP, partitionCompensator_zero, integral_zero])
        simp only [Pi.zero_apply, integral_zero]; by_contra hne
        exact not_infinitesimallyClose_const_of_ne U (Ne.symm hne) (hzero ▸ hclose_t 0 F hF)
  have hA_mono : ∀ s t, s ≤ t → A s ≤ᵐ[P] A t := fun s t hst ↦
    (ae_nonneg_of_forall_setIntegral_nonneg ((hA_int t).sub (hA_int s)) fun F hF _ ↦ by
      simp only [Pi.sub_apply]
      rw [integral_sub (hA_int t).integrableOn (hA_int s).integrableOn, sub_nonneg]
      have hle_germ : PaperLib.Ultrafilter.internalSetIntegral U P (fun i ↦ AP i s) (fun _ ↦ F) ≤
          PaperLib.Ultrafilter.internalSetIntegral U P (fun i ↦ AP i t) (fun _ ↦ F) := by
        rw [PaperLib.Ultrafilter.internalSetIntegral_def,
          PaperLib.Ultrafilter.internalSetIntegral_def]
        exact Germ.coe_le.mpr (.of_forall fun _ ↦
          setIntegral_mono (integrable_partitionCompensator ℱ P X _ s).integrableOn
            (integrable_partitionCompensator ℱ P X _ t).integrableOn
            fun ω ↦ partitionCompensator_mono ℱ P X _ hst ω)
      have hms := (infinitesimallyClose_const_iff_mem_monadSet U).mp (hclose_t s F hF)
      have hmt := (infinitesimallyClose_const_iff_mem_monadSet U).mp (hclose_t t F hF)
      have hst_le := PaperLib.Ultrafilter.st_mono U hle_germ
        (mem_nearstandard_of_mem_monadSet U hms) (mem_nearstandard_of_mem_monadSet U hmt)
      rwa [st_of_mem_monadSet U hms, st_of_mem_monadSet U hmt] at hst_le)
      |>.mono fun _ h ↦ sub_nonneg.mp h
  have hmul_close : ∀ Y : Ω → ℝ, Measurable Y → (∃ C : ℝ, ∀ ω, |Y ω| ≤ C) →
      U.InfinitesimallyClose ((fun i ↦ ∫ ω, Y ω * AP i 1 ω ∂P) : Germ _ ℝ)
        ((∫ ω, Y ω * A 1 ω ∂P : ℝ) : Germ _ ℝ) := fun Y hY ⟨C, hC⟩ ↦ by
    have hcl := infinitesimallyClose_internalSetIntegral_mul_standardizeRN
      U P hmeas1 hnn1 hsint1 hY hC MeasurableSet.univ
    rw [PaperLib.Ultrafilter.internalSetIntegral_def] at hcl
    simp only [Measure.restrict_univ] at hcl
    have heq : ∫ ω, Y ω * A1_raw ω ∂P = ∫ ω, Y ω * A 1 ω ∂P :=
      integral_congr_ae (hA1_ae.symm.mono fun _ h ↦ by dsimp only; rw [h])
    exact heq ▸ hcl
  exact ⟨A, M, fun _ _ ↦ by simp [A], martingale_condExp (X 1 - A1) ℱ P, hA0, hA_mono,
    fun t ↦ (hX.stronglyMeasurable t).sub stronglyMeasurable_condExp, hA_int, hclose_t, hmul_close⟩

private lemma monotone_of_rat_monotone_of_isRightContinuous {f : I → ℝ}
    (hrc : _root_.IsRightContinuous f)
    (hrat : ∀ q r : ℚ, ∀ (hq : (q : ℝ) ∈ Set.Icc (0 : ℝ) 1) (hr : (r : ℝ) ∈ Set.Icc (0 : ℝ) 1),
      q ≤ r → f ⟨q, hq⟩ ≤ f ⟨r, hr⟩) : Monotone f := by
  have hex_rat : ∀ t : I, t < 1 → ∃ u : ℕ → ℚ, ∃ hu : ∀ n, (u n : ℝ) ∈ Set.Icc (0 : ℝ) 1,
      (∀ n, t < ⟨u n, hu n⟩) ∧ Tendsto (fun n ↦ (⟨u n, hu n⟩ : I)) atTop (𝓝 t) := fun t ht ↦ by
    choose u hu1 hu2 using fun n : ℕ ↦ exists_rat_btwn (lt_min (unitInterval.coe_lt_one.mpr ht)
      (lt_add_of_pos_right (t : ℝ) (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1))))
    exact ⟨u, fun n ↦ ⟨t.2.1.trans (hu1 n).le, (hu2 n).le.trans (min_le_left _ _)⟩,
      fun n ↦ Subtype.coe_lt_coe.mp (hu1 n), tendsto_subtype_rng.mpr
        (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (tendsto_add_inv_nat t)
          (fun n ↦ (hu1 n).le) (fun n ↦ (hu2 n).le.trans (min_le_right _ _)))⟩
  intro s t hst; rcases hst.eq_or_lt with rfl | hlt
  · exact le_rfl
  · obtain ⟨u, hu_mem, hu_gt, hu_lim⟩ := hex_rat s (hlt.trans_le (le_one_Icc t))
    have hfu : Tendsto (fun n ↦ f ⟨u n, hu_mem n⟩) atTop (𝓝 (f s)) :=
      (hrc s).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨hu_lim, .of_forall hu_gt⟩)
    by_cases ht1 : t = 1
    · subst ht1
      exact le_of_tendsto hfu (.of_forall fun n ↦ by
        simpa using hrat (u n) 1 (hu_mem n) (by simp)
          (Rat.cast_le.mp (by simpa using (hu_mem n).2)))
    · obtain ⟨v, hv_mem, hv_gt, hv_lim⟩ := hex_rat t (lt_of_le_of_ne (le_one_Icc t) ht1)
      exact le_of_tendsto_of_tendsto hfu
        ((hrc t).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨hv_lim, .of_forall hv_gt⟩))
        ((hu_lim.eventually (Iio_mem_nhds hlt)).mono fun n hn ↦ hrat (u n) (v n) (hu_mem n)
          (hv_mem n) (Rat.cast_le.mp (Subtype.coe_lt_coe.mpr (hn.trans (hv_gt n))).le))

/-- **Natural càdlàg Doob–Meyer decomposition with hyperfinite standardization**: under the usual
conditions on a finite measure space, every càdlàg Class D submartingale `X` admits a decomposition
`X = A + M` with `M` a càdlàg martingale, `A` strongly adapted and natural, and `A` realizing the
Loeb–Radon–Nikodym standardization of `PaperLib.ProbabilityTheory.partitionCompensator`. -/
theorem exists_natural_doobMeyer_with_standardization
    {ℱ : Filtration (Set.Icc (0 : ℝ) 1) mΩ} {P : Measure Ω} [IsFiniteMeasure P]
    (hℱ : SatisfiesUsualConditions ℱ P) {X : Set.Icc (0 : ℝ) 1 → Ω → ℝ}
    (hX : Submartingale X ℱ P) (hX_cad : ∀ ω, IsCadlag (fun t ↦ X t ω))
    (hD : IsClassD ℱ P X) :
    ∃ A M : Set.Icc (0 : ℝ) 1 → Ω → ℝ,
      (∀ t ω, X t ω = A t ω + M t ω) ∧ Martingale M ℱ P ∧ (∀ ω, IsCadlag (fun t ↦ M t ω)) ∧
      StronglyAdapted ℱ A ∧ IsNaturalProcess ℱ P A ∧
      (∀ t (F : Set Ω), MeasurableSet F →
        (directedUltrafilter (Set.Icc (0 : ℝ) 1)).InfinitesimallyClose
          (PaperLib.Ultrafilter.internalSetIntegral (directedUltrafilter (Set.Icc (0 : ℝ) 1)) P
            (fun i ↦ partitionCompensator ℱ P X (hyperfiniteUnitPartitionStage i) t) (fun _ ↦ F))
          ((∫ ω in F, A t ω ∂P : ℝ) : Germ _ ℝ)) ∧
      (∀ Y : Ω → ℝ, Measurable Y → (∃ C : ℝ, ∀ ω, |Y ω| ≤ C) →
        (directedUltrafilter (Set.Icc (0 : ℝ) 1)).InfinitesimallyClose
          ((fun i ↦ ∫ ω, Y ω *
              partitionCompensator ℱ P X (hyperfiniteUnitPartitionStage i) 1 ω ∂P) : Germ _ ℝ)
          ((∫ ω, Y ω * A 1 ω ∂P : ℝ) : Germ _ ℝ)) := by
  classical
  obtain ⟨A_raw, M_raw, hX_raw, hM_raw, hA0_raw, hA_mono_raw, hA_meas_raw, hA_int_raw,
    hclose_t_raw, hmul_raw⟩ := exists_nonstandard_submartingale_decomp hX hD
  obtain ⟨M₀, hM₀_mart, hM₀_cad, hM₀_ae⟩ :=
    exists_cadlag_martingale_condExp hℱ (hM_raw.integrable 1)
  let A₀ : I → Ω → ℝ := fun t ω ↦ X t ω - M₀ t ω
  have hA₀_ae : ∀ t, A₀ t =ᵐ[P] A_raw t := fun t ↦ by
    filter_upwards [hM₀_ae t, hM_raw.condExp_ae_eq (le_one_Icc t)] with ω h1 h2
    dsimp only [A₀]; linarith [hX_raw t ω]
  have hA₀_cad : ∀ ω, IsCadlag (fun t ↦ A₀ t ω) := fun ω ↦ (hX_cad ω).fun_sub (hM₀_cad ω)
  let RatPair := {p : ℚ × ℚ //
    (p.1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 ∧ (p.2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 ∧ p.1 ≤ p.2}
  have hrat_ae : ∀ᵐ ω ∂P, ∀ p : RatPair, A₀ ⟨p.1.1, p.2.1⟩ ω ≤ A₀ ⟨p.1.2, p.2.2.1⟩ ω :=
    ae_all_iff.mpr fun p ↦ by
      filter_upwards [hA₀_ae ⟨p.1.1, p.2.1⟩, hA₀_ae ⟨p.1.2, p.2.2.1⟩,
        hA_mono_raw ⟨p.1.1, p.2.1⟩ ⟨p.1.2, p.2.2.1⟩
          (Subtype.mk_le_mk.mpr (Rat.cast_le.mpr p.2.2.2))] with ω h1 h2 h3; linarith
  let Ω_good : Set Ω := {ω | A₀ 0 ω = 0 ∧
    ∀ q r : ℚ, ∀ (hq : (q : ℝ) ∈ Set.Icc (0 : ℝ) 1) (hr : (r : ℝ) ∈ Set.Icc (0 : ℝ) 1),
      q ≤ r → A₀ ⟨q, hq⟩ ω ≤ A₀ ⟨r, hr⟩ ω}
  have hgood_ae : ∀ᵐ ω ∂P, ω ∈ Ω_good := by
    filter_upwards [hA₀_ae 0, hA0_raw, hrat_ae] with ω h0 h0' hr
    exact ⟨by simpa [h0] using h0', fun q r hq hr' hqr ↦ hr ⟨(q, r), hq, hr', hqr⟩⟩
  let A : I → Ω → ℝ := fun t ω ↦ if ω ∈ Ω_good then A₀ t ω else 0
  let M : I → Ω → ℝ := fun t ω ↦ if ω ∈ Ω_good then M₀ t ω else X t ω
  have hX_eq : ∀ t ω, X t ω = A t ω + M t ω := fun _ _ ↦ by
    dsimp only [A, M, A₀]; split_ifs <;> ring
  have hA_ae_raw : ∀ t, A t =ᵐ[P] A_raw t := fun t ↦ by
    filter_upwards [hgood_ae, hA₀_ae t] with ω hω h0; simpa [A, hω] using h0
  have hM_ae_M₀ : ∀ t, M t =ᵐ[P] M₀ t := fun _ ↦ hgood_ae.mono fun _ hω ↦ by simp [M, hω]
  have hM_mart : Martingale M ℱ P :=
    ⟨fun t ↦ hℱ.stronglyMeasurable_of_ae_eq (hM₀_mart.stronglyAdapted t) (hM_ae_M₀ t),
      fun s t hst ↦ (condExp_congr_ae (hM_ae_M₀ t)).trans
        ((hM₀_mart.condExp_ae_eq hst).trans (hM_ae_M₀ s).symm)⟩
  have hA_adapt : StronglyAdapted ℱ A := fun t ↦
    hℱ.stronglyMeasurable_of_ae_eq (hA_meas_raw t) (hA_ae_raw t)
  have hA_cad : ∀ ω, IsCadlag (fun t ↦ A t ω) := fun ω ↦ by
    by_cases hω : ω ∈ Ω_good <;> [simpa [A, hω] using hA₀_cad ω; simp [A, hω]]
  have hA_mono : ∀ ω, Monotone (fun t ↦ A t ω) := fun ω ↦ by
    by_cases hω : ω ∈ Ω_good
    · simpa [A, hω] using monotone_of_rat_monotone_of_isRightContinuous
        (hA₀_cad ω).isRightContinuous hω.2
    · simpa [A, hω] using monotone_const
  have hA_zero : ∀ ω, A 0 ω = 0 := fun ω ↦ by
    by_cases hω : ω ∈ Ω_good <;> [simpa [A, hω] using hω.1; simp [A, hω]]
  have hA_int1 : Integrable (A 1) P := (hA_int_raw 1).congr (hA_ae_raw 1).symm
  have hmul : ∀ Y : Ω → ℝ, Measurable Y → (∃ C : ℝ, ∀ ω, |Y ω| ≤ C) →
      (directedUltrafilter I).InfinitesimallyClose
        ((fun i ↦ ∫ ω, Y ω *
            partitionCompensator ℱ P X (hyperfiniteUnitPartitionStage i) 1 ω ∂P) : Germ _ ℝ)
        ((∫ ω, Y ω * A 1 ω ∂P : ℝ) : Germ _ ℝ) := fun Y hY hC ↦ by
    have heq : ∫ ω, Y ω * A_raw 1 ω ∂P = ∫ ω, Y ω * A 1 ω ∂P :=
      integral_congr_ae ((hA_ae_raw 1).symm.mono fun _ h ↦ by dsimp only; rw [h])
    exact heq ▸ hmul_raw Y hY hC
  refine ⟨A, M, hX_eq, hM_mart, fun ω ↦ by
      by_cases hω : ω ∈ Ω_good <;> [simpa [M, hω] using hM₀_cad ω; simpa [M, hω] using hX_cad ω],
    hA_adapt, ⟨hA_adapt, hA_mono, hA_cad, hA_zero, hA_int1, fun N hN hN_cad C hN_bdd ↦
      eq_of_infinitesimallyClose_const
        (infinitesimallyClose_partitionCompensator_stieltjes hX hX_eq hM_mart hN hN_cad hN_bdd
          hA_adapt hA_mono hA_cad hA_zero hA_int1)
        (hmul (N 1) ((hN.stronglyAdapted 1).mono (ℱ.le 1)).measurable ⟨C, hN_bdd 1⟩)⟩,
    fun t F hF ↦ by
      rw [setIntegral_congr_ae hF ((hA_ae_raw t).mono fun _ h _ ↦ h)]; exact hclose_t_raw t F hF,
    hmul⟩

/-- **Natural càdlàg Doob–Meyer decomposition (existence)**: under the usual conditions on a finite
measure space, every càdlàg Class D submartingale `X` on `Set.Icc (0 : ℝ) 1` decomposes as
`X = A + M` with `M` a càdlàg martingale and `A` a strongly adapted natural process. -/
theorem exists_natural_doobMeyer {ℱ : Filtration (Set.Icc (0 : ℝ) 1) mΩ} {P : Measure Ω}
    [IsFiniteMeasure P] (hℱ : SatisfiesUsualConditions ℱ P) {X : Set.Icc (0 : ℝ) 1 → Ω → ℝ}
    (hX : Submartingale X ℱ P) (hX_cad : ∀ ω, IsCadlag (fun t ↦ X t ω)) (hD : IsClassD ℱ P X) :
    ∃ A M : Set.Icc (0 : ℝ) 1 → Ω → ℝ,
      (∀ t ω, X t ω = A t ω + M t ω) ∧ Martingale M ℱ P ∧ (∀ ω, IsCadlag (fun t ↦ M t ω)) ∧
      StronglyAdapted ℱ A ∧ IsNaturalProcess ℱ P A := by
  obtain ⟨A, M, hX_eq, hM_mart, hM_cad, hA_adapt, hA_nat, _, _⟩ :=
    exists_natural_doobMeyer_with_standardization hℱ hX hX_cad hD
  exact ⟨A, M, hX_eq, hM_mart, hM_cad, hA_adapt, hA_nat⟩

/-- **Natural càdlàg Doob–Meyer decomposition (uniqueness)**: under the usual conditions on a finite
measure space, any two decompositions `X = A + M = A' + M'` with martingales `M, M'` and natural
compensators `A, A'` have indistinguishable compensators `∀ᵐ ω ∂P, ∀ t, A t ω = A' t ω`. -/
theorem natural_doobMeyer_unique {ℱ : Filtration (Set.Icc (0 : ℝ) 1) mΩ} {P : Measure Ω}
    [IsFiniteMeasure P] (hℱ : SatisfiesUsualConditions ℱ P)
    {X A M A' M' : Set.Icc (0 : ℝ) 1 → Ω → ℝ}
    (hX : ∀ t ω, X t ω = A t ω + M t ω) (hX' : ∀ t ω, X t ω = A' t ω + M' t ω)
    (hM : Martingale M ℱ P) (hM' : Martingale M' ℱ P)
    (hA_nat : IsNaturalProcess ℱ P A) (hA'_nat : IsNaturalProcess ℱ P A') :
    ∀ᵐ ω ∂P, ∀ t, A t ω = A' t ω := by
  have hA_adapt : StronglyAdapted ℱ A := hA_nat.stronglyAdapted
  have hA'_adapt : StronglyAdapted ℱ A' := hA'_nat.stronglyAdapted
  have hA_int : ∀ t, Integrable (A t) P := fun t ↦
    hA_nat.integrable_one.mono' ((hA_adapt t).mono (ℱ.le t)).aestronglyMeasurable
      (.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (hA_nat.zero ω ▸ hA_nat.mono ω unitInterval.nonneg')]
        exact hA_nat.mono ω (le_one_Icc t))
  have hX_sub : Submartingale X ℱ P := by
    rw [show X = A + M from funext fun t ↦ funext fun ω ↦ hX t ω]
    exact Submartingale.add
      ⟨hA_adapt, fun s t hst ↦ (condExp_of_stronglyMeasurable (ℱ.le s) (hA_adapt s) (hA_int s)) ▸
        condExp_mono (hA_int s) (hA_int t) (.of_forall fun ω ↦ hA_nat.mono ω hst), hA_int⟩
      hM.submartingale
  have hA1_eq : A 1 =ᵐ[P] A' 1 :=
    Integrable.ae_eq_of_forall_setIntegral_eq (A 1) (A' 1)
      hA_nat.integrable_one hA'_nat.integrable_one fun F hF _ ↦ by
        let ξ : Ω → ℝ := F.indicator (fun _ ↦ (1 : ℝ))
        have hξ_int : Integrable ξ P := (integrable_const (1 : ℝ)).indicator hF
        have hξ_bdd : ∀ ω, |ξ ω| ≤ 1 := fun ω ↦ by by_cases hω : ω ∈ F <;> simp [ξ, hω]
        obtain ⟨N, hN_mart, hN_cad, hN_ae, hN_bdd⟩ :=
          exists_cadlag_bounded_martingale_condExp hℱ hξ_int zero_le_one (.of_forall hξ_bdd)
        have hNA_eq : ∫ ω, N 1 ω * A 1 ω ∂P = ∫ ω, N 1 ω * A' 1 ω ∂P :=
          eq_of_infinitesimallyClose_const
            (hA_nat.integral_stieltjes_eq hN_mart hN_cad hN_bdd ▸
              infinitesimallyClose_partitionCompensator_stieltjes hX_sub hX hM hN_mart hN_cad
                hN_bdd hA_adapt hA_nat.mono hA_nat.isCadlag hA_nat.zero hA_nat.integrable_one)
            (hA'_nat.integral_stieltjes_eq hN_mart hN_cad hN_bdd ▸
              infinitesimallyClose_partitionCompensator_stieltjes hX_sub hX' hM' hN_mart hN_cad
                hN_bdd hA'_adapt hA'_nat.mono hA'_nat.isCadlag hA'_nat.zero hA'_nat.integrable_one)
        have hset_eq : ∀ (B : Ω → ℝ), StronglyMeasurable[ℱ 1] B → Integrable B P →
            ∫ ω in F, B ω ∂P = ∫ ω, N 1 ω * B ω ∂P := fun B hB_meas hB_int ↦ by
          have hξB_int : Integrable (ξ * B) P :=
            hB_int.bdd_mul (measurable_const.indicator hF).aestronglyMeasurable
              (.of_forall fun ω ↦ by simpa [Real.norm_eq_abs] using hξ_bdd ω)
          rw [← integral_indicator hF,
            show F.indicator B = ξ * B from funext fun ω ↦ by by_cases hω : ω ∈ F <;> simp [ξ, hω],
            ← integral_condExp (ℱ.le 1),
            integral_congr_ae (condExp_mul_of_stronglyMeasurable_right hB_meas hξB_int hξ_int)]
          exact integral_congr_ae ((hN_ae 1).symm.mono fun _ h ↦ by
            simp only [Pi.mul_apply]; rw [h])
        rw [hset_eq (A 1) (hA_adapt 1) hA_nat.integrable_one,
          hset_eq (A' 1) (hA'_adapt 1) hA'_nat.integrable_one, hNA_eq]
  have hmod : IsModification P A A' := fun t ↦ by
    have hM_diff : M' 1 - M 1 =ᵐ[P] (0 : Ω → ℝ) := hA1_eq.mono fun ω hω ↦ by
      simp only [Pi.sub_apply, Pi.zero_apply]; linarith [hX 1 ω, hX' 1 ω]
    have hce0 : P[M' 1 - M 1 | ℱ t] =ᵐ[P] 0 :=
      (condExp_congr_ae hM_diff).trans (by rw [condExp_zero])
    filter_upwards [hce0, condExp_sub (hM'.integrable 1) (hM.integrable 1) (ℱ t),
      hM'.condExp_ae_eq (le_one_Icc t), hM.condExp_ae_eq (le_one_Icc t)] with ω h0 hsub h1 h2
    simp only [Pi.sub_apply, Pi.zero_apply] at h0 hsub; linarith [hX t ω, hX' t ω]
  exact hmod.indistinguishable_of_isCadlag
    (.of_forall hA_nat.isCadlag) (.of_forall hA'_nat.isCadlag)

end DoobMeyerDecomposition

end PaperLib.ProbabilityTheory
