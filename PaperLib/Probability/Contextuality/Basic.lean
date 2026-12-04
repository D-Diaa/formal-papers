module

public import PaperLib.Probability.Coupling.MaximalCoupling
public import TauCeti.MeasureTheory.OptimalTransport.MultiMarginal.Basic

import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.Topology.Compactness.Compact
import TauCeti.MeasureTheory.Measure.TotalVariation.Countable

/-!
# CbD Foundations: Content-Context Families, Couplings, and Contextuality Degree

This module establishes the measure-theoretic foundations of Contextuality-by-Default (CbD) on
arbitrary measurable outcome spaces. A *content-context family* (`ContentContextFamily`) consists of
a set of contents `Q`, a set of contexts `C`, an incidence relation `inc : Q → C → Prop`, and a
within-context joint probability distribution `law c` for the bunch of contents measured in each
context `c`.

Global *family couplings* (`IsFamilyCoupling`, `FamilyCoupling`) are joint probability measures on
the product over all incident content-context pairs `(q, c)` whose projection to each context `c`
recovers `law c`. Over a finite context set, the independent product across contexts always yields a
valid family coupling.

Pairwise agreement across contexts is governed by the *coupling disagreement distance*
`couplingDist μ ν`, defined as the infimum off-diagonal probability over bundled couplings
`TauCeti.Coupling μ ν` and identified via Dobrushin's maximal coupling theorem with half of
Mathlib's total variation distance `tvDist μ ν / 2`. For dichotomous (`Bool`) marginals, the unique
maximal coupling `binaryMaxCoupling` is constructed explicitly.

A content-context family is *noncontextual* (`IsNoncontextual`) when it admits a family coupling
that simultaneously attains the isolated pairwise coupling distance `couplingDist` on every
content-sharing pair of contexts. For any finite family of content-sharing connection pairs, the
*contextuality degree* `contextualityDegree` measures the excess of the minimum total disagreement
over the sum of isolated pairwise distances. When contents, contexts, and discrete outcome spaces
are finite, compactness of the simplex of probability measures yields exact attainment of the
minimum total disagreement, characterizing noncontextuality by vanishing contextuality degree and
contextuality by strict positivity. For consistently connected families, noncontextuality is
characterized equivalently by the existence of a single global joint probability measure over all
contents whose projections recover every context law.

## Main declarations

* `ProbabilityTheory.ContentContextFamily`, `ContentContextFamily.VarIndex`,
  `ContentContextFamily.contextProj`, `ContentContextFamily.marginal`,
  `ContentContextFamily.IsConsistentlyConnected`: content-context families, context projections,
  within-context single-content marginals, and consistent connectedness.
* `ProbabilityTheory.couplingDist`, `couplingDist_eq_tvDist_div_two`,
  `couplingDist_eq_zero_iff`, `couplingDist_triangle`: pairwise coupling disagreement distance and
  metric properties via Dobrushin's maximal coupling theorem.
* `ProbabilityTheory.boolProbMeasure`, `couplingDist_bool_eq_abs`,
  `ProbabilityTheory.binaryMaxCoupling`,
  `eq_binaryMaxCoupling_of_measureReal_compl_diagonal_eq`: explicit dichotomous (`Bool`) maximal
  coupling and its uniqueness.
* `ContentContextFamily.IsFamilyCoupling`, `ContentContextFamily.FamilyCoupling`,
  `ContentContextFamily.indepCoupling`, `ContentContextFamily.pairSubcoupling`,
  `ContentContextFamily.pairDisagreement`: family couplings, independent existence, pairwise
  subcouplings, and disagreement probabilities.
* `ContentContextFamily.IsPairwiseMaximalCoupling`, `ContentContextFamily.IsNoncontextual`,
  `ContentContextFamily.IsContextual`, `ContentContextFamily.ContentPair`,
  `ContentContextFamily.totalPairDisagreement`, `ContentContextFamily.minTotalDisagreement`,
  `ContentContextFamily.sumIsolatedDist`, `ContentContextFamily.contextualityDegree`:
  noncontextuality, contextuality degree, and exact optimality characterizations.
* `ContentContextFamily.exists_minimizer_totalPairDisagreement`,
  `ContentContextFamily.isNoncontextual_iff_contextualityDegree_eq_zero`,
  `ContentContextFamily.isContextual_iff_contextualityDegree_pos`: finite-outcome compactness and
  exact attainment of the contextuality degree.
* `ContentContextFamily.isNoncontextual_iff_exists_global_joint`: equivalence between
  noncontextuality and a global joint distribution over contents for consistently connected
  families.
* `ProbabilityTheory.exists_isConsistentlyConnected_isNoncontextual`,
  `ProbabilityTheory.exists_not_isConsistentlyConnected_isNoncontextual`: concrete 2-content
  2-context binary witnesses illustrating both consistently and inconsistently connected
  noncontextual families.
-/

public section

noncomputable section

open MeasureTheory Set TauCeti
open scoped BigOperators ENNReal

namespace ProbabilityTheory

/-! ### Content-Context Families -/

/-- A **content-context family** specifying a set of contents `Q`, a set of contexts `C`, measurable
outcome spaces `α q`, an incidence relation `inc q c` indicating whether content `q` is measured in
context `c`, and a within-context joint probability law `law c` for the bunch of contents measured
in each context `c`. -/
@[ext]
structure ContentContextFamily (Q C : Type*) (α : Q → Type*)
    [∀ q, MeasurableSpace (α q)] where
  /-- Incidence relation specifying whether content `q` is measured in context `c`. -/
  inc : Q → C → Prop
  /-- Within-context joint probability distribution for the bunch of contents measured in `c`. -/
  law : ∀ c : C, ProbabilityMeasure (∀ q : {q : Q // inc q c}, α q.1)

namespace ContentContextFamily

section BasicAPI

variable {Q C : Type*} {α : Q → Type*} [∀ q, MeasurableSpace (α q)]

/-- Index type of all incident content-context pairs `(q, c)` in a content-context family `F`. -/
abbrev VarIndex (F : ContentContextFamily Q C α) : Type _ :=
  {p : Q × C // F.inc p.1 p.2}

/-- Projection of a global realization over `F.VarIndex` onto the bunch of contents measured in
context `c`. -/
def contextProj (F : ContentContextFamily Q C α) (c : C)
    (x : ∀ p : F.VarIndex, α p.1.1) : ∀ q : {q : Q // F.inc q c}, α q.1 :=
  fun q ↦ x ⟨(q.1, c), q.2⟩

/-- Evaluation formula for `ContentContextFamily.contextProj`. -/
@[simp, grind =]
theorem contextProj_apply (F : ContentContextFamily Q C α) (c : C)
    (x : ∀ p : F.VarIndex, α p.1.1) (q : {q : Q // F.inc q c}) :
    F.contextProj c x q = x ⟨(q.1, c), q.2⟩ := by
  rfl

/-- Context projection is measurable on the product σ-algebra. -/
theorem measurable_contextProj (F : ContentContextFamily Q C α) (c : C) :
    Measurable (F.contextProj c) :=
  Measurable.of_eval fun q ↦ measurable_pi_apply (⟨(q.1, c), q.2⟩ : F.VarIndex)

/-- Single-content marginal probability distribution of content `q` inside context `c`. -/
def marginal (F : ContentContextFamily Q C α) (q : Q) (c : C) (h : F.inc q c) :
    ProbabilityMeasure (α q) :=
  (F.law c).map (Function.eval (⟨q, h⟩ : {q : Q // F.inc q c}))

/-- Unfolding formula for `ContentContextFamily.marginal`. -/
theorem marginal_def (F : ContentContextFamily Q C α) (q : Q) (c : C) (h : F.inc q c) :
    F.marginal q c h = (F.law c).map (Function.eval (⟨q, h⟩ : {q : Q // F.inc q c})) := by
  rfl

/-- Underlying measure coercion of `ContentContextFamily.marginal`. -/
@[simp, grind =]
theorem coe_marginal (F : ContentContextFamily Q C α) (q : Q) (c : C) (h : F.inc q c) :
    ((F.marginal q c h : ProbabilityMeasure (α q)) : Measure (α q)) =
      (F.law c : Measure (∀ q' : {q' : Q // F.inc q' c}, α q'.1)).map
        (fun x ↦ x ⟨q, h⟩) := by
  rfl

/-- A content-context family `F` is **consistently connected** (satisfies no-signaling /
no-disturbance) if the marginal distribution of every content `q` is independent of the context `c`
in which `q` is measured. -/
def IsConsistentlyConnected (F : ContentContextFamily Q C α) : Prop :=
  ∀ q c₁ c₂ (h₁ : F.inc q c₁) (h₂ : F.inc q c₂), F.marginal q c₁ h₁ = F.marginal q c₂ h₂

/-- Unfolding formula for `ContentContextFamily.IsConsistentlyConnected`. -/
theorem isConsistentlyConnected_def (F : ContentContextFamily Q C α) :
    F.IsConsistentlyConnected =
      (∀ q c₁ c₂ (h₁ : F.inc q c₁) (h₂ : F.inc q c₂), F.marginal q c₁ h₁ = F.marginal q c₂ h₂) := by
  rfl

/-- Defining characterization of `ContentContextFamily.IsConsistentlyConnected`. -/
@[simp, grind =]
theorem isConsistentlyConnected_iff (F : ContentContextFamily Q C α) :
    F.IsConsistentlyConnected ↔
      ∀ q c₁ c₂ (h₁ : F.inc q c₁) (h₂ : F.inc q c₂), F.marginal q c₁ h₁ = F.marginal q c₂ h₂ := by
  rfl

end BasicAPI

end ContentContextFamily

/-! ### Pairwise Coupling Disagreement Distance -/

section CouplingDist

variable {X : Type*} [MeasurableSpace X]

/-- **Pairwise coupling disagreement distance** between two probability measures `μ` and `ν` on `X`:
the infimum of the off-diagonal probability `π.real (Set.diagonal X)ᶜ` over all bundled probability
couplings `π : TauCeti.Coupling μ ν`. -/
def couplingDist (μ ν : ProbabilityMeasure X) : ℝ :=
  ⨅ π : Coupling μ ν, (π.1 : Measure (X × X)).real (diagonal X)ᶜ

/-- Unfolding formula for `ProbabilityTheory.couplingDist`. -/
theorem couplingDist_def (μ ν : ProbabilityMeasure X) :
    couplingDist μ ν = ⨅ π : Coupling μ ν, (π.1 : Measure (X × X)).real (diagonal X)ᶜ := by
  rfl

/-- For every bundled coupling `π : TauCeti.Coupling μ ν`, `couplingDist μ ν` is bounded above by
the off-diagonal probability of `π`. -/
theorem couplingDist_le_measureReal_compl_diagonal {μ ν : ProbabilityMeasure X}
    (π : Coupling μ ν) :
    couplingDist μ ν ≤ (π.1 : Measure (X × X)).real (diagonal X)ᶜ :=
  ciInf_le ⟨0, by rintro _ ⟨σ, rfl⟩; exact measureReal_nonneg⟩ π

/-- `couplingDist μ ν` is nonnegative. -/
theorem couplingDist_nonneg (μ ν : ProbabilityMeasure X) : 0 ≤ couplingDist μ ν :=
  le_ciInf fun _ ↦ measureReal_nonneg

/-- `couplingDist μ ν` is at most `1`. -/
theorem couplingDist_le_one (μ ν : ProbabilityMeasure X) : couplingDist μ ν ≤ 1 := by
  calc
    couplingDist μ ν ≤ ((Coupling.prod μ ν).1 : Measure (X × X)).real (diagonal X)ᶜ :=
      couplingDist_le_measureReal_compl_diagonal (Coupling.prod μ ν)
    _ ≤ 1 := measureReal_le_one

section MeasurableDiagonal

variable [MeasurableEq X]

/-- On a space with measurable diagonal, `couplingDist μ ν` equals half of Mathlib's total variation
distance `tvDist μ.toMeasure ν.toMeasure / 2`. -/
theorem couplingDist_eq_tvDist_div_two (μ ν : ProbabilityMeasure X) :
    couplingDist μ ν = tvDist μ.toMeasure ν.toMeasure / 2 := by
  rw [couplingDist_def, tvDist_eq_two_mul_iInf_coupling]
  ring

/-- The coupling disagreement distance from a probability measure to itself is `0`. -/
@[simp]
theorem couplingDist_self (μ : ProbabilityMeasure X) : couplingDist μ μ = 0 := by
  rw [couplingDist_eq_tvDist_div_two, tvDist_self, zero_div]

/-- `couplingDist` is symmetric. -/
theorem couplingDist_symm (μ ν : ProbabilityMeasure X) : couplingDist μ ν = couplingDist ν μ := by
  rw [couplingDist_eq_tvDist_div_two, couplingDist_eq_tvDist_div_two, tvDist_comm]

/-- `couplingDist μ ν = 0` if and only if `μ = ν`. -/
@[simp]
theorem couplingDist_eq_zero_iff {μ ν : ProbabilityMeasure X} :
    couplingDist μ ν = 0 ↔ μ = ν := by
  rw [couplingDist_eq_tvDist_div_two, div_eq_zero_iff, or_iff_left (by norm_num : (2 : ℝ) ≠ 0),
    tvDist_eq_zero_iff, ProbabilityMeasure.toMeasure_injective.eq_iff]

/-- **Random-variable disagreement lower bound**: if `ξ` and `η` have laws `μ` and `ν` under a
probability measure `P` on a space with measurable diagonal, then
`couplingDist μ ν ≤ P.real {ω | ξ ω ≠ η ω}`. -/
theorem couplingDist_le_measureReal_ne_of_hasLaw {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ξ η : Ω → X} {μ ν : ProbabilityMeasure X}
    (hξ : HasLaw ξ μ.toMeasure P) (hη : HasLaw η ν.toMeasure P) :
    couplingDist μ ν ≤ P.real {ω | ξ ω ≠ η ω} := by
  rw [couplingDist_eq_tvDist_div_two]
  have hle := tvDist_le_two_mul_measureReal_ne_of_hasLaw hξ hη
  linarith

/-- Triangle inequality for `couplingDist`. -/
theorem couplingDist_triangle (μ ν ρ : ProbabilityMeasure X) :
    couplingDist μ ρ ≤ couplingDist μ ν + couplingDist ν ρ := by
  rw [couplingDist_eq_tvDist_div_two, couplingDist_eq_tvDist_div_two,
    couplingDist_eq_tvDist_div_two]
  have htri := tvDist_triangle μ.toMeasure ν.toMeasure ρ.toMeasure
  linarith

end MeasurableDiagonal

end CouplingDist

/-! ### Dichotomous (`Bool`) Maximal Coupling and Uniqueness -/

section BoolMaximalCoupling

/-- The Bernoulli probability measure on `Bool` assigning probability `u ∈ [0, 1]` to `true` and
`1 - u` to `false`. -/
def boolProbMeasure (u : ℝ) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) : ProbabilityMeasure Bool :=
  ⟨ENNReal.ofReal u • Measure.dirac true + ENNReal.ofReal (1 - u) • Measure.dirac false, by
    refine ⟨?_⟩
    simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul, Measure.dirac_apply' _ .univ,
      indicator_univ, Pi.one_apply, mul_one]
    rw [← ENNReal.ofReal_add hu0 (sub_nonneg.mpr hu1), add_sub_cancel, ENNReal.ofReal_one]⟩

/-- Underlying measure formula for `boolProbMeasure`. -/
theorem coe_boolProbMeasure (u : ℝ) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    (boolProbMeasure u hu0 hu1 : Measure Bool) =
      ENNReal.ofReal u • Measure.dirac true + ENNReal.ofReal (1 - u) • Measure.dirac false := by
  rfl

/-- Probability mass of `{true}` under `boolProbMeasure u`. -/
theorem boolProbMeasure_real_true (u : ℝ) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    (boolProbMeasure u hu0 hu1 : Measure Bool).real {true} = u := by
  rw [measureReal_def, coe_boolProbMeasure]
  simp [ENNReal.toReal_ofReal hu0]

/-- Probability mass of `{true}` under `boolProbMeasure u` as a `ProbabilityMeasure` evaluation. -/
@[simp]
theorem boolProbMeasure_coe_true (u : ℝ) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    ((boolProbMeasure u hu0 hu1 {true} : NNReal) : ℝ) = u := by
  rw [← ProbabilityMeasure.measureReal_eq_coe_coeFn]
  exact boolProbMeasure_real_true u hu0 hu1

/-- Probability mass of `{false}` under `boolProbMeasure u`. -/
theorem boolProbMeasure_real_false (u : ℝ) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    (boolProbMeasure u hu0 hu1 : Measure Bool).real {false} = 1 - u := by
  rw [measureReal_def, coe_boolProbMeasure]
  simp [ENNReal.toReal_ofReal (sub_nonneg.mpr hu1)]

/-- Probability mass of `{false}` under `boolProbMeasure u` as a `ProbabilityMeasure` evaluation. -/
@[simp]
theorem boolProbMeasure_coe_false (u : ℝ) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    ((boolProbMeasure u hu0 hu1 {false} : NNReal) : ℝ) = 1 - u := by
  rw [← ProbabilityMeasure.measureReal_eq_coe_coeFn]
  exact boolProbMeasure_real_false u hu0 hu1

private lemma prob_bool_real_true_add_false (μ : ProbabilityMeasure Bool) :
    (μ : Measure Bool).real {true} + (μ : Measure Bool).real {false} = 1 := by
  have huniv : ({true} : Set Bool) ∪ {false} = univ := by
    ext b; cases b <;> simp
  have hdisj : Disjoint ({true} : Set Bool) {false} := by simp
  rw [← measureReal_union hdisj (measurableSet_singleton false), huniv, probReal_univ]

private lemma prob_bool_real_false_eq (μ : ProbabilityMeasure Bool) :
    (μ : Measure Bool).real {false} = 1 - (μ : Measure Bool).real {true} := by
  linarith [prob_bool_real_true_add_false μ]

/-- On `Bool`, the coupling disagreement distance between `μ` and `ν` is the absolute difference
between their `true`-probabilities. -/
theorem couplingDist_bool_eq_abs (μ ν : ProbabilityMeasure Bool) :
    couplingDist μ ν = |(μ : Measure Bool).real {true} - (ν : Measure Bool).real {true}| := by
  rw [couplingDist_eq_tvDist_div_two, tvDist_eq_tsum_abs_singleton, tsum_fintype,
    Fintype.sum_bool, prob_bool_real_false_eq μ, prob_bool_real_false_eq ν]
  have hsub : 1 - (μ : Measure Bool).real {true} - (1 - (ν : Measure Bool).real {true}) =
      -((μ : Measure Bool).real {true} - (ν : Measure Bool).real {true}) := by ring
  rw [hsub, abs_neg]
  ring

private lemma bool_prod_compl_diagonal_eq :
    (diagonal Bool)ᶜ = ({(true, false)} : Set (Bool × Bool)) ∪ {(false, true)} := by
  ext ⟨a, b⟩
  cases a <;> cases b <;> simp

private lemma bool_prod_fst_true_eq :
    Prod.fst ⁻¹' ({true} : Set Bool) =
      ({(true, true)} : Set (Bool × Bool)) ∪ {(true, false)} := by
  ext ⟨a, b⟩
  cases a <;> cases b <;> simp

private lemma bool_prod_fst_false_eq :
    Prod.fst ⁻¹' ({false} : Set Bool) =
      ({(false, true)} : Set (Bool × Bool)) ∪ {(false, false)} := by
  ext ⟨a, b⟩
  cases a <;> cases b <;> simp

private lemma bool_prod_snd_true_eq :
    Prod.snd ⁻¹' ({true} : Set Bool) =
      ({(true, true)} : Set (Bool × Bool)) ∪ {(false, true)} := by
  ext ⟨a, b⟩
  cases a <;> cases b <;> simp

private lemma bool_prod_snd_false_eq :
    Prod.snd ⁻¹' ({false} : Set Bool) =
      ({(true, false)} : Set (Bool × Bool)) ∪ {(false, false)} := by
  ext ⟨a, b⟩
  cases a <;> cases b <;> simp

private lemma bool_coupling_row_col_sums {μ ν : ProbabilityMeasure Bool} (π : Coupling μ ν) :
    ((π.1 : Measure (Bool × Bool)).real {(true, true)} +
        (π.1 : Measure (Bool × Bool)).real {(true, false)} = (μ : Measure Bool).real {true}) ∧
    ((π.1 : Measure (Bool × Bool)).real {(false, true)} +
        (π.1 : Measure (Bool × Bool)).real {(false, false)} = (μ : Measure Bool).real {false}) ∧
    ((π.1 : Measure (Bool × Bool)).real {(true, true)} +
        (π.1 : Measure (Bool × Bool)).real {(false, true)} = (ν : Measure Bool).real {true}) ∧
    ((π.1 : Measure (Bool × Bool)).real {(true, false)} +
        (π.1 : Measure (Bool × Bool)).real {(false, false)} = (ν : Measure Bool).real {false}) := by
  have hfst : ∀ b : Bool, (π.1 : Measure (Bool × Bool)).real (Prod.fst ⁻¹' {b}) =
      (μ : Measure Bool).real {b} := fun b ↦ by
    rw [measureReal_def, measureReal_def, ← Measure.map_apply measurable_fst (.singleton b)]
    exact congrArg (fun m : Measure Bool ↦ (m {b}).toReal) π.2.fst_eq
  have hsnd : ∀ b : Bool, (π.1 : Measure (Bool × Bool)).real (Prod.snd ⁻¹' {b}) =
      (ν : Measure Bool).real {b} := fun b ↦ by
    rw [measureReal_def, measureReal_def, ← Measure.map_apply measurable_snd (.singleton b)]
    exact congrArg (fun m : Measure Bool ↦ (m {b}).toReal) π.2.snd_eq
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← measureReal_union (by simp) (.singleton _), ← bool_prod_fst_true_eq, hfst true]
  · rw [← measureReal_union (by simp) (.singleton _), ← bool_prod_fst_false_eq, hfst false]
  · rw [← measureReal_union (by simp) (.singleton _), ← bool_prod_snd_true_eq, hsnd true]
  · rw [← measureReal_union (by simp) (.singleton _), ← bool_prod_snd_false_eq, hsnd false]

private def binaryMaxMeasure (u v : ℝ) : Measure (Bool × Bool) :=
  ENNReal.ofReal (min u v) • Measure.dirac (true, true) +
  ENNReal.ofReal (u - min u v) • Measure.dirac (true, false) +
  ENNReal.ofReal (v - min u v) • Measure.dirac (false, true) +
  ENNReal.ofReal (min (1 - u) (1 - v)) • Measure.dirac (false, false)

private lemma binaryMaxMeasure_apply_cell (u v : ℝ) (a b : Bool) :
    binaryMaxMeasure u v {(a, b)} =
      ENNReal.ofReal
        (match a, b with
        | true, true => min u v
        | true, false => u - min u v
        | false, true => v - min u v
        | false, false => min (1 - u) (1 - v)) := by
  cases a <;> cases b <;>
    simp [binaryMaxMeasure, Measure.dirac_apply' _ (.singleton _)]

/-- Explicit 2×2 maximal coupling of two probability measures `μ` and `ν` on `Bool`, assigning
masses `min u v`, `u - min u v`, `v - min u v`, and `min (1 - u) (1 - v)` to `(true, true)`,
`(true, false)`, `(false, true)`, and `(false, false)` respectively, where `u = μ {true}` and
`v = ν {true}`. -/
def binaryMaxCoupling (μ ν : ProbabilityMeasure Bool) : Coupling μ ν := by
  let u : ℝ := (μ : Measure Bool).real {true}
  let v : ℝ := (ν : Measure Bool).real {true}
  let pTT : ℝ := min u v
  let pTF : ℝ := u - min u v
  let pFT : ℝ := v - min u v
  let pFF : ℝ := min (1 - u) (1 - v)
  have hu0 : 0 ≤ u := measureReal_nonneg
  have hv0 : 0 ≤ v := measureReal_nonneg
  have hu1 : u ≤ 1 := measureReal_le_one
  have hv1 : v ≤ 1 := measureReal_le_one
  have hpTT : 0 ≤ pTT := le_min hu0 hv0
  have hpTF : 0 ≤ pTF := sub_nonneg.mpr (min_le_left u v)
  have hpFT : 0 ≤ pFT := sub_nonneg.mpr (min_le_right u v)
  have hpFF : 0 ≤ pFF := le_min (sub_nonneg.mpr hu1) (sub_nonneg.mpr hv1)
  have hsum_rowT : pTT + pTF = u := by simp [pTT, pTF]
  have hsum_colT : pTT + pFT = v := by simp [pTT, pFT]
  have hsum_rowF : pFT + pFF = 1 - u := by
    dsimp only [pFT, pFF]
    rcases le_total u v with h | h
    · rw [min_eq_left h, min_eq_right (sub_le_sub_left h 1)]
      ring
    · rw [min_eq_right h, min_eq_left (sub_le_sub_left h 1)]
      ring
  have hsum_colF : pTF + pFF = 1 - v := by
    dsimp only [pTF, pFF]
    rcases le_total u v with h | h
    · rw [min_eq_left h, min_eq_right (sub_le_sub_left h 1)]
      ring
    · rw [min_eq_right h, min_eq_left (sub_le_sub_left h 1)]
      ring
  let m : Measure (Bool × Bool) := binaryMaxMeasure u v
  have hm_prob : IsProbabilityMeasure m := by
    refine ⟨?_⟩
    simp only [m, binaryMaxMeasure, _root_.add_apply, _root_.smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ .univ, indicator_univ, Pi.one_apply, mul_one]
    rw [← ENNReal.ofReal_add hpTT hpTF, ← ENNReal.ofReal_add (add_nonneg hpTT hpTF) hpFT,
      ← ENNReal.ofReal_add (add_nonneg (add_nonneg hpTT hpTF) hpFT) hpFF]
    have htot : pTT + pTF + pFT + pFF = 1 := by linarith
    rw [htot, ENNReal.ofReal_one]
  refine ⟨⟨m, hm_prob⟩, ⟨?_, ?_⟩⟩
  · refine Measure.ext_of_singleton fun b ↦ ?_
    change ((m.fst) {b} : ℝ≥0∞) = (μ : Measure Bool) {b}
    rw [Measure.fst_apply (.singleton b)]
    cases b
    · rw [bool_prod_fst_false_eq, measure_union (by simp) (.singleton _)]
      simp only [m, binaryMaxMeasure_apply_cell]
      rw [← ENNReal.ofReal_add hpFT hpFF, hsum_rowF, ← prob_bool_real_false_eq μ,
        ofReal_measureReal]
    · rw [bool_prod_fst_true_eq, measure_union (by simp) (.singleton _)]
      simp only [m, binaryMaxMeasure_apply_cell]
      rw [← ENNReal.ofReal_add hpTT hpTF, hsum_rowT, ofReal_measureReal]
  · refine Measure.ext_of_singleton fun b ↦ ?_
    change ((m.snd) {b} : ℝ≥0∞) = (ν : Measure Bool) {b}
    rw [Measure.snd_apply (.singleton b)]
    cases b
    · rw [bool_prod_snd_false_eq, measure_union (by simp) (.singleton _)]
      simp only [m, binaryMaxMeasure_apply_cell]
      rw [← ENNReal.ofReal_add hpTF hpFF, hsum_colF, ← prob_bool_real_false_eq ν,
        ofReal_measureReal]
    · rw [bool_prod_snd_true_eq, measure_union (by simp) (.singleton _)]
      simp only [m, binaryMaxMeasure_apply_cell]
      rw [← ENNReal.ofReal_add hpTT hpFT, hsum_colT, ofReal_measureReal]

private lemma binaryMaxCoupling_real_cell (μ ν : ProbabilityMeasure Bool) (a b : Bool) :
    ((binaryMaxCoupling μ ν).1 : Measure (Bool × Bool)).real {(a, b)} =
      match a, b with
      | true, true => min ((μ : Measure Bool).real {true}) ((ν : Measure Bool).real {true})
      | true, false =>
          (μ : Measure Bool).real {true} -
            min ((μ : Measure Bool).real {true}) ((ν : Measure Bool).real {true})
      | false, true =>
          (ν : Measure Bool).real {true} -
            min ((μ : Measure Bool).real {true}) ((ν : Measure Bool).real {true})
      | false, false =>
          min (1 - (μ : Measure Bool).real {true}) (1 - (ν : Measure Bool).real {true}) := by
  have hcoe : ((binaryMaxCoupling μ ν).1 : Measure (Bool × Bool)) =
      binaryMaxMeasure ((μ : Measure Bool).real {true}) ((ν : Measure Bool).real {true}) := rfl
  rw [measureReal_def, hcoe, binaryMaxMeasure_apply_cell]
  cases a <;> cases b <;> apply ENNReal.toReal_ofReal
  · exact le_min (sub_nonneg.mpr measureReal_le_one) (sub_nonneg.mpr measureReal_le_one)
  · exact sub_nonneg.mpr (min_le_right _ _)
  · exact sub_nonneg.mpr (min_le_left _ _)
  · exact le_min measureReal_nonneg measureReal_nonneg

/-- Real cell mass of `{(true, true)}` under `binaryMaxCoupling μ ν`. -/
theorem binaryMaxCoupling_real_true_true (μ ν : ProbabilityMeasure Bool) :
    ((binaryMaxCoupling μ ν).1 : Measure (Bool × Bool)).real {(true, true)} =
      min ((μ : Measure Bool).real {true}) ((ν : Measure Bool).real {true}) :=
  binaryMaxCoupling_real_cell μ ν true true

/-- Real cell mass of `{(true, false)}` under `binaryMaxCoupling μ ν`. -/
theorem binaryMaxCoupling_real_true_false (μ ν : ProbabilityMeasure Bool) :
    ((binaryMaxCoupling μ ν).1 : Measure (Bool × Bool)).real {(true, false)} =
      (μ : Measure Bool).real {true} -
        min ((μ : Measure Bool).real {true}) ((ν : Measure Bool).real {true}) :=
  binaryMaxCoupling_real_cell μ ν true false

/-- Real cell mass of `{(false, true)}` under `binaryMaxCoupling μ ν`. -/
theorem binaryMaxCoupling_real_false_true (μ ν : ProbabilityMeasure Bool) :
    ((binaryMaxCoupling μ ν).1 : Measure (Bool × Bool)).real {(false, true)} =
      (ν : Measure Bool).real {true} -
        min ((μ : Measure Bool).real {true}) ((ν : Measure Bool).real {true}) :=
  binaryMaxCoupling_real_cell μ ν false true

/-- Real cell mass of `{(false, false)}` under `binaryMaxCoupling μ ν`. -/
theorem binaryMaxCoupling_real_false_false (μ ν : ProbabilityMeasure Bool) :
    ((binaryMaxCoupling μ ν).1 : Measure (Bool × Bool)).real {(false, false)} =
      min (1 - (μ : Measure Bool).real {true}) (1 - (ν : Measure Bool).real {true}) :=
  binaryMaxCoupling_real_cell μ ν false false

/-- `binaryMaxCoupling μ ν` attains the exact coupling disagreement distance `couplingDist μ ν`. -/
theorem binaryMaxCoupling_real_compl_diagonal (μ ν : ProbabilityMeasure Bool) :
    ((binaryMaxCoupling μ ν).1 : Measure (Bool × Bool)).real (diagonal Bool)ᶜ =
      couplingDist μ ν := by
  rw [bool_prod_compl_diagonal_eq, measureReal_union (by simp) (.singleton _),
    binaryMaxCoupling_real_true_false, binaryMaxCoupling_real_false_true,
    couplingDist_bool_eq_abs]
  rcases le_total ((μ : Measure Bool).real {true}) ((ν : Measure Bool).real {true}) with h | h
  · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]
    ring
  · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]
    ring

/-- Off-diagonal probability of `binaryMaxCoupling μ ν` in `ProbabilityMeasure` coercion form. -/
@[simp]
theorem binaryMaxCoupling_coe_compl_diagonal (μ ν : ProbabilityMeasure Bool) :
    (((binaryMaxCoupling μ ν).1 (diagonal Bool)ᶜ : NNReal) : ℝ) = couplingDist μ ν := by
  rw [← ProbabilityMeasure.measureReal_eq_coe_coeFn]
  exact binaryMaxCoupling_real_compl_diagonal μ ν

/-- **Uniqueness of the maximal coupling for dichotomous (`Bool`) distributions**: any coupling
`π : TauCeti.Coupling μ ν` whose off-diagonal probability equals `couplingDist μ ν` is equal to
`binaryMaxCoupling μ ν`. -/
theorem eq_binaryMaxCoupling_of_measureReal_compl_diagonal_eq {μ ν : ProbabilityMeasure Bool}
    {π : Coupling μ ν}
    (hπ : (π.1 : Measure (Bool × Bool)).real (diagonal Bool)ᶜ = couplingDist μ ν) :
    π = binaryMaxCoupling μ ν := by
  have hdis : (π.1 : Measure (Bool × Bool)).real {(true, false)} +
      (π.1 : Measure (Bool × Bool)).real {(false, true)} =
      |(μ : Measure Bool).real {true} - (ν : Measure Bool).real {true}| := by
    rw [← measureReal_union (by simp) (.singleton _), ← bool_prod_compl_diagonal_eq, hπ,
      couplingDist_bool_eq_abs]
  obtain ⟨hrowT, hrowF, hcolT, hcolF⟩ := bool_coupling_row_col_sums π
  have hTT_eq : (π.1 : Measure (Bool × Bool)).real {(true, true)} =
      min ((μ : Measure Bool).real {true}) ((ν : Measure Bool).real {true}) := by
    rcases le_total ((μ : Measure Bool).real {true}) ((ν : Measure Bool).real {true}) with h | h
    · rw [min_eq_left h]
      rw [abs_of_nonpos (sub_nonpos.mpr h)] at hdis
      linarith
    · rw [min_eq_right h]
      rw [abs_of_nonneg (sub_nonneg.mpr h)] at hdis
      linarith
  have hTF_eq : (π.1 : Measure (Bool × Bool)).real {(true, false)} =
      (μ : Measure Bool).real {true} -
        min ((μ : Measure Bool).real {true}) ((ν : Measure Bool).real {true}) := by linarith
  have hFT_eq : (π.1 : Measure (Bool × Bool)).real {(false, true)} =
      (ν : Measure Bool).real {true} -
        min ((μ : Measure Bool).real {true}) ((ν : Measure Bool).real {true}) := by linarith
  have hFF_eq : (π.1 : Measure (Bool × Bool)).real {(false, false)} =
      min (1 - (μ : Measure Bool).real {true}) (1 - (ν : Measure Bool).real {true}) := by
    rw [prob_bool_real_false_eq μ] at hrowF
    rcases le_total ((μ : Measure Bool).real {true}) ((ν : Measure Bool).real {true}) with h | h
    · rw [min_eq_right (sub_le_sub_left h 1)]
      rw [min_eq_left h] at hFT_eq
      linarith
    · rw [min_eq_left (sub_le_sub_left h 1)]
      rw [min_eq_right h] at hFT_eq
      linarith
  apply Coupling.ext
  refine Measure.ext_of_singleton fun p ↦ ?_
  rw [← ofReal_measureReal (μ := (π.1 : Measure (Bool × Bool))) (s := {p}),
    ← ofReal_measureReal (μ := ((binaryMaxCoupling μ ν).1 : Measure (Bool × Bool))) (s := {p})]
  congr 1
  rcases p with ⟨a, b⟩
  cases a <;> cases b
  · rw [hFF_eq, binaryMaxCoupling_real_false_false]
  · rw [hFT_eq, binaryMaxCoupling_real_false_true]
  · rw [hTF_eq, binaryMaxCoupling_real_true_false]
  · rw [hTT_eq, binaryMaxCoupling_real_true_true]

end BoolMaximalCoupling

/-! ### Family Couplings, Independent Existence, and Pairwise Disagreement -/

namespace ContentContextFamily

section FamilyCouplings

variable {Q C : Type*} {α : Q → Type*} [∀ q, MeasurableSpace (α q)]

/-- A probability measure `π` on `∀ p : F.VarIndex, α p.1.1` is a **family coupling** of `F` if
its projection onto every context `c` equals the within-context distribution `F.law c`. -/
def IsFamilyCoupling (F : ContentContextFamily Q C α)
    (π : ProbabilityMeasure (∀ p : F.VarIndex, α p.1.1)) : Prop :=
  ∀ c : C, (π : Measure _).map (F.contextProj c) = (F.law c : Measure _)

/-- Unfolding formula for `ContentContextFamily.IsFamilyCoupling`. -/
theorem isFamilyCoupling_def (F : ContentContextFamily Q C α)
    (π : ProbabilityMeasure (∀ p : F.VarIndex, α p.1.1)) :
    F.IsFamilyCoupling π =
      (∀ c : C, (π : Measure _).map (F.contextProj c) = (F.law c : Measure _)) := by
  rfl

/-- Defining characterization of `ContentContextFamily.IsFamilyCoupling`. -/
@[simp, grind =]
theorem isFamilyCoupling_iff (F : ContentContextFamily Q C α)
    (π : ProbabilityMeasure (∀ p : F.VarIndex, α p.1.1)) :
    F.IsFamilyCoupling π ↔
      ∀ c : C, (π : Measure _).map (F.contextProj c) = (F.law c : Measure _) := by
  rfl

/-- Bundled type of all family couplings of `F`. -/
abbrev FamilyCoupling (F : ContentContextFamily Q C α) : Type _ :=
  {π : ProbabilityMeasure (∀ p : F.VarIndex, α p.1.1) // F.IsFamilyCoupling π}

/-- Extensionality for bundled family couplings via their underlying measures. -/
@[ext]
theorem FamilyCoupling.ext {F : ContentContextFamily Q C α} {π σ : F.FamilyCoupling}
    (h : (π.1 : Measure (∀ p : F.VarIndex, α p.1.1)) =
      (σ.1 : Measure (∀ p : F.VarIndex, α p.1.1))) : π = σ :=
  Subtype.ext (ProbabilityMeasure.toMeasure_injective h)

/-- Canonical gluing map converting a context-indexed tuple of within-context realizations into a
global realization over `F.VarIndex`. -/
private def uncurryContext (F : ContentContextFamily Q C α)
    (y : ∀ c : C, ∀ q : {q : Q // F.inc q c}, α q.1) : ∀ p : F.VarIndex, α p.1.1 :=
  fun p ↦ y p.1.2 ⟨p.1.1, p.2⟩

private lemma measurable_uncurryContext (F : ContentContextFamily Q C α) :
    Measurable (F.uncurryContext) :=
  Measurable.of_eval fun p ↦
    (measurable_pi_apply (⟨p.1.1, p.2⟩ : {q : Q // F.inc q p.1.2})).comp
      (measurable_pi_apply p.1.2)

/-- **Independent family coupling**: for a content-context family with finitely many contexts `C`,
the pushforward of the independent product `ProbabilityMeasure.pi F.law` along the canonical
currying bijection is a family coupling of `F`. -/
def indepCoupling [Fintype C] (F : ContentContextFamily Q C α) : F.FamilyCoupling := by
  refine ⟨(ProbabilityMeasure.pi F.law).map F.uncurryContext, fun c ↦ ?_⟩
  rw [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_pi,
    Measure.map_map (F.measurable_contextProj c) F.measurable_uncurryContext]
  have hcomp : F.contextProj c ∘ F.uncurryContext = Function.eval c := by
    ext y q
    rfl
  rw [hcomp]
  exact (measurePreserving_eval
    (fun c' : C ↦ (F.law c' : Measure (∀ q : {q : Q // F.inc q c'}, α q.1))) c).map_eq

/-- Every content-context family over a finite set of contexts admits at least one family coupling
(the independent coupling). -/
instance instNonemptyFamilyCoupling [Finite C] (F : ContentContextFamily Q C α) :
    Nonempty F.FamilyCoupling := by
  have := Fintype.ofFinite C
  exact ⟨F.indepCoupling⟩

/-- For any family coupling `π`, the coordinate marginal at `⟨(q, c), h⟩` is `F.marginal q c h`. -/
theorem map_eval_eq_marginal {F : ContentContextFamily Q C α} (π : F.FamilyCoupling)
    (q : Q) (c : C) (h : F.inc q c) :
    (π.1 : Measure (∀ p : F.VarIndex, α p.1.1)).map
      (Function.eval (⟨(q, c), h⟩ : F.VarIndex)) = (F.marginal q c h : Measure (α q)) := by
  have hcomp : (Function.eval (⟨(q, c), h⟩ : F.VarIndex) :
      (∀ p : F.VarIndex, α p.1.1) → α q) =
      (fun y : ∀ q' : {q' : Q // F.inc q' c}, α q'.1 ↦ y ⟨q, h⟩) ∘ F.contextProj c := by
    ext x
    rfl
  rw [hcomp, ← Measure.map_map (measurable_pi_apply (⟨q, h⟩ : {q' : Q // F.inc q' c}))
    (F.measurable_contextProj c), π.2 c, coe_marginal]

/-- Pairwise subcoupling induced by a family coupling `π` on a content `q` shared by contexts `c₁`
and `c₂`. -/
def pairSubcoupling (F : ContentContextFamily Q C α) (π : F.FamilyCoupling)
    (q : Q) (c₁ c₂ : C) (h₁ : F.inc q c₁) (h₂ : F.inc q c₂) :
    Coupling (F.marginal q c₁ h₁) (F.marginal q c₂ h₂) :=
  ⟨π.1.map (fun x ↦ (x ⟨(q, c₁), h₁⟩, x ⟨(q, c₂), h₂⟩)), by
    rw [ProbabilityMeasure.toMeasure_map]
    exact isCoupling_map_prodMk_of_aemeasurable
      (measurable_pi_apply (⟨(q, c₁), h₁⟩ : F.VarIndex)).aemeasurable
      (measurable_pi_apply (⟨(q, c₂), h₂⟩ : F.VarIndex)).aemeasurable
      (F.map_eval_eq_marginal π q c₁ h₁)
      (F.map_eval_eq_marginal π q c₂ h₂)⟩

/-- Underlying measure coercion of `ContentContextFamily.pairSubcoupling`. -/
@[simp]
theorem coe_pairSubcoupling (F : ContentContextFamily Q C α) (π : F.FamilyCoupling)
    (q : Q) (c₁ c₂ : C) (h₁ : F.inc q c₁) (h₂ : F.inc q c₂) :
    ((F.pairSubcoupling π q c₁ c₂ h₁ h₂).1 : Measure (α q × α q)) =
      (π.1 : Measure (∀ p : F.VarIndex, α p.1.1)).map
        (fun x ↦ (x ⟨(q, c₁), h₁⟩, x ⟨(q, c₂), h₂⟩)) := by
  rfl

/-- Probability under a family coupling `π` that content `q` takes distinct values in contexts `c₁`
and `c₂`. -/
def pairDisagreement (F : ContentContextFamily Q C α) (π : F.FamilyCoupling)
    (q : Q) (c₁ c₂ : C) (h₁ : F.inc q c₁) (h₂ : F.inc q c₂) : ℝ :=
  (π.1 : Measure (∀ p : F.VarIndex, α p.1.1)).real {x | x ⟨(q, c₁), h₁⟩ ≠ x ⟨(q, c₂), h₂⟩}

/-- Unfolding formula for `ContentContextFamily.pairDisagreement`. -/
theorem pairDisagreement_def (F : ContentContextFamily Q C α) (π : F.FamilyCoupling)
    (q : Q) (c₁ c₂ : C) (h₁ : F.inc q c₁) (h₂ : F.inc q c₂) :
    F.pairDisagreement π q c₁ c₂ h₁ h₂ =
      (π.1 : Measure (∀ p : F.VarIndex, α p.1.1)).real
        {x | x ⟨(q, c₁), h₁⟩ ≠ x ⟨(q, c₂), h₂⟩} := by
  rfl

/-- Pairwise disagreement is nonnegative. -/
theorem pairDisagreement_nonneg (F : ContentContextFamily Q C α) (π : F.FamilyCoupling)
    (q : Q) (c₁ c₂ : C) (h₁ : F.inc q c₁) (h₂ : F.inc q c₂) :
    0 ≤ F.pairDisagreement π q c₁ c₂ h₁ h₂ := by
  rw [pairDisagreement_def]
  exact measureReal_nonneg

/-- Pairwise disagreement is at most `1`. -/
theorem pairDisagreement_le_one (F : ContentContextFamily Q C α) (π : F.FamilyCoupling)
    (q : Q) (c₁ c₂ : C) (h₁ : F.inc q c₁) (h₂ : F.inc q c₂) :
    F.pairDisagreement π q c₁ c₂ h₁ h₂ ≤ 1 := by
  rw [pairDisagreement_def]
  exact measureReal_le_one

/-- Pairwise disagreement of a content with itself in the same context vanishes. -/
@[simp]
theorem pairDisagreement_self (F : ContentContextFamily Q C α) (π : F.FamilyCoupling)
    (q : Q) (c : C) (h : F.inc q c) :
    F.pairDisagreement π q c c h h = 0 := by
  simp [pairDisagreement_def]

/-- Pairwise disagreement is symmetric in the two contexts `c₁` and `c₂`. -/
theorem pairDisagreement_symm (F : ContentContextFamily Q C α) (π : F.FamilyCoupling)
    (q : Q) (c₁ c₂ : C) (h₁ : F.inc q c₁) (h₂ : F.inc q c₂) :
    F.pairDisagreement π q c₁ c₂ h₁ h₂ = F.pairDisagreement π q c₂ c₁ h₂ h₁ := by
  simp only [pairDisagreement_def, ne_comm]

/-- When `α q` has measurable diagonal, `pairDisagreement` equals the off-diagonal probability of
the induced pairwise subcoupling `pairSubcoupling`. -/
theorem pairDisagreement_eq_subcoupling (F : ContentContextFamily Q C α) (π : F.FamilyCoupling)
    (q : Q) [MeasurableEq (α q)] (c₁ c₂ : C) (h₁ : F.inc q c₁) (h₂ : F.inc q c₂) :
    F.pairDisagreement π q c₁ c₂ h₁ h₂ =
      ((F.pairSubcoupling π q c₁ c₂ h₁ h₂).1 : Measure (α q × α q)).real (diagonal (α q))ᶜ := by
  rw [pairDisagreement_def, coe_pairSubcoupling, measureReal_def, measureReal_def]
  have hmap : ((π.1 : Measure (∀ p : F.VarIndex, α p.1.1)).map
      (fun x ↦ (x ⟨(q, c₁), h₁⟩, x ⟨(q, c₂), h₂⟩))) (diagonal (α q))ᶜ =
      (π.1 : Measure (∀ p : F.VarIndex, α p.1.1)) {x | x ⟨(q, c₁), h₁⟩ ≠ x ⟨(q, c₂), h₂⟩} := by
    rw [Measure.map_apply
      ((measurable_pi_apply (⟨(q, c₁), h₁⟩ : F.VarIndex)).prodMk
        (measurable_pi_apply (⟨(q, c₂), h₂⟩ : F.VarIndex)))
      measurableSet_diagonal.compl]
    rfl
  rw [hmap]

/-- Every family coupling disagrees on `(q, c₁)` versus `(q, c₂)` with probability at least the
isolated pairwise coupling distance `couplingDist (F.marginal q c₁ h₁) (F.marginal q c₂ h₂)`. -/
theorem couplingDist_le_pairDisagreement (F : ContentContextFamily Q C α) (π : F.FamilyCoupling)
    (q : Q) [MeasurableEq (α q)] (c₁ c₂ : C) (h₁ : F.inc q c₁) (h₂ : F.inc q c₂) :
    couplingDist (F.marginal q c₁ h₁) (F.marginal q c₂ h₂) ≤
      F.pairDisagreement π q c₁ c₂ h₁ h₂ := by
  rw [F.pairDisagreement_eq_subcoupling π q c₁ c₂ h₁ h₂]
  exact couplingDist_le_measureReal_compl_diagonal (F.pairSubcoupling π q c₁ c₂ h₁ h₂)

end FamilyCouplings

/-! ### Noncontextuality and Contextuality Degree -/

section Noncontextuality

variable {Q C : Type*} {α : Q → Type*} [∀ q, MeasurableSpace (α q)]

/-- A content-sharing pair of contexts `(c₁, c₂)` measuring the same content `q` in a
content-context family `F`. -/
structure ContentPair (F : ContentContextFamily Q C α) where
  /-- The shared content measured in both contexts. -/
  content : Q
  /-- First context measuring `content`. -/
  fstContext : C
  /-- Second context measuring `content`. -/
  sndContext : C
  /-- Proof that `content` is measured in `fstContext`. -/
  fstInc : F.inc content fstContext
  /-- Proof that `content` is measured in `sndContext`. -/
  sndInc : F.inc content sndContext

/-- Total pairwise disagreement of a family coupling `π` summed over an indexed finite collection
`e : ι → ContentPair F` of connection pairs. -/
def totalPairDisagreement (F : ContentContextFamily Q C α) {ι : Type*} [Fintype ι]
    (e : ι → ContentPair F) (π : F.FamilyCoupling) : ℝ :=
  ∑ i, F.pairDisagreement π (e i).content (e i).fstContext (e i).sndContext
    (e i).fstInc (e i).sndInc

/-- Unfolding formula for `ContentContextFamily.totalPairDisagreement`. -/
theorem totalPairDisagreement_def (F : ContentContextFamily Q C α) {ι : Type*} [Fintype ι]
    (e : ι → ContentPair F) (π : F.FamilyCoupling) :
    F.totalPairDisagreement e π =
      ∑ i, F.pairDisagreement π (e i).content (e i).fstContext (e i).sndContext
        (e i).fstInc (e i).sndInc := by
  rfl

/-- Total pairwise disagreement is nonnegative. -/
theorem totalPairDisagreement_nonneg (F : ContentContextFamily Q C α) {ι : Type*} [Fintype ι]
    (e : ι → ContentPair F) (π : F.FamilyCoupling) :
    0 ≤ F.totalPairDisagreement e π :=
  Finset.sum_nonneg fun _ _ ↦ F.pairDisagreement_nonneg π _ _ _ _ _

/-- Infimum of the total pairwise disagreement over all family couplings of `F`. -/
def minTotalDisagreement (F : ContentContextFamily Q C α) {ι : Type*} [Fintype ι]
    (e : ι → ContentPair F) : ℝ :=
  ⨅ π : F.FamilyCoupling, F.totalPairDisagreement e π

/-- Unfolding formula for `ContentContextFamily.minTotalDisagreement`. -/
theorem minTotalDisagreement_def (F : ContentContextFamily Q C α) {ι : Type*} [Fintype ι]
    (e : ι → ContentPair F) :
    F.minTotalDisagreement e = ⨅ π : F.FamilyCoupling, F.totalPairDisagreement e π := by
  rfl

/-- Every family coupling provides an upper bound on `minTotalDisagreement`. -/
theorem minTotalDisagreement_le (F : ContentContextFamily Q C α) {ι : Type*} [Fintype ι]
    (e : ι → ContentPair F) (π : F.FamilyCoupling) :
    F.minTotalDisagreement e ≤ F.totalPairDisagreement e π :=
  ciInf_le ⟨0, by rintro _ ⟨σ, rfl⟩; exact F.totalPairDisagreement_nonneg e σ⟩ π

section WithoutMeasurableEq

/-- A family coupling `π` is **pairwise maximal** if for every content `q` and pair of contexts
`c₁, c₂` measuring `q`, its disagreement probability attains the isolated coupling distance
`couplingDist (F.marginal q c₁ h₁) (F.marginal q c₂ h₂)`. -/
def IsPairwiseMaximalCoupling (F : ContentContextFamily Q C α) (π : F.FamilyCoupling) : Prop :=
  ∀ q c₁ c₂ (h₁ : F.inc q c₁) (h₂ : F.inc q c₂),
    F.pairDisagreement π q c₁ c₂ h₁ h₂ =
      couplingDist (F.marginal q c₁ h₁) (F.marginal q c₂ h₂)

/-- Unfolding formula for `ContentContextFamily.IsPairwiseMaximalCoupling`. -/
theorem isPairwiseMaximalCoupling_def (F : ContentContextFamily Q C α) (π : F.FamilyCoupling) :
    F.IsPairwiseMaximalCoupling π =
      (∀ q c₁ c₂ (h₁ : F.inc q c₁) (h₂ : F.inc q c₂),
        F.pairDisagreement π q c₁ c₂ h₁ h₂ =
          couplingDist (F.marginal q c₁ h₁) (F.marginal q c₂ h₂)) := by
  rfl

/-- Defining characterization of `ContentContextFamily.IsPairwiseMaximalCoupling`. -/
@[simp, grind =]
theorem isPairwiseMaximalCoupling_iff (F : ContentContextFamily Q C α) (π : F.FamilyCoupling) :
    F.IsPairwiseMaximalCoupling π ↔
      ∀ q c₁ c₂ (h₁ : F.inc q c₁) (h₂ : F.inc q c₂),
        F.pairDisagreement π q c₁ c₂ h₁ h₂ =
          couplingDist (F.marginal q c₁ h₁) (F.marginal q c₂ h₂) := by
  rfl

/-- A content-context family `F` is **noncontextual** (in the Contextuality-by-Default sense) if it
admits a pairwise maximal family coupling. -/
def IsNoncontextual (F : ContentContextFamily Q C α) : Prop :=
  ∃ π : F.FamilyCoupling, F.IsPairwiseMaximalCoupling π

/-- Unfolding formula for `ContentContextFamily.IsNoncontextual`. -/
theorem isNoncontextual_def (F : ContentContextFamily Q C α) :
    F.IsNoncontextual = (∃ π : F.FamilyCoupling, F.IsPairwiseMaximalCoupling π) := by
  rfl

/-- Defining characterization of `ContentContextFamily.IsNoncontextual`. -/
@[simp, grind =]
theorem isNoncontextual_iff (F : ContentContextFamily Q C α) :
    F.IsNoncontextual ↔ ∃ π : F.FamilyCoupling, F.IsPairwiseMaximalCoupling π := by
  rfl

/-- A content-context family `F` is **contextual** if it is not noncontextual. -/
def IsContextual (F : ContentContextFamily Q C α) : Prop :=
  ¬ F.IsNoncontextual

/-- Unfolding formula for `ContentContextFamily.IsContextual`. -/
theorem isContextual_def (F : ContentContextFamily Q C α) :
    F.IsContextual = ¬ F.IsNoncontextual := by
  rfl

/-- Defining characterization of `ContentContextFamily.IsContextual`. -/
@[simp, grind =]
theorem isContextual_iff (F : ContentContextFamily Q C α) :
    F.IsContextual ↔ ¬ F.IsNoncontextual := by
  rfl

/-- Sum of isolated pairwise coupling distances over an indexed finite collection
`e : ι → ContentPair F` of connection pairs. -/
def sumIsolatedDist (F : ContentContextFamily Q C α)
    {ι : Type*} [Fintype ι] (e : ι → ContentPair F) : ℝ :=
  ∑ i, couplingDist (F.marginal (e i).content (e i).fstContext (e i).fstInc)
    (F.marginal (e i).content (e i).sndContext (e i).sndInc)

/-- Unfolding formula for `ContentContextFamily.sumIsolatedDist`. -/
theorem sumIsolatedDist_def (F : ContentContextFamily Q C α)
    {ι : Type*} [Fintype ι] (e : ι → ContentPair F) :
    F.sumIsolatedDist e =
      ∑ i, couplingDist (F.marginal (e i).content (e i).fstContext (e i).fstInc)
        (F.marginal (e i).content (e i).sndContext (e i).sndInc) := by
  rfl

/-- **Contextuality degree** of `F` relative to a finite indexed family `e : ι → ContentPair F` of
connection pairs: the excess of the minimum total pairwise disagreement over the sum of isolated
pairwise coupling distances. -/
def contextualityDegree (F : ContentContextFamily Q C α)
    {ι : Type*} [Fintype ι] (e : ι → ContentPair F) : ℝ :=
  F.minTotalDisagreement e - F.sumIsolatedDist e

/-- Unfolding formula for `ContentContextFamily.contextualityDegree`. -/
theorem contextualityDegree_def (F : ContentContextFamily Q C α)
    {ι : Type*} [Fintype ι] (e : ι → ContentPair F) :
    F.contextualityDegree e = F.minTotalDisagreement e - F.sumIsolatedDist e := by
  rfl

end WithoutMeasurableEq

section MeasurableDiagonal

variable [∀ q, MeasurableEq (α q)]

/-- For every family coupling `π`, the sum of isolated pairwise coupling distances bounds the total
pairwise disagreement from below. -/
theorem sumIsolatedDist_le_totalPairDisagreement (F : ContentContextFamily Q C α)
    {ι : Type*} [Fintype ι] (e : ι → ContentPair F) (π : F.FamilyCoupling) :
    F.sumIsolatedDist e ≤ F.totalPairDisagreement e π :=
  Finset.sum_le_sum fun _ _ ↦ F.couplingDist_le_pairDisagreement π _ _ _ _ _

/-- When `F` admits at least one family coupling, the sum of isolated pairwise coupling distances
bounds `minTotalDisagreement` from below. -/
theorem sumIsolatedDist_le_minTotalDisagreement (F : ContentContextFamily Q C α)
    {ι : Type*} [Fintype ι] (e : ι → ContentPair F) [Nonempty F.FamilyCoupling] :
    F.sumIsolatedDist e ≤ F.minTotalDisagreement e :=
  le_ciInf fun π ↦ F.sumIsolatedDist_le_totalPairDisagreement e π

/-- When `F` admits at least one family coupling, its contextuality degree is nonnegative. -/
theorem contextualityDegree_nonneg (F : ContentContextFamily Q C α) {ι : Type*} [Fintype ι]
    (e : ι → ContentPair F) [Nonempty F.FamilyCoupling] :
    0 ≤ F.contextualityDegree e :=
  sub_nonneg.mpr (F.sumIsolatedDist_le_minTotalDisagreement e)

/-- A family coupling attains equality `totalPairDisagreement e π = sumIsolatedDist e` if and only
if it achieves the isolated coupling distance on every connection pair in `e`. -/
theorem totalPairDisagreement_eq_sumIsolatedDist_iff (F : ContentContextFamily Q C α)
    {ι : Type*} [Fintype ι] (e : ι → ContentPair F) (π : F.FamilyCoupling) :
    F.totalPairDisagreement e π = F.sumIsolatedDist e ↔
      ∀ i : ι,
        F.pairDisagreement π (e i).content (e i).fstContext (e i).sndContext
          (e i).fstInc (e i).sndInc =
        couplingDist (F.marginal (e i).content (e i).fstContext (e i).fstInc)
          (F.marginal (e i).content (e i).sndContext (e i).sndInc) := by
  constructor
  · intro heq i
    have hle : ∀ j ∈ (Finset.univ : Finset ι),
        couplingDist (F.marginal (e j).content (e j).fstContext (e j).fstInc)
          (F.marginal (e j).content (e j).sndContext (e j).sndInc) ≤
        F.pairDisagreement π (e j).content (e j).fstContext (e j).sndContext
          (e j).fstInc (e j).sndInc :=
      fun j _ ↦ F.couplingDist_le_pairDisagreement π _ _ _ _ _
    exact ((Finset.sum_eq_sum_iff_of_le hle).mp heq.symm i (Finset.mem_univ i)).symm
  · intro hall
    exact Finset.sum_congr rfl fun i _ ↦ hall i

/-- If `F` is noncontextual, then for any finite indexed collection `e` of connection pairs its
contextuality degree vanishes and its minimum total disagreement equals `sumIsolatedDist e`. -/
theorem contextualityDegree_eq_zero_of_isNoncontextual (F : ContentContextFamily Q C α)
    {ι : Type*} [Fintype ι] (e : ι → ContentPair F) (hnc : F.IsNoncontextual) :
    F.contextualityDegree e = 0 := by
  obtain ⟨π, hπ⟩ := hnc
  have : Nonempty F.FamilyCoupling := ⟨π⟩
  have hπeq : F.totalPairDisagreement e π = F.sumIsolatedDist e :=
    (F.totalPairDisagreement_eq_sumIsolatedDist_iff e π).mpr fun i ↦
      hπ (e i).content (e i).fstContext (e i).sndContext (e i).fstInc (e i).sndInc
  have hmin : F.minTotalDisagreement e = F.sumIsolatedDist e :=
    le_antisymm ((F.minTotalDisagreement_le e π).trans_eq hπeq)
      (F.sumIsolatedDist_le_minTotalDisagreement e)
  rw [contextualityDegree_def, hmin, sub_self]

end MeasurableDiagonal

end Noncontextuality

/-! ### Finite-Outcome Compactness and Exact Attainment -/

section FiniteAttainment

variable {Q C : Type*} {α : Q → Type*} [∀ q, MeasurableSpace (α q)]
  [Finite Q] [Finite C] [∀ q, Finite (α q)] [∀ q, DiscreteMeasurableSpace (α q)]

/-- On a finite discrete space, a nonnegative real probability vector `w : Ω → ℝ` summing to `1`
defines a probability measure assigning mass `ENNReal.ofReal (w x)` to each singleton `{x}`. -/
private def probMeasureOfWeight {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω]
    (w : Ω → ℝ) (hw0 : ∀ x, 0 ≤ w x) (hsum : ∑ x, w x = 1) :
    ProbabilityMeasure Ω :=
  ⟨Measure.sum fun x ↦ ENNReal.ofReal (w x) • Measure.dirac x, by
    refine ⟨?_⟩
    simp only [Measure.sum_apply _ .univ, _root_.smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ .univ, indicator_univ, Pi.one_apply, mul_one, tsum_fintype]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun x _ ↦ hw0 x), hsum, ENNReal.ofReal_one]⟩

private lemma probMeasureOfWeight_real_apply {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω]
    [DiscreteMeasurableSpace Ω] (w : Ω → ℝ) (hw0 : ∀ x, 0 ≤ w x) (hsum : ∑ x, w x = 1)
    (s : Set Ω) [DecidablePred (· ∈ s)] :
    (probMeasureOfWeight w hw0 hsum : Measure Ω).real s =
      ∑ x ∈ Finset.univ.filter (· ∈ s), w x := by
  rw [measureReal_def, probMeasureOfWeight]
  simp only [ProbabilityMeasure.coe_mk,
    Measure.sum_apply _ (DiscreteMeasurableSpace.forall_measurableSet s), _root_.smul_apply,
    smul_eq_mul, Measure.dirac_apply' _ (DiscreteMeasurableSpace.forall_measurableSet s),
    tsum_fintype]
  have hterm : ∀ x : Ω, ENNReal.ofReal (w x) * s.indicator 1 x =
      ENNReal.ofReal (if x ∈ s then w x else 0) := fun x ↦ by
    by_cases hx : x ∈ s <;> simp [hx]
  have hnonneg : ∀ x ∈ Finset.univ, 0 ≤ (if x ∈ s then w x else 0) := fun x _ ↦ by
    by_cases hx : x ∈ s
    · simp [hx, hw0 x]
    · simp [hx]
  simp_rw [hterm, ← ENNReal.ofReal_sum_of_nonneg hnonneg]
  rw [ENNReal.toReal_ofReal (Finset.sum_nonneg hnonneg), Finset.sum_filter]

private lemma measureReal_eq_sum_singleton {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω]
    [DiscreteMeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ] (s : Set Ω)
    [DecidablePred (· ∈ s)] :
    μ.real s = ∑ x ∈ Finset.univ.filter (· ∈ s), μ.real {x} := by
  have hset : s = ⋃ x ∈ Finset.univ.filter (· ∈ s), ({x} : Set Ω) := by
    ext x
    simp
  conv_lhs => rw [hset]
  rw [measureReal_biUnion_finset (fun x _ y _ hxy ↦ Set.disjoint_singleton.mpr hxy)
    (fun _ _ ↦ .singleton _)]

/-- **Finite-outcome compactness and attainment**: when `Q`, `C`, and all outcome spaces `α q` are
finite with discrete measurable structure, the minimum total pairwise disagreement over
`F.FamilyCoupling` is attained by some family coupling `π₀`. -/
theorem exists_minimizer_totalPairDisagreement (F : ContentContextFamily Q C α)
    {ι : Type*} [Fintype ι] (e : ι → ContentPair F) :
    ∃ π₀ : F.FamilyCoupling,
      F.totalPairDisagreement e π₀ = F.minTotalDisagreement e ∧
      IsLeast (range (F.totalPairDisagreement e)) (F.totalPairDisagreement e π₀) := by
  classical
  have := Fintype.ofFinite Q
  have := Fintype.ofFinite C
  have : ∀ q, Fintype (α q) := fun q ↦ Fintype.ofFinite (α q)
  let Ω := ∀ p : F.VarIndex, α p.1.1
  let K : Set (Ω → ℝ) :=
    {w | (∀ x, 0 ≤ w x) ∧ (∑ x, w x = 1) ∧
      ∀ (c : C) (y : ∀ q : {q : Q // F.inc q c}, α q.1),
        ∑ x ∈ Finset.univ.filter (fun x ↦ F.contextProj c x = y), w x =
          (F.law c : Measure _).real {y}}
  have hK_compact : IsCompact K := by
    have hbox : IsCompact (Set.pi Set.univ fun _ : Ω ↦ Set.Icc (0 : ℝ) 1) :=
      isCompact_univ_pi fun _ ↦ isCompact_Icc
    have hK_sub : K ⊆ Set.pi Set.univ fun _ : Ω ↦ Set.Icc (0 : ℝ) 1 := by
      intro w hw x _
      refine ⟨hw.1 x, ?_⟩
      rw [← hw.2.1]
      exact Finset.single_le_sum (fun z _ ↦ hw.1 z) (Finset.mem_univ x)
    have hK_closed : IsClosed K := by
      have h1 : IsClosed {w : Ω → ℝ | ∀ x, 0 ≤ w x} := by
        simpa only [ofPred_forall] using
          isClosed_iInter fun x ↦ isClosed_le continuous_const (continuous_apply x)
      have h2 : IsClosed {w : Ω → ℝ | ∑ x, w x = 1} :=
        isClosed_eq (continuous_finsetSum _ fun x _ ↦ continuous_apply x) continuous_const
      have h3 : IsClosed {w : Ω → ℝ | ∀ (c : C) (y : ∀ q : {q : Q // F.inc q c}, α q.1),
          ∑ x ∈ Finset.univ.filter (fun x ↦ F.contextProj c x = y), w x =
            (F.law c : Measure _).real {y}} := by
        simpa only [ofPred_forall] using
          isClosed_iInter fun c ↦ isClosed_iInter fun y ↦
            isClosed_eq (continuous_finsetSum _ fun x _ ↦ continuous_apply x) continuous_const
      exact h1.inter (h2.inter h3)
    exact hbox.of_isClosed_subset hK_closed hK_sub
  have hK_of_coupling : ∀ π : F.FamilyCoupling, (fun x : Ω ↦ (π.1 : Measure Ω).real {x}) ∈ K := by
    intro π
    refine ⟨fun x ↦ measureReal_nonneg, ?_, fun c y ↦ ?_⟩
    · have huniv := measureReal_eq_sum_singleton (π.1 : Measure Ω) Set.univ
      simp only [probReal_univ, Set.mem_univ, Finset.filter_true] at huniv
      exact huniv.symm
    · have hpre := measureReal_eq_sum_singleton (π.1 : Measure Ω) (F.contextProj c ⁻¹' {y})
      simp only [Set.mem_preimage, Set.mem_singleton_iff] at hpre
      rw [← hpre, measureReal_def, measureReal_def,
        ← Measure.map_apply (F.measurable_contextProj c) (.singleton y), π.2 c]
  have hK_nonempty : K.Nonempty := ⟨_, hK_of_coupling F.indepCoupling⟩
  let obj : (Ω → ℝ) → ℝ := fun w ↦
    ∑ i : ι, ∑ x ∈ Finset.univ.filter (fun x : Ω ↦
      x ⟨((e i).content, (e i).fstContext), (e i).fstInc⟩ ≠
      x ⟨((e i).content, (e i).sndContext), (e i).sndInc⟩), w x
  have hobj_cont : Continuous obj :=
    continuous_finsetSum _ fun _ _ ↦ continuous_finsetSum _ fun x _ ↦ continuous_apply x
  have hobj_coupling : ∀ π : F.FamilyCoupling,
      obj (fun x : Ω ↦ (π.1 : Measure Ω).real {x}) = F.totalPairDisagreement e π := by
    intro π
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    let S : Set Ω := {x : Ω | x ⟨((e i).content, (e i).fstContext), (e i).fstInc⟩ ≠
        x ⟨((e i).content, (e i).sndContext), (e i).sndInc⟩}
    have hm : (π.1 : Measure Ω).real S =
        ∑ x ∈ Finset.univ.filter (· ∈ S), (π.1 : Measure Ω).real {x} :=
      measureReal_eq_sum_singleton (π.1 : Measure Ω) S
    change (∑ x ∈ Finset.univ.filter (· ∈ S), (π.1 : Measure Ω).real {x}) =
      (π.1 : Measure Ω).real S
    exact hm.symm
  obtain ⟨w₀, hw₀K, hw₀min⟩ := hK_compact.exists_isMinOn hK_nonempty hobj_cont.continuousOn
  let μ₀ : ProbabilityMeasure Ω := probMeasureOfWeight w₀ hw₀K.1 hw₀K.2.1
  have hμ₀_coup : F.IsFamilyCoupling μ₀ := by
    intro c
    refine Measure.ext_of_singleton fun y ↦ ?_
    have hLHS : ((μ₀ : Measure Ω).map (F.contextProj c)) {y} =
        ENNReal.ofReal ((μ₀ : Measure Ω).real (F.contextProj c ⁻¹' {y})) := by
      rw [Measure.map_apply (F.measurable_contextProj c) (.singleton y), ofReal_measureReal]
    have hRHS : (F.law c : Measure _) {y} = ENNReal.ofReal ((F.law c : Measure _).real {y}) :=
      (ofReal_measureReal (μ := (F.law c : Measure _)) (s := {y})).symm
    rw [hLHS, hRHS]
    congr 1
    rw [probMeasureOfWeight_real_apply w₀ hw₀K.1 hw₀K.2.1 (F.contextProj c ⁻¹' {y})]
    simpa only [Set.mem_preimage, Set.mem_singleton_iff] using hw₀K.2.2 c y
  let π₀ : F.FamilyCoupling := ⟨μ₀, hμ₀_coup⟩
  have hw₀_eq : (fun x : Ω ↦ (π₀.1 : Measure Ω).real {x}) = w₀ := by
    ext x
    have h := probMeasureOfWeight_real_apply w₀ hw₀K.1 hw₀K.2.1 ({x} : Set Ω)
    simpa only [Set.mem_singleton_iff, Finset.filter_eq', Finset.mem_univ, ↓reduceIte,
      Finset.sum_singleton] using h
  have hleast : IsLeast (range (F.totalPairDisagreement e)) (F.totalPairDisagreement e π₀) := by
    refine ⟨⟨π₀, rfl⟩, ?_⟩
    rintro _ ⟨π, rfl⟩
    rw [← hobj_coupling π₀, ← hobj_coupling π, hw₀_eq]
    exact hw₀min (hK_of_coupling π)
  refine ⟨π₀, ?_, hleast⟩
  exact le_antisymm (le_ciInf fun π ↦ hleast.2 ⟨π, rfl⟩) (F.minTotalDisagreement_le e π₀)

/-- When `Q`, `C`, and all discrete outcome spaces `α q` are finite and `e` covers every pair of
distinct contexts measuring the same content, `F` is noncontextual if and only if its contextuality
degree vanishes. -/
theorem isNoncontextual_iff_contextualityDegree_eq_zero (F : ContentContextFamily Q C α)
    {ι : Type*} [Fintype ι] (e : ι → ContentPair F)
    (hcov : ∀ q c₁ c₂, F.inc q c₁ → F.inc q c₂ → c₁ ≠ c₂ →
      ∃ i : ι, (e i).content = q ∧ (e i).fstContext = c₁ ∧ (e i).sndContext = c₂) :
    F.IsNoncontextual ↔ F.contextualityDegree e = 0 := by
  refine ⟨F.contextualityDegree_eq_zero_of_isNoncontextual e, fun hzero ↦ ?_⟩
  obtain ⟨π₀, hπ₀, _⟩ := F.exists_minimizer_totalPairDisagreement e
  have heq : F.totalPairDisagreement e π₀ = F.sumIsolatedDist e := by
    rw [hπ₀]
    linarith [F.contextualityDegree_def e]
  have hall := (F.totalPairDisagreement_eq_sumIsolatedDist_iff e π₀).mp heq
  refine ⟨π₀, fun q c₁ c₂ h₁ h₂ ↦ ?_⟩
  by_cases hc : c₁ = c₂
  · subst hc
    rw [F.pairDisagreement_self π₀ q c₁ h₁, couplingDist_self]
  · obtain ⟨i, hq, hc₁, hc₂⟩ := hcov q c₁ c₂ h₁ h₂ hc
    have hi := hall i
    cases hpair : e i with
    | mk q' c₁' c₂' h₁' h₂' =>
      rw [hpair] at hq hc₁ hc₂ hi
      dsimp only at hq hc₁ hc₂ hi
      subst hq hc₁ hc₂
      exact hi

/-- When `Q`, `C`, and all discrete outcome spaces `α q` are finite and `e` covers every pair of
distinct contexts measuring the same content, `F` is contextual if and only if its contextuality
degree is strictly positive. -/
theorem isContextual_iff_contextualityDegree_pos (F : ContentContextFamily Q C α)
    {ι : Type*} [Fintype ι] (e : ι → ContentPair F)
    (hcov : ∀ q c₁ c₂, F.inc q c₁ → F.inc q c₂ → c₁ ≠ c₂ →
      ∃ i : ι, (e i).content = q ∧ (e i).fstContext = c₁ ∧ (e i).sndContext = c₂) :
    F.IsContextual ↔ 0 < F.contextualityDegree e := by
  rw [isContextual_iff, F.isNoncontextual_iff_contextualityDegree_eq_zero e hcov]
  exact ⟨fun hne ↦ lt_of_le_of_ne (F.contextualityDegree_nonneg e) (Ne.symm hne), ne_of_gt⟩

end FiniteAttainment

/-! ### Consistently Connected Characterization via Global Joint Distributions -/

section ConsistentlyConnected

variable {Q C : Type*} {α : Q → Type*} [∀ q, MeasurableSpace (α q)] [∀ q, MeasurableEq (α q)]

/-- For a consistently connected content-context family, a family coupling `π` is pairwise maximal
if and only if every pair of copies of the same content agrees almost surely (i.e. has zero
disagreement probability). -/
theorem isPairwiseMaximalCoupling_iff_of_isConsistentlyConnected
    {F : ContentContextFamily Q C α} (hcc : F.IsConsistentlyConnected) (π : F.FamilyCoupling) :
    F.IsPairwiseMaximalCoupling π ↔
      ∀ q c₁ c₂ (h₁ : F.inc q c₁) (h₂ : F.inc q c₂), F.pairDisagreement π q c₁ c₂ h₁ h₂ = 0 := by
  refine ⟨fun h q c₁ c₂ h₁ h₂ ↦ ?_, fun h q c₁ c₂ h₁ h₂ ↦ ?_⟩
  · rw [h q c₁ c₂ h₁ h₂, hcc q c₁ c₂ h₁ h₂, couplingDist_self]
  · rw [h q c₁ c₂ h₁ h₂, hcc q c₁ c₂ h₁ h₂, couplingDist_self]

/-- **Global joint distribution characterization for consistently connected families**: if `F` is
consistently connected over a countable set of contents `Q` with nonempty outcome spaces `α q`,
then `F` is noncontextual if and only if there exists a single global probability measure `ν` on
`∀ q : Q, α q` whose projection onto every context `c` equals `F.law c`. -/
theorem isNoncontextual_iff_exists_global_joint [Countable Q] [∀ q, Nonempty (α q)]
    {F : ContentContextFamily Q C α} (hcc : F.IsConsistentlyConnected) :
    F.IsNoncontextual ↔
      ∃ ν : ProbabilityMeasure (∀ q : Q, α q),
        ∀ c : C, (ν : Measure _).map (fun (x : ∀ q : Q, α q) (q : {q : Q // F.inc q c}) ↦ x q.1) =
          (F.law c : Measure _) := by
  classical
  constructor
  · rintro ⟨π, hπ⟩
    have hzero := (isPairwiseMaximalCoupling_iff_of_isConsistentlyConnected hcc π).mp hπ
    let f : (∀ p : F.VarIndex, α p.1.1) → (∀ q : Q, α q) := fun x q ↦
      if h : ∃ c : C, F.inc q c then x ⟨(q, h.choose), h.choose_spec⟩ else Classical.arbitrary (α q)
    have hf : Measurable f := by
      refine Measurable.of_eval fun q ↦ ?_
      by_cases h : ∃ c : C, F.inc q c
      · have hfun : (fun x : ∀ p : F.VarIndex, α p.1.1 ↦ f x q) =
            fun x ↦ x ⟨(q, h.choose), h.choose_spec⟩ := by
          ext x
          exact dite_eq_left h
        rw [hfun]
        exact measurable_pi_apply (⟨(q, h.choose), h.choose_spec⟩ : F.VarIndex)
      · have hfun : (fun x : ∀ p : F.VarIndex, α p.1.1 ↦ f x q) =
            fun _ ↦ Classical.arbitrary (α q) := by
          ext x
          exact dite_eq_right h
        rw [hfun]
        exact measurable_const
    refine ⟨π.1.map f, fun c ↦ ?_⟩
    rw [ProbabilityMeasure.toMeasure_map,
      Measure.map_map (Measurable.of_eval fun q ↦ measurable_pi_apply q.1) hf]
    have hae_coord : ∀ q : {q : Q // F.inc q c},
        ∀ᵐ x ∂(π.1 : Measure (∀ p : F.VarIndex, α p.1.1)), f x q.1 = x ⟨(q.1, c), q.2⟩ := by
      intro q
      have hex : ∃ c' : C, F.inc q.1 c' := ⟨c, q.2⟩
      have hdis0 : (π.1 : Measure (∀ p : F.VarIndex, α p.1.1))
          {x | x ⟨(q.1, hex.choose), hex.choose_spec⟩ ≠ x ⟨(q.1, c), q.2⟩} = 0 := by
        have hreal0 := hzero q.1 hex.choose c hex.choose_spec q.2
        rw [pairDisagreement_def, measureReal_def,
          ENNReal.toReal_eq_zero_iff] at hreal0
        exact hreal0.resolve_right (measure_ne_top _ _)
      rw [ae_iff]
      convert hdis0 using 2
      ext x
      simp [f, dite_eq_left hex]
    have hae : ((fun (x : ∀ q : Q, α q) (q : {q : Q // F.inc q c}) ↦ x q.1) ∘ f)
        =ᵐ[(π.1 : Measure (∀ p : F.VarIndex, α p.1.1))] F.contextProj c := by
      filter_upwards [ae_all_iff.mpr hae_coord] with x hx
      ext q
      exact hx q
    rw [Measure.map_congr hae]
    exact π.2 c
  · rintro ⟨ν, hν⟩
    let embed : (∀ q : Q, α q) → (∀ p : F.VarIndex, α p.1.1) := fun x p ↦ x p.1.1
    have hembed : Measurable embed := Measurable.of_eval fun p ↦ measurable_pi_apply p.1.1
    let π : F.FamilyCoupling := ⟨ν.map embed, fun c ↦ by
      rw [ProbabilityMeasure.toMeasure_map,
        Measure.map_map (F.measurable_contextProj c) hembed]
      exact hν c⟩
    refine ⟨π, (isPairwiseMaximalCoupling_iff_of_isConsistentlyConnected hcc π).mpr ?_⟩
    intro q c₁ c₂ h₁ h₂
    rw [pairDisagreement_def, measureReal_def, ProbabilityMeasure.toMeasure_map]
    have hmeas : MeasurableSet
        {x : ∀ p : F.VarIndex, α p.1.1 | x ⟨(q, c₁), h₁⟩ ≠ x ⟨(q, c₂), h₂⟩} := by
      change MeasurableSet
        ((fun x : ∀ p : F.VarIndex, α p.1.1 ↦ (x ⟨(q, c₁), h₁⟩, x ⟨(q, c₂), h₂⟩)) ⁻¹'
          (diagonal (α q))ᶜ)
      exact ((measurable_pi_apply (⟨(q, c₁), h₁⟩ : F.VarIndex)).prodMk
        (measurable_pi_apply (⟨(q, c₂), h₂⟩ : F.VarIndex))) measurableSet_diagonal.compl
    rw [Measure.map_apply hembed hmeas]
    have hempty : embed ⁻¹' {x | x ⟨(q, c₁), h₁⟩ ≠ x ⟨(q, c₂), h₂⟩} = ∅ := by
      ext x
      simp [embed]
    rw [hempty, measure_empty, ENNReal.toReal_zero]

end ConsistentlyConnected

end ContentContextFamily

/-! ### Concrete Sanity Witnesses -/

section SanityWitnesses

/-- Helper constructing a `Bool`-valued content-context family on `Bool` contents and `Bool`
contexts in which every content is measured in every context, with independent Bernoulli marginals
`p (q, c)` in context `c`. -/
private def indepBinaryFamily (p : Bool → Bool → ℝ)
    (hp0 : ∀ q c, 0 ≤ p q c) (hp1 : ∀ q c, p q c ≤ 1) :
    ContentContextFamily Bool Bool (fun _ ↦ Bool) where
  inc _ _ := True
  law c := ProbabilityMeasure.pi fun q ↦ boolProbMeasure (p q.1 c) (hp0 q.1 c) (hp1 q.1 c)

private lemma indepBinaryFamily_marginal (p : Bool → Bool → ℝ)
    (hp0 : ∀ q c, 0 ≤ p q c) (hp1 : ∀ q c, p q c ≤ 1) (q c : Bool)
    (h : (indepBinaryFamily p hp0 hp1).inc q c := trivial) :
    (indepBinaryFamily p hp0 hp1).marginal q c h =
      boolProbMeasure (p q c) (hp0 q c) (hp1 q c) := by
  apply ProbabilityMeasure.toMeasure_injective
  rw [ContentContextFamily.coe_marginal]
  change ((ProbabilityMeasure.pi fun q' : {q' : Bool // True} ↦
      boolProbMeasure (p q'.1 c) (hp0 q'.1 c) (hp1 q'.1 c)).toMeasure).map
        (fun x : {q' : Bool // True} → Bool ↦ x ⟨q, h⟩) =
    (boolProbMeasure (p q c) (hp0 q c) (hp1 q c) : Measure Bool)
  rw [ProbabilityMeasure.toMeasure_pi]
  exact (measurePreserving_eval
    (fun q' : {q' : Bool // True} ↦ (boolProbMeasure (p q'.1 c) (hp0 q'.1 c) (hp1 q'.1 c) :
      Measure Bool)) ⟨q, h⟩).map_eq

private lemma map_restrict_pi_bool (μ : ProbabilityMeasure Bool) :
    ((Measure.pi fun _ : Bool ↦ (μ : Measure Bool)).map
      (fun (x : Bool → Bool) (q : Subtype (fun _ : Bool ↦ True)) ↦ x q.1)) =
    Measure.pi (fun _ : Subtype (fun _ : Bool ↦ True) ↦ (μ : Measure Bool)) := by
  refine (Measure.pi_eq fun s hs ↦ ?_).symm
  rw [Measure.map_apply (Measurable.of_eval fun q ↦ measurable_pi_apply q.1)
      (MeasurableSet.univ_pi hs)]
  have hpre : (fun (x : Bool → Bool) (q : Subtype (fun _ : Bool ↦ True)) ↦ x q.1) ⁻¹'
      Set.pi Set.univ s = Set.pi Set.univ fun b : Bool ↦ s ⟨b, trivial⟩ := by
    ext x
    simp
  rw [hpre, Measure.pi_pi]
  let e : Bool ≃ Subtype (fun _ : Bool ↦ True) := (Equiv.subtypeUnivEquiv (fun _ ↦ trivial)).symm
  exact (e.prod_comp (fun q : Subtype (fun _ : Bool ↦ True) ↦ (μ : Measure Bool) (s q))).symm

/-- Positive witness: there exists a 2-content, 2-context binary content-context family that is
both consistently connected and noncontextual. -/
theorem exists_isConsistentlyConnected_isNoncontextual :
    ∃ F : ContentContextFamily Bool Bool (fun _ ↦ Bool),
      F.IsConsistentlyConnected ∧ F.IsNoncontextual := by
  let p : Bool → Bool → ℝ := fun _ _ ↦ 1 / 2
  have hp0 : ∀ q c, 0 ≤ p q c := fun _ _ ↦ by norm_num [p]
  have hp1 : ∀ q c, p q c ≤ 1 := fun _ _ ↦ by norm_num [p]
  let F := indepBinaryFamily p hp0 hp1
  have hcc : F.IsConsistentlyConnected := fun q c₁ c₂ h₁ h₂ ↦ by
    rw [indepBinaryFamily_marginal p hp0 hp1 q c₁ h₁,
      indepBinaryFamily_marginal p hp0 hp1 q c₂ h₂]
  refine ⟨F, hcc, ?_⟩
  rw [ContentContextFamily.isNoncontextual_iff_exists_global_joint hcc]
  let μ0 : ProbabilityMeasure Bool := boolProbMeasure (1 / 2) (by norm_num) (by norm_num)
  let ν : ProbabilityMeasure (Bool → Bool) := ProbabilityMeasure.pi fun _ : Bool ↦ μ0
  refine ⟨ν, fun c ↦ ?_⟩
  change ((ν : Measure (Bool → Bool)).map
      (fun (x : Bool → Bool) (q : {q : Bool // True}) ↦ x q.1)) =
    (ProbabilityMeasure.pi (fun _ : {q : Bool // True} ↦ μ0)).toMeasure
  rw [ProbabilityMeasure.toMeasure_pi, ProbabilityMeasure.toMeasure_pi]
  exact map_restrict_pi_bool μ0

/-- Positive witness of an inconsistently connected yet noncontextual family: a 2-content,
2-context binary family whose marginals shift between contexts while remaining pairwise maximally
couplable across all content-sharing pairs. -/
theorem exists_not_isConsistentlyConnected_isNoncontextual :
    ∃ F : ContentContextFamily Bool Bool (fun _ ↦ Bool),
      ¬ F.IsConsistentlyConnected ∧ F.IsNoncontextual := by
  let p : Bool → Bool → ℝ := fun _ c ↦ if c then 1 / 2 else 1 / 4
  have hp0 : ∀ q c, 0 ≤ p q c := fun _ c ↦ by cases c <;> norm_num [p]
  have hp1 : ∀ q c, p q c ≤ 1 := fun _ c ↦ by cases c <;> norm_num [p]
  let F := indepBinaryFamily p hp0 hp1
  have hnotcc : ¬ F.IsConsistentlyConnected := by
    intro hcc
    have heq := congrArg (fun μ : ProbabilityMeasure Bool ↦ (μ : Measure Bool).real {true})
      (hcc true true false trivial trivial)
    rw [indepBinaryFamily_marginal p hp0 hp1 true true trivial,
      indepBinaryFamily_marginal p hp0 hp1 true false trivial,
      boolProbMeasure_real_true, boolProbMeasure_real_true] at heq
    norm_num [p] at heq
  refine ⟨F, hnotcc, ?_⟩
  let μT : ProbabilityMeasure Bool := boolProbMeasure (1 / 2) (by norm_num) (by norm_num)
  let μF : ProbabilityMeasure Bool := boolProbMeasure (1 / 4) (by norm_num) (by norm_num)
  let γ : Coupling μT μF := binaryMaxCoupling μT μF
  let ψ : (Bool → Bool × Bool) → (∀ p : F.VarIndex, Bool) :=
    fun z idx ↦ if idx.1.2 then (z idx.1.1).1 else (z idx.1.1).2
  have hψ : Measurable ψ := by
    refine Measurable.of_eval fun idx ↦ ?_
    by_cases hc : idx.1.2
    · have hfun : (fun z : Bool → Bool × Bool ↦ ψ z idx) = fun z ↦ (z idx.1.1).1 := by
        ext z
        simp [ψ, hc]
      rw [hfun]
      exact measurable_fst.comp (measurable_pi_apply idx.1.1)
    · have hfun : (fun z : Bool → Bool × Bool ↦ ψ z idx) = fun z ↦ (z idx.1.1).2 := by
        ext z
        simp [ψ, hc]
      rw [hfun]
      exact measurable_snd.comp (measurable_pi_apply idx.1.1)
  let base : ProbabilityMeasure (Bool → Bool × Bool) := ProbabilityMeasure.pi fun _ : Bool ↦ γ.1
  have hbase_proj : ∀ c : Bool,
      ((base.map ψ : ProbabilityMeasure _) : Measure _).map (F.contextProj c) =
        (F.law c : Measure _) := by
    intro c
    rw [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_pi,
      Measure.map_map (F.measurable_contextProj c) hψ]
    let proj : Bool × Bool → Bool := if c then Prod.fst else Prod.snd
    have hproj_meas : Measurable proj := by cases c <;> [exact measurable_snd; exact measurable_fst]
    let g1 : (Bool → Bool × Bool) → (Bool → Bool) := fun z q ↦ proj (z q)
    let g2 : (Bool → Bool) → (∀ q : {q : Bool // F.inc q c}, Bool) := fun y q ↦ y q.1
    have hcomp : F.contextProj c ∘ ψ = g2 ∘ g1 := by
      ext z q
      cases c <;> simp [F, proj, ψ, g1, g2]
    have hg1 : Measurable g1 :=
      Measurable.of_eval fun q ↦ hproj_meas.comp (measurable_pi_apply q)
    have hg2 : Measurable g2 :=
      Measurable.of_eval fun q ↦ measurable_pi_apply q.1
    rw [hcomp, ← Measure.map_map hg2 hg1,
      Measure.pi_map_pi (fun _ ↦ hproj_meas.aemeasurable)]
    let μc : ProbabilityMeasure Bool := boolProbMeasure (p true c) (hp0 true c) (hp1 true c)
    have hmarg : (γ.1 : Measure (Bool × Bool)).map proj = (μc : Measure Bool) := by
      cases c
      · exact γ.2.snd_eq
      · exact γ.2.fst_eq
    simp_rw [hmarg]
    change ((Measure.pi fun _ : Bool ↦ (μc : Measure Bool)).map
        (fun (x : Bool → Bool) (q : {q : Bool // True}) ↦ x q.1)) =
      (ProbabilityMeasure.pi (fun _ : {q : Bool // True} ↦ μc)).toMeasure
    rw [ProbabilityMeasure.toMeasure_pi]
    exact map_restrict_pi_bool μc
  let π : F.FamilyCoupling := ⟨base.map ψ, hbase_proj⟩
  refine ⟨π, fun q c₁ c₂ h₁ h₂ ↦ ?_⟩
  have hsub : ∀ c₁' c₂' : Bool, (h₁' : F.inc q c₁') → (h₂' : F.inc q c₂') → c₁' ≠ c₂' →
      F.pairDisagreement π q c₁' c₂' h₁' h₂' =
        ((γ.1 : Measure (Bool × Bool)).real (diagonal Bool)ᶜ) := by
    intro c₁' c₂' h₁' h₂' hne
    rw [ContentContextFamily.pairDisagreement_def, measureReal_def, measureReal_def]
    congr 1
    rw [show (π.1 : Measure _) = (base : Measure _).map ψ from rfl,
      Measure.map_apply hψ]
    · have hpre : ψ ⁻¹' {x | x ⟨(q, c₁'), h₁'⟩ ≠ x ⟨(q, c₂'), h₂'⟩} =
          Function.eval q ⁻¹' (diagonal Bool)ᶜ := by
        ext z
        cases c₁' <;> cases c₂' <;> simp_all [ψ, ne_comm]
      rw [hpre, ← Measure.map_apply (measurable_pi_apply q) measurableSet_diagonal.compl,
        ProbabilityMeasure.toMeasure_pi,
        (measurePreserving_eval (fun _ : Bool ↦ (γ.1 : Measure (Bool × Bool))) q).map_eq]
    · change MeasurableSet
        ((fun x : ∀ p : F.VarIndex, Bool ↦ (x ⟨(q, c₁'), h₁'⟩, x ⟨(q, c₂'), h₂'⟩)) ⁻¹'
          (diagonal Bool)ᶜ)
      exact ((measurable_pi_apply (⟨(q, c₁'), h₁'⟩ : F.VarIndex)).prodMk
        (measurable_pi_apply (⟨(q, c₂'), h₂'⟩ : F.VarIndex))) measurableSet_diagonal.compl
  cases c₁ <;> cases c₂
  · rw [F.pairDisagreement_self π q false h₁, couplingDist_self]
  · rw [hsub false true h₁ h₂ Bool.false_ne_true, binaryMaxCoupling_real_compl_diagonal,
      indepBinaryFamily_marginal, indepBinaryFamily_marginal, couplingDist_symm]
    rfl
  · rw [hsub true false h₁ h₂ (by decide), binaryMaxCoupling_real_compl_diagonal,
      indepBinaryFamily_marginal, indepBinaryFamily_marginal]
    rfl
  · rw [F.pairDisagreement_self π q true h₁, couplingDist_self]

end SanityWitnesses

end ProbabilityTheory
