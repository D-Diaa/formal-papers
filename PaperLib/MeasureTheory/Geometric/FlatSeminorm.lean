module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.EMetricSpace.Weak

import Mathlib.MeasureTheory.Integral.IntegrableOn

/-!
# Preiss Localized Flat Seminorms and Affine Blow-Up Semigroups

This module develops David Preiss's localized flat seminorms, flat masses, local flat convergence,
radial Lipschitz test functions (`MeasureTheory.IsPreissTestFun`, `MeasureTheory.radialTent`,
`MeasureTheory.preissCutoff`), two-radius Portmanteau bounds, exact radial tent attainment on
nontrivial normed spaces, and affine blow-up pushforward semigroups (`MeasureTheory.affineBlowUp`,
`MeasureTheory.blowUpMeasure`) with flat seminorm and flat mass scaling laws.

## Main declarations

- `MeasureTheory.IsPreissTestFun`, `MeasureTheory.radialTent`, `MeasureTheory.preissCutoff`,
  `MeasureTheory.preissFlatSeminorm`, `MeasureTheory.preissFlatMass`,
  `MeasureTheory.preissBallFlatSeminorm`, `MeasureTheory.preissBallFlatMass`,
  `MeasureTheory.TendstoLocalFlat`, `MeasureTheory.affineBlowUp`, `MeasureTheory.blowUpMeasure`.

## Source correspondence

- Subsection (`\label{subsec:preiss-tangent-measures}`):
  - Definition (`\label{def:preiss-flat-seminorm-and-blowup}`), items (1)–(4):
    `MeasureTheory.IsPreissTestFun`, `MeasureTheory.radialTent`, `MeasureTheory.preissCutoff`,
    `MeasureTheory.preissFlatSeminorm`, `MeasureTheory.preissFlatMass`,
    `MeasureTheory.preissBallFlatSeminorm`, `MeasureTheory.preissBallFlatMass`,
    `MeasureTheory.TendstoLocalFlat`, `MeasureTheory.affineBlowUp`, `MeasureTheory.blowUpMeasure`,
    `MeasureTheory.preissFlatSeminorm_eq_iSup_ofReal_abs_integral_sub`,
    `MeasureTheory.preissFlatSeminorm_eq_iSup_ofReal_abs_integral_sub_of_subset_closedBall`
  - Lemma (`\label{lem:preiss-tent-attainment-and-portmanteau}`):
    `MeasureTheory.preissFlatSeminorm_comm`, `MeasureTheory.preissFlatSeminorm_self`,
    `MeasureTheory.preissFlatSeminorm_smul`, `MeasureTheory.preissFlatSeminorm_triangle`,
    `MeasureTheory.preissFlatSeminorm_mono`,
    `MeasureTheory.ofReal_sub_mul_measure_closedBall_le_add_preissFlatSeminorm`,
    `MeasureTheory.sub_mul_measureReal_closedBall_le_add_toReal_preissFlatSeminorm`,
    `MeasureTheory.IsPreissTestFun.le_radialTent`,
    `MeasureTheory.preissFlatMass_closedBall_eq_lintegral`,
    `MeasureTheory.preissFlatMass_closedBall_eq_ofReal_integral`,
    `MeasureTheory.ofReal_div_two_mul_measure_closedBall_le_preissFlatMass`,
    `MeasureTheory.preissFlatMass_closedBall_le_ofReal_mul_measure`,
    `MeasureTheory.edist_preissBallFlatMass_le`,
    `MeasureTheory.abs_toReal_preissBallFlatMass_sub_le`
  - Lemma (`\label{lem:preiss-blowup-semigroup-and-scaling}`):
    `MeasureTheory.affineBlowUp_zero_one`, `MeasureTheory.affineBlowUp_comp`,
    `MeasureTheory.blowUpMeasure_zero_one`, `MeasureTheory.blowUpMeasure_smul`,
    `MeasureTheory.blowUpMeasure_blowUpMeasure`, `MeasureTheory.blowUpMeasure_zero_blowUpMeasure`,
    `MeasureTheory.blowUpMeasure_closedBall`, `MeasureTheory.isLocallyFiniteMeasure_blowUpMeasure`,
    `MeasureTheory.preissFlatSeminorm_closedBall_mul`, `MeasureTheory.preissFlatMass_closedBall_mul`
-/

@[expose] public section

open Filter Function Set
open scoped ENNReal NNReal Topology

namespace MeasureTheory

section PseudoMetricTestFunctions

variable {E : Type*} [PseudoMetricSpace E]

/-- A function $f : E \to \mathbb{R}$ is an admissible Preiss $1$-Lipschitz test function on
$B \subseteq E$ if it is non-negative, $1$-Lipschitz, and supported inside $B$. -/
def IsPreissTestFun (B : Set E) (f : E → ℝ) : Prop :=
  (∀ x, 0 ≤ f x) ∧ LipschitzWith 1 f ∧ support f ⊆ B

/-- Definitional unfolding of `MeasureTheory.IsPreissTestFun`. -/
lemma isPreissTestFun_def (B : Set E) (f : E → ℝ) :
    IsPreissTestFun B f = ((∀ x, 0 ≤ f x) ∧ LipschitzWith 1 f ∧ support f ⊆ B) := rfl

/-- Characterization of `MeasureTheory.IsPreissTestFun` by nonnegativity, $1$-Lipschitzness, and
support containment in $B$. -/
@[simp, grind =] lemma isPreissTestFun_iff {B : Set E} {f : E → ℝ} :
    IsPreissTestFun B f ↔ (∀ x, 0 ≤ f x) ∧ LipschitzWith 1 f ∧ support f ⊆ B := Iff.rfl

/-- An admissible Preiss test function on $B$ vanishes at every point outside $B$. -/
lemma IsPreissTestFun.apply_eq_zero_of_notMem {B : Set E} {f : E → ℝ}
    (hf : IsPreissTestFun B f) {x : E} (hx : x ∉ B) : f x = 0 :=
  notMem_support.mp fun hxs ↦ hx (hf.2.2 hxs)

/-- The zero function is an admissible Preiss test function on any subset $B \subseteq E$. -/
lemma IsPreissTestFun.zero (B : Set E) : IsPreissTestFun B 0 :=
  ⟨fun _ ↦ le_rfl, (LipschitzWith.const 0).weaken zero_le_one, by simp⟩

/-- Set monotonicity of `MeasureTheory.IsPreissTestFun`: enlarging $B_1 \subseteq B_2$ preserves
admissibility. -/
lemma IsPreissTestFun.mono {B₁ B₂ : Set E} {f : E → ℝ} (hf : IsPreissTestFun B₁ f)
    (hB : B₁ ⊆ B₂) : IsPreissTestFun B₂ f := ⟨hf.1, hf.2.1, hf.2.2.trans hB⟩

/-- Every admissible Preiss test function is continuous. -/
lemma IsPreissTestFun.continuous {B : Set E} {f : E → ℝ} (hf : IsPreissTestFun B f) :
    Continuous f := hf.2.1.continuous

/-- The only admissible Preiss test function supported on the empty set is the zero function. -/
lemma isPreissTestFun_empty_iff {f : E → ℝ} : IsPreissTestFun (∅ : Set E) f ↔ f = 0 :=
  ⟨fun hf ↦ funext fun x ↦ hf.apply_eq_zero_of_notMem (notMem_empty x), fun h ↦ h ▸ .zero ∅⟩

/-- Preiss's radial tent function $\tau_{x, r}(z) = \max(0, r - d(z, x))$. -/
noncomputable def radialTent (x : E) (r : ℝ) (z : E) : ℝ := max 0 (r - dist z x)

/-- Definitional unfolding of `MeasureTheory.radialTent` as a function. -/
lemma radialTent_def (x : E) (r : ℝ) : radialTent x r = fun z ↦ max 0 (r - dist z x) := rfl

/-- Pointwise evaluation of `MeasureTheory.radialTent`. -/
@[simp, grind =]
lemma radialTent_apply (x : E) (r : ℝ) (z : E) : radialTent x r z = max 0 (r - dist z x) := rfl

/-- Nonnegativity of `MeasureTheory.radialTent`: $0 \le \tau_{x, r}(z)$. -/
lemma radialTent_nonneg (x : E) (r : ℝ) (z : E) : 0 ≤ radialTent x r z := le_max_left 0 _

/-- Pointwise upper bound $\tau_{x, r}(z) \le r$ for $r \ge 0$. -/
lemma radialTent_le (x : E) {r : ℝ} (hr : 0 ≤ r) (z : E) : radialTent x r z ≤ r :=
  max_le hr (sub_le_self r dist_nonneg)

/-- Evaluation of `MeasureTheory.radialTent` at its center: $\tau_{x, r}(x) = r$ for $r \ge 0$. -/
lemma radialTent_self (x : E) {r : ℝ} (hr : 0 ≤ r) : radialTent x r x = r := by simp [hr]

/-- Vanishing of `MeasureTheory.radialTent` outside the closed ball $\overline{B}(x, r)$. -/
lemma radialTent_eq_zero_of_notMem_closedBall {x z : E} {r : ℝ}
    (hz : z ∉ Metric.closedBall x r) : radialTent x r z = 0 :=
  max_eq_left (sub_nonpos.mpr (not_le.mp (Metric.mem_closedBall.not.mp hz)).le)

/-- `MeasureTheory.radialTent` is $1$-Lipschitz. -/
lemma lipschitzWith_radialTent (x : E) (r : ℝ) : LipschitzWith 1 (radialTent x r) := by
  refine LipschitzWith.of_dist_le_mul fun z₁ z₂ ↦ ?_
  rw [NNReal.coe_one, one_mul, Real.dist_eq, radialTent_apply, radialTent_apply]
  refine (abs_max_sub_max_le_max 0 (r - dist z₁ x) 0 (r - dist z₂ x)).trans (max_le (by simp) ?_)
  simpa [sub_sub_sub_cancel_left, abs_sub_comm] using abs_dist_sub_le z₁ z₂ x

/-- The support of `MeasureTheory.radialTent` is contained in $\overline{B}(x, r)$. -/
lemma support_radialTent_subset_closedBall (x : E) (r : ℝ) :
    support (radialTent x r) ⊆ Metric.closedBall x r := fun _ hz ↦
  by_contra fun hzr ↦ hz (radialTent_eq_zero_of_notMem_closedBall hzr)

/-- `MeasureTheory.radialTent` is an admissible Preiss test function on $\overline{B}(x, r)$. -/
lemma isPreissTestFun_radialTent (x : E) (r : ℝ) :
    IsPreissTestFun (Metric.closedBall x r) (radialTent x r) :=
  ⟨radialTent_nonneg x r, lipschitzWith_radialTent x r, support_radialTent_subset_closedBall x r⟩

/-- Preiss's two-radius radial Lipschitz cutoff
$\eta_{y, a, b}(z) = \max(0, \min(b - a, b - d(z, y)))$. -/
noncomputable def preissCutoff (y : E) (a b : ℝ) (z : E) : ℝ :=
  max 0 (min (b - a) (b - dist z y))

/-- Definitional unfolding of `MeasureTheory.preissCutoff` as a function. -/
lemma preissCutoff_def (y : E) (a b : ℝ) :
    preissCutoff y a b = fun z ↦ max 0 (min (b - a) (b - dist z y)) := rfl

/-- Pointwise evaluation of `MeasureTheory.preissCutoff`. -/
@[simp, grind =] lemma preissCutoff_apply (y : E) (a b : ℝ) (z : E) :
    preissCutoff y a b z = max 0 (min (b - a) (b - dist z y)) := rfl

/-- Nonnegativity of `MeasureTheory.preissCutoff`: $0 \le \eta_{y, a, b}(z)$. -/
lemma preissCutoff_nonneg (y : E) (a b : ℝ) (z : E) : 0 ≤ preissCutoff y a b z := le_max_left 0 _

/-- Pointwise upper bound $\eta_{y, a, b}(z) \le b - a$ for $a \le b$. -/
lemma preissCutoff_le (y : E) {a b : ℝ} (hab : a ≤ b) (z : E) :
    preissCutoff y a b z ≤ b - a := max_le (sub_nonneg.mpr hab) (min_le_left _ _)

/-- On the inner closed ball $\overline{B}(y, a)$ ($a \le b$), $\eta_{y, a, b}(z) = b - a$. -/
lemma preissCutoff_eq_sub_of_mem_closedBall {y z : E} {a b : ℝ} (hab : a ≤ b)
    (hz : z ∈ Metric.closedBall y a) : preissCutoff y a b z = b - a := by
  rw [Metric.mem_closedBall] at hz
  rw [preissCutoff_apply, min_eq_left (sub_le_sub_left hz b), max_eq_right (sub_nonneg.mpr hab)]

/-- Vanishing of `MeasureTheory.preissCutoff` outside the outer closed ball $\overline{B}(y, b)$. -/
lemma preissCutoff_eq_zero_of_notMem_closedBall {y z : E} {a b : ℝ}
    (hz : z ∉ Metric.closedBall y b) : preissCutoff y a b z = 0 :=
  max_eq_left ((min_le_right _ _).trans
    (sub_nonpos.mpr (not_le.mp (Metric.mem_closedBall.not.mp hz)).le))

/-- `MeasureTheory.preissCutoff` is $1$-Lipschitz. -/
lemma lipschitzWith_preissCutoff (y : E) (a b : ℝ) : LipschitzWith 1 (preissCutoff y a b) := by
  refine LipschitzWith.of_dist_le_mul fun z₁ z₂ ↦ ?_
  rw [NNReal.coe_one, one_mul, Real.dist_eq, preissCutoff_apply, preissCutoff_apply]
  refine (abs_max_sub_max_le_max 0 _ 0 _).trans (max_le (by simp) ?_)
  refine (abs_min_sub_min_le_max (b - a) (b - dist z₁ y) (b - a) (b - dist z₂ y)).trans
    (max_le (by simp) ?_)
  simpa [sub_sub_sub_cancel_left, abs_sub_comm] using abs_dist_sub_le z₁ z₂ y

/-- The support of `MeasureTheory.preissCutoff` is contained in $\overline{B}(y, b)$. -/
lemma support_preissCutoff_subset_closedBall (y : E) (a b : ℝ) :
    support (preissCutoff y a b) ⊆ Metric.closedBall y b := fun _ hz ↦
  by_contra fun hzb ↦ hz (preissCutoff_eq_zero_of_notMem_closedBall hzb)

/-- `MeasureTheory.preissCutoff` is an admissible Preiss test function on $\overline{B}(y, b)$. -/
lemma isPreissTestFun_preissCutoff (y : E) (a b : ℝ) :
    IsPreissTestFun (Metric.closedBall y b) (preissCutoff y a b) :=
  ⟨preissCutoff_nonneg y a b, lipschitzWith_preissCutoff y a b,
    support_preissCutoff_subset_closedBall y a b⟩

end PseudoMetricTestFunctions

/-- Non-vacuity and non-tautology witness on $\mathbb{R}$ for `MeasureTheory.IsPreissTestFun`. -/
theorem exists_isPreissTestFun_and_not_real :
    (∃ f : ℝ → ℝ, f ≠ 0 ∧ IsPreissTestFun (Metric.closedBall (0 : ℝ) 1) f) ∧
      ∃ g : ℝ → ℝ, ¬ IsPreissTestFun (Metric.closedBall (0 : ℝ) 1) g := by
  refine ⟨⟨radialTent 0 1, fun h ↦ by simpa using congr_fun h 0, isPreissTestFun_radialTent 0 1⟩,
    ⟨fun _ ↦ 1, fun hg ↦ ?_⟩⟩
  have h2 := hg.apply_eq_zero_of_notMem (x := 2) (by norm_num [Metric.mem_closedBall])
  norm_num at h2

section PseudoMetricFlatSeminorm

variable {E : Type*} [PseudoMetricSpace E] [MeasurableSpace E]

/-- Preiss's localized flat seminorm $F_B(\mu, \sigma) \in [0, \infty]$ of two measures
$\mu, \sigma$ on $B \subseteq E$, formulated with extended Lebesgue integrals. -/
noncomputable def preissFlatSeminorm (B : Set E) (μ σ : Measure E) : ℝ≥0∞ :=
  ⨆ (f : E → ℝ) (_ : IsPreissTestFun B f),
    edist (∫⁻ x, ENNReal.ofReal (f x) ∂μ) (∫⁻ x, ENNReal.ofReal (f x) ∂σ)

/-- Definitional unfolding of `MeasureTheory.preissFlatSeminorm`. -/
lemma preissFlatSeminorm_def (B : Set E) (μ σ : Measure E) :
    preissFlatSeminorm B μ σ = ⨆ (f : E → ℝ) (_ : IsPreissTestFun B f),
      edist (∫⁻ x, ENNReal.ofReal (f x) ∂μ) (∫⁻ x, ENNReal.ofReal (f x) ∂σ) := rfl

/-- Any admissible Preiss test function on $B$ gives a lower bound on
`MeasureTheory.preissFlatSeminorm`. -/
lemma edist_lintegral_le_preissFlatSeminorm {B : Set E} {f : E → ℝ} (hf : IsPreissTestFun B f)
    (μ σ : Measure E) :
    edist (∫⁻ x, ENNReal.ofReal (f x) ∂μ) (∫⁻ x, ENNReal.ofReal (f x) ∂σ) ≤
      preissFlatSeminorm B μ σ := le_iSup₂_of_le f hf le_rfl

/-- Preiss's localized flat mass $F_B(\mu) := F_B(\mu, 0) \in [0, \infty]$. -/
noncomputable def preissFlatMass (B : Set E) (μ : Measure E) : ℝ≥0∞ := preissFlatSeminorm B μ 0

/-- Definitional unfolding of `MeasureTheory.preissFlatMass`. -/
lemma preissFlatMass_def (B : Set E) (μ : Measure E) :
    preissFlatMass B μ = preissFlatSeminorm B μ 0 := rfl

/-- Supremum characterization of `MeasureTheory.preissFlatMass` via Lebesgue integrals of admissible
test functions on $B$. -/
lemma preissFlatMass_eq_iSup_lintegral (B : Set E) (μ : Measure E) :
    preissFlatMass B μ =
      ⨆ (f : E → ℝ) (_ : IsPreissTestFun B f), ∫⁻ x, ENNReal.ofReal (f x) ∂μ := by
  simp [preissFlatMass_def, preissFlatSeminorm_def]

/-- Symmetry of Preiss's localized flat seminorm: $F_B(\mu, \sigma) = F_B(\sigma, \mu)$. -/
theorem preissFlatSeminorm_comm (B : Set E) (μ σ : Measure E) :
    preissFlatSeminorm B μ σ = preissFlatSeminorm B σ μ := by
  simp_rw [preissFlatSeminorm_def, edist_comm]

/-- Self-vanishing of Preiss's localized flat seminorm: $F_B(\mu, \mu) = 0$. -/
@[simp, grind =]
theorem preissFlatSeminorm_self (B : Set E) (μ : Measure E) : preissFlatSeminorm B μ μ = 0 := by
  simp [preissFlatSeminorm_def]

/-- The localized flat mass of the zero measure is $0$. -/
@[simp, grind =] lemma preissFlatMass_zero (B : Set E) : preissFlatMass B (0 : Measure E) = 0 :=
  preissFlatSeminorm_self B 0

/-- On the empty set, Preiss's localized flat seminorm vanishes identically. -/
@[simp, grind =]
lemma preissFlatSeminorm_empty (μ σ : Measure E) : preissFlatSeminorm ∅ μ σ = 0 := by
  simp +contextual [preissFlatSeminorm_def]

/-- On the empty set, Preiss's localized flat mass vanishes identically. -/
@[simp, grind =]
lemma preissFlatMass_empty (μ : Measure E) : preissFlatMass ∅ μ = 0 := preissFlatSeminorm_empty μ 0

/-- Positive scalar homogeneity $F_B(c\mu, c\sigma) = c\,F_B(\mu, \sigma)$ for $c \ge 0$. -/
theorem preissFlatSeminorm_smul (B : Set E) (c : ℝ≥0) (μ σ : Measure E) :
    preissFlatSeminorm B (c • μ) (c • σ) = (c : ℝ≥0∞) * preissFlatSeminorm B μ σ := by
  simp_rw [preissFlatSeminorm_def, lintegral_smul_measure, ENNReal.smul_def, smul_eq_mul,
    ENNReal.edist_mul_left _ _ ENNReal.coe_ne_top, ENNReal.mul_iSup]

/-- Positive scalar homogeneity of localized flat mass: $F_B(c\mu) = c\,F_B(\mu)$. -/
@[simp, grind =] lemma preissFlatMass_smul (B : Set E) (c : ℝ≥0) (μ : Measure E) :
    preissFlatMass B (c • μ) = (c : ℝ≥0∞) * preissFlatMass B μ := by
  simpa [preissFlatMass_def] using preissFlatSeminorm_smul B c μ 0

/-- Flat seminorm between two nonnegative scalar multiples of a finite-flat-mass measure:
$F_B(a\sigma, b\sigma) = \mathrm{edist}(a, b)\,F_B(\sigma)$. -/
lemma preissFlatSeminorm_smul_same {B : Set E} (a b : ℝ≥0) {σ : Measure E}
    (hσ : preissFlatMass B σ ≠ ⊤) :
    preissFlatSeminorm B (a • σ) (b • σ) = edist (a : ℝ≥0∞) (b : ℝ≥0∞) * preissFlatMass B σ := by
  rw [preissFlatSeminorm_def, preissFlatMass_eq_iSup_lintegral]; simp_rw [ENNReal.mul_iSup]
  refine iSup_congr fun f ↦ iSup_congr fun hf ↦ ?_
  have hI : (∫⁻ x, ENNReal.ofReal (f x) ∂σ) ≠ ⊤ :=
    ne_top_of_le_ne_top hσ (preissFlatMass_eq_iSup_lintegral B σ ▸ le_iSup₂_of_le f hf le_rfl)
  simp_rw [lintegral_smul_measure, ENNReal.smul_def, smul_eq_mul, ENNReal.edist_mul_right _ _ hI]

/-- Triangle inequality for Preiss's localized flat seminorm in $[0, \infty]$. -/
theorem preissFlatSeminorm_triangle (B : Set E) (μ ν σ : Measure E) :
    preissFlatSeminorm B μ σ ≤ preissFlatSeminorm B μ ν + preissFlatSeminorm B ν σ :=
  iSup₂_le fun f hf ↦ (edist_triangle _ (∫⁻ x, ENNReal.ofReal (f x) ∂ν) _).trans
    (add_le_add (le_iSup₂_of_le f hf le_rfl) (le_iSup₂_of_le f hf le_rfl))

/-- Left congruence for `MeasureTheory.preissFlatSeminorm`: if $F_B(\mu_1, \mu_2) = 0$, then
$F_B(\mu_1, \nu) = F_B(\mu_2, \nu)$ for every measure $\nu$. -/
lemma preissFlatSeminorm_congr_left {B : Set E} {μ₁ μ₂ : Measure E}
    (h : preissFlatSeminorm B μ₁ μ₂ = 0) (ν : Measure E) :
    preissFlatSeminorm B μ₁ ν = preissFlatSeminorm B μ₂ ν := by
  refine le_antisymm (by simpa [h] using preissFlatSeminorm_triangle B μ₁ μ₂ ν) ?_
  have h' : preissFlatSeminorm B μ₂ μ₁ = 0 := by rwa [preissFlatSeminorm_comm]
  simpa [h'] using preissFlatSeminorm_triangle B μ₂ μ₁ ν

/-- Set monotonicity of Preiss's localized flat seminorm. -/
theorem preissFlatSeminorm_mono {B₁ B₂ : Set E} (hB : B₁ ⊆ B₂) (μ σ : Measure E) :
    preissFlatSeminorm B₁ μ σ ≤ preissFlatSeminorm B₂ μ σ :=
  iSup₂_le fun f hf ↦ le_iSup₂_of_le f (hf.mono hB) le_rfl

/-- Reverse triangle inequality for Preiss's localized flat mass in $[0, \infty]$. -/
theorem edist_preissFlatMass_le (B : Set E) (μ σ : Measure E) :
    edist (preissFlatMass B μ) (preissFlatMass B σ) ≤ preissFlatSeminorm B μ σ :=
  (ENNReal.edist_le_iff_le_add_left _ _ _).mpr
    ⟨preissFlatSeminorm_triangle B μ σ 0,
      preissFlatSeminorm_comm B μ σ ▸ preissFlatSeminorm_triangle B σ μ 0⟩

private lemma edist_ofReal_eq_ofReal_abs_sub {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    edist (ENNReal.ofReal a) (ENNReal.ofReal b) = ENNReal.ofReal |a - b| := by
  rw [ENNReal.edist_eq_max, ← ENNReal.ofReal_sub a hb, ← ENNReal.ofReal_sub b ha,
    ← ENNReal.ofReal_max, ← neg_sub a b, ← abs_eq_max_neg]

/-- Bochner integral characterization of Preiss's localized flat seminorm when every admissible
test function on $B$ is integrable against both $\mu$ and $\sigma$. -/
theorem preissFlatSeminorm_eq_iSup_ofReal_abs_integral_sub {B : Set E} {μ σ : Measure E}
    (hμ : ∀ f, IsPreissTestFun B f → Integrable f μ)
    (hσ : ∀ f, IsPreissTestFun B f → Integrable f σ) :
    preissFlatSeminorm B μ σ =
      ⨆ (f : E → ℝ) (_ : IsPreissTestFun B f), ENNReal.ofReal |∫ x, f x ∂μ - ∫ x, f x ∂σ| := by
  rw [preissFlatSeminorm_def]; refine iSup_congr fun f ↦ iSup_congr fun hf ↦ ?_
  rw [← ofReal_integral_eq_lintegral_ofReal (hμ f hf) (ae_of_all _ hf.1),
    ← ofReal_integral_eq_lintegral_ofReal (hσ f hf) (ae_of_all _ hf.1),
    edist_ofReal_eq_ofReal_abs_sub (integral_nonneg hf.1) (integral_nonneg hf.1)]

/-- Locality of `MeasureTheory.preissFlatSeminorm`: if $\mu$ and $\sigma$ agree on a superset $U$
of a measurable hull $W \supseteq B$, then $F_B(\mu, \sigma) = 0$. -/
lemma preissFlatSeminorm_eq_zero_of_restrict_eq {B W U : Set E} (hBW : B ⊆ W)
    (hWU : W ⊆ U) (hW : MeasurableSet W) {μ σ : Measure E} (hμσ : μ.restrict U = σ.restrict U) :
    preissFlatSeminorm B μ σ = 0 := by
  have hrest : μ.restrict W = σ.restrict W := by
    ext S hS; have hSW : S ∩ W ⊆ U := inter_subset_right.trans hWU
    rw [Measure.restrict_apply hS, ← inter_eq_self_of_subset_left hSW,
      ← Measure.restrict_apply (hS.inter hW), hμσ, Measure.restrict_apply (hS.inter hW),
      inter_eq_self_of_subset_left hSW, ← Measure.restrict_apply hS]
  rw [preissFlatSeminorm_def]; refine nonpos_iff_eq_zero.mp (iSup₂_le fun f hf ↦ ?_)
  have hsupp : support (fun x ↦ ENNReal.ofReal (f x)) ⊆ W := fun x hx ↦
    hBW (hf.2.2 (mem_support.mpr (not_le.mp (ENNReal.ofReal_eq_zero.not.mp hx)).ne'))
  have heq : (∫⁻ x, ENNReal.ofReal (f x) ∂μ) = ∫⁻ x, ENNReal.ofReal (f x) ∂σ := by
    rw [← setLIntegral_eq_of_support_subset hsupp, hrest, setLIntegral_eq_of_support_subset hsupp]
  simp [heq]

section BorelPortmanteau

variable [BorelSpace E]

/-- Localized flat distance between Dirac point masses is bounded by the metric distance:
$F_B(\delta_x, \delta_y) \le \mathrm{edist}(x, y)$. -/
lemma preissFlatSeminorm_dirac_le (B : Set E) (x y : E) :
    preissFlatSeminorm B (Measure.dirac x) (Measure.dirac y) ≤ edist x y := by
  refine iSup₂_le fun f hf ↦ ?_
  have hm : Measurable fun z ↦ ENNReal.ofReal (f z) := hf.continuous.measurable.ennreal_ofReal
  rw [lintegral_dirac' x hm, lintegral_dirac' y hm,
    edist_ofReal_eq_ofReal_abs_sub (hf.1 x) (hf.1 y), edist_dist]
  exact ENNReal.ofReal_le_ofReal (by simpa [Real.dist_eq] using hf.2.1.dist_le_mul x y)

/-- **Two-radius Portmanteau inequality** in $[0, \infty]$ for $a < b$ and
$\overline{B}(y, b) \subseteq B$. -/
theorem ofReal_sub_mul_measure_closedBall_le_add_preissFlatSeminorm {B : Set E} (y : E)
    {a b : ℝ} (hab : a < b) (hB : Metric.closedBall y b ⊆ B) (μ σ : Measure E) :
    ENNReal.ofReal (b - a) * μ (Metric.closedBall y a) ≤
      ENNReal.ofReal (b - a) * σ (Metric.closedBall y b) + preissFlatSeminorm B μ σ := by
  let η := preissCutoff y a b
  have hη : IsPreissTestFun B η := (isPreissTestFun_preissCutoff y a b).mono hB
  have hlow : ENNReal.ofReal (b - a) * μ (Metric.closedBall y a) ≤
      ∫⁻ z, ENNReal.ofReal (η z) ∂μ := by
    rw [← setLIntegral_const, ← lintegral_indicator Metric.isClosed_closedBall.measurableSet]
    refine lintegral_mono fun z ↦ ?_
    by_cases hz : z ∈ Metric.closedBall y a
    · simp only [hz, indicator_of_mem, η, preissCutoff_eq_sub_of_mem_closedBall hab.le hz, le_rfl]
    · simp [hz]
  have hhigh : (∫⁻ z, ENNReal.ofReal (η z) ∂σ) ≤
      ENNReal.ofReal (b - a) * σ (Metric.closedBall y b) := by
    rw [← setLIntegral_const, ← lintegral_indicator Metric.isClosed_closedBall.measurableSet]
    refine lintegral_mono fun z ↦ ?_
    by_cases hz : z ∈ Metric.closedBall y b
    · simp only [hz, indicator_of_mem]; exact ENNReal.ofReal_le_ofReal (preissCutoff_le y hab.le z)
    · simp only [hz, not_false_eq_true, indicator_of_notMem, η,
        preissCutoff_eq_zero_of_notMem_closedBall hz, ENNReal.ofReal_zero, le_rfl]
  exact hlow.trans ((ENNReal.le_add_edist _ _).trans
    (add_le_add hhigh (le_iSup₂_of_le η hη le_rfl)))

/-- Real-valued **two-radius Portmanteau inequality** when $\sigma(\overline{B}(y, b)) < \infty$
and $F_B(\mu, \sigma) < \infty$. -/
theorem sub_mul_measureReal_closedBall_le_add_toReal_preissFlatSeminorm {B : Set E} (y : E)
    {a b : ℝ} (hab : a < b) (hB : Metric.closedBall y b ⊆ B) {μ σ : Measure E}
    (hσ : σ (Metric.closedBall y b) ≠ ⊤) (hF : preissFlatSeminorm B μ σ ≠ ⊤) :
    (b - a) * μ.real (Metric.closedBall y a) ≤
      (b - a) * σ.real (Metric.closedBall y b) + (preissFlatSeminorm B μ σ).toReal := by
  have hba : 0 ≤ b - a := sub_nonneg.mpr hab.le
  have hσba := ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r := b - a)) hσ
  have htoReal := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hσba, hF⟩)
    (ofReal_sub_mul_measure_closedBall_le_add_preissFlatSeminorm y hab hB μ σ)
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hba, ← Measure.real_def,
    ENNReal.toReal_add hσba hF, ENNReal.toReal_mul, ENNReal.toReal_ofReal hba,
    ← Measure.real_def] at htoReal

end BorelPortmanteau
end PseudoMetricFlatSeminorm

section SeminormedBallFlat

variable {E : Type*} [SeminormedAddCommGroup E] [MeasurableSpace E]

/-- Preiss's origin-centered closed-ball flat seminorm $F_r(\mu, \sigma) :=
F_{\overline{B}(0, r)}(\mu, \sigma)$. -/
noncomputable def preissBallFlatSeminorm (r : ℝ) (μ σ : Measure E) : ℝ≥0∞ :=
  preissFlatSeminorm (Metric.closedBall 0 r) μ σ

/-- Definitional unfolding of `MeasureTheory.preissBallFlatSeminorm`. -/
lemma preissBallFlatSeminorm_def (r : ℝ) (μ σ : Measure E) :
    preissBallFlatSeminorm r μ σ = preissFlatSeminorm (Metric.closedBall 0 r) μ σ := rfl

/-- Preiss's origin-centered closed-ball flat mass $F_r(\mu) := F_{\overline{B}(0, r)}(\mu)$. -/
noncomputable def preissBallFlatMass (r : ℝ) (μ : Measure E) : ℝ≥0∞ :=
  preissFlatMass (Metric.closedBall 0 r) μ

/-- Definitional unfolding of `MeasureTheory.preissBallFlatMass`. -/
lemma preissBallFlatMass_def (r : ℝ) (μ : Measure E) :
    preissBallFlatMass r μ = preissFlatMass (Metric.closedBall 0 r) μ := rfl

/-- Evaluating `MeasureTheory.preissBallFlatSeminorm` against the zero measure recovers
`MeasureTheory.preissBallFlatMass`. -/
@[simp, grind =] lemma preissBallFlatSeminorm_zero_right (r : ℝ) (μ : Measure E) :
    preissBallFlatSeminorm r μ 0 = preissBallFlatMass r μ := rfl

/-- Symmetry of `MeasureTheory.preissBallFlatSeminorm`: $F_r(\mu, \sigma) = F_r(\sigma, \mu)$. -/
lemma preissBallFlatSeminorm_comm (r : ℝ) (μ σ : Measure E) :
    preissBallFlatSeminorm r μ σ = preissBallFlatSeminorm r σ μ := preissFlatSeminorm_comm _ μ σ

/-- Self-vanishing of `MeasureTheory.preissBallFlatSeminorm`: $F_r(\mu, \mu) = 0$. -/
@[simp, grind =] lemma preissBallFlatSeminorm_self (r : ℝ) (μ : Measure E) :
    preissBallFlatSeminorm r μ μ = 0 := preissFlatSeminorm_self _ μ

/-- The origin-centered closed-ball flat mass of the zero measure is $0$. -/
@[simp, grind =] lemma preissBallFlatMass_zero (r : ℝ) : preissBallFlatMass r (0 : Measure E) = 0 :=
  preissFlatMass_zero _

/-- Positive scalar homogeneity of `MeasureTheory.preissBallFlatSeminorm`:
$F_r(c\mu, c\sigma) = c\,F_r(\mu, \sigma)$. -/
@[simp, grind =] lemma preissBallFlatSeminorm_smul (r : ℝ) (c : ℝ≥0) (μ σ : Measure E) :
    preissBallFlatSeminorm r (c • μ) (c • σ) = (c : ℝ≥0∞) * preissBallFlatSeminorm r μ σ :=
  preissFlatSeminorm_smul _ c μ σ

/-- Positive scalar homogeneity of `MeasureTheory.preissBallFlatMass`:
$F_r(c\mu) = c\,F_r(\mu)$. -/
@[simp, grind =] lemma preissBallFlatMass_smul (r : ℝ) (c : ℝ≥0) (μ : Measure E) :
    preissBallFlatMass r (c • μ) = (c : ℝ≥0∞) * preissBallFlatMass r μ :=
  preissFlatMass_smul _ c μ

/-- Triangle inequality for `MeasureTheory.preissBallFlatSeminorm`. -/
lemma preissBallFlatSeminorm_triangle (r : ℝ) (μ ν σ : Measure E) :
    preissBallFlatSeminorm r μ σ ≤
      preissBallFlatSeminorm r μ ν + preissBallFlatSeminorm r ν σ :=
  preissFlatSeminorm_triangle _ μ ν σ

/-- Radius monotonicity of `MeasureTheory.preissBallFlatSeminorm`: $r_1 \le r_2$ implies
$F_{r_1}(\mu, \sigma) \le F_{r_2}(\mu, \sigma)$. -/
lemma preissBallFlatSeminorm_mono {r₁ r₂ : ℝ} (hr : r₁ ≤ r₂) (μ σ : Measure E) :
    preissBallFlatSeminorm r₁ μ σ ≤ preissBallFlatSeminorm r₂ μ σ :=
  preissFlatSeminorm_mono (Metric.closedBall_subset_closedBall hr) μ σ

/-- Reverse triangle inequality for origin-centered closed-ball flat masses. -/
theorem edist_preissBallFlatMass_le (r : ℝ) (μ σ : Measure E) :
    edist (preissBallFlatMass r μ) (preissBallFlatMass r σ) ≤ preissBallFlatSeminorm r μ σ :=
  edist_preissFlatMass_le _ μ σ

/-- Sequential convergence in Preiss's local flat topology: $\mu_i \rightharpoonup \mu$ if
$\lim_{i \to \infty} F_r(\mu_i, \mu) = 0$ in $[0, \infty]$ for every radius $r > 0$. -/
def TendstoLocalFlat (μs : ℕ → Measure E) (μ : Measure E) : Prop :=
  ∀ r : ℝ, 0 < r → Tendsto (fun i ↦ preissBallFlatSeminorm r (μs i) μ) atTop (𝓝 0)

/-- Definitional unfolding of `MeasureTheory.TendstoLocalFlat`. -/
lemma tendstoLocalFlat_def (μs : ℕ → Measure E) (μ : Measure E) :
    TendstoLocalFlat μs μ =
      ∀ r : ℝ, 0 < r → Tendsto (fun i ↦ preissBallFlatSeminorm r (μs i) μ) atTop (𝓝 0) := rfl

/-- Characterization of `MeasureTheory.TendstoLocalFlat` by vanishing closed-ball flat seminorms
at every positive radius. -/
@[simp, grind =] lemma tendstoLocalFlat_iff {μs : ℕ → Measure E} {μ : Measure E} :
    TendstoLocalFlat μs μ ↔
      ∀ r : ℝ, 0 < r → Tendsto (fun i ↦ preissBallFlatSeminorm r (μs i) μ) atTop (𝓝 0) :=
  Iff.rfl

/-- Every constant sequence of measures converges locally flatly to itself. -/
lemma TendstoLocalFlat.const (μ : Measure E) : TendstoLocalFlat (fun _ ↦ μ) μ := by
  intro r _; simp

/-- Congruence of `MeasureTheory.TendstoLocalFlat` under sequences whose closed-ball flat distance
eventually vanishes at every positive radius. -/
lemma TendstoLocalFlat.congr {μs₁ μs₂ : ℕ → Measure E} {μ : Measure E}
    (h : ∀ r : ℝ, 0 < r → ∀ᶠ i in atTop, preissBallFlatSeminorm r (μs₁ i) (μs₂ i) = 0) :
    TendstoLocalFlat μs₁ μ ↔ TendstoLocalFlat μs₂ μ := by
  refine ⟨fun h₁ r hr ↦ (h₁ r hr).congr' ?_, fun h₂ r hr ↦ (h₂ r hr).congr' ?_⟩
  · filter_upwards [h r hr] with i hi using preissFlatSeminorm_congr_left hi μ
  · filter_upwards [h r hr] with i hi using (preissFlatSeminorm_congr_left hi μ).symm

/-- Nonnegative scalar multiplication preserves `MeasureTheory.TendstoLocalFlat`. -/
lemma TendstoLocalFlat.smul {μs : ℕ → Measure E} {μ : Measure E} (h : TendstoLocalFlat μs μ)
    (c : ℝ≥0) : TendstoLocalFlat (fun i ↦ c • μs i) (c • μ) := by
  intro r hr; simp_rw [preissBallFlatSeminorm_smul]
  simpa using ENNReal.Tendsto.const_mul (h r hr) (Or.inr ENNReal.coe_ne_top)

/-- Local flat convergence implies convergence of origin-centered closed-ball flat masses
$F_r(\mu_i) \to F_r(\mu)$ for every $r > 0$. -/
lemma TendstoLocalFlat.tendsto_preissBallFlatMass {μs : ℕ → Measure E} {μ : Measure E}
    (h : TendstoLocalFlat μs μ) {r : ℝ} (hr : 0 < r) :
    Tendsto (fun i ↦ preissBallFlatMass r (μs i)) atTop (𝓝 (preissBallFlatMass r μ)) := by
  refine ENNReal.tendsto_nhds_of_Icc fun ε hε ↦ ?_
  filter_upwards [(h r hr).eventually (gt_mem_nhds hε)] with i hi
  have hed := (ENNReal.edist_le_iff_le_add_right _ _ _).mp
    ((edist_preissBallFlatMass_le r (μs i) μ).trans hi.le)
  exact ⟨tsub_le_iff_right.mpr hed.2, hed.1⟩

end SeminormedBallFlat

/-- Non-vacuity and non-tautology witness on $\mathbb{R}$ for `MeasureTheory.TendstoLocalFlat`. -/
theorem exists_tendstoLocalFlat_and_not_real :
    (∃ μs : ℕ → Measure ℝ, TendstoLocalFlat μs (Measure.dirac 0) ∧
      ∀ n, μs n ≠ Measure.dirac 0) ∧
      ∃ νs : ℕ → Measure ℝ, ¬ TendstoLocalFlat νs (0 : Measure ℝ) := by
  refine ⟨⟨fun n ↦ Measure.dirac (((n : ℝ) + 1)⁻¹), fun r _ ↦ ?_, fun n h ↦ ?_⟩,
    ⟨fun _ ↦ Measure.dirac 0, fun h ↦ ?_⟩⟩
  · have hlim : Tendsto (fun n : ℕ ↦ (((n : ℝ) + 1)⁻¹)) atTop (𝓝 (0 : ℝ)) := by
      exact tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_iff_edist_tendsto_0.mp hlim) (Eventually.of_forall fun _ ↦ zero_le)
      (Eventually.of_forall fun _ ↦ preissFlatSeminorm_dirac_le _ _ _)
  · have h0 := congr_arg (fun m : Measure ℝ ↦ m {0}) h
    have hne : (((n : ℝ) + 1)⁻¹ : ℝ) ≠ 0 := by positivity
    simp [Measure.dirac_apply' _ (measurableSet_singleton (0 : ℝ)), hne] at h0
  · have hm : Measurable fun z : ℝ ↦ ENNReal.ofReal (radialTent 0 1 z) :=
      (isPreissTestFun_radialTent (0 : ℝ) 1).continuous.measurable.ennreal_ofReal
    have hge : ∀ _ : ℕ, (1 : ℝ≥0∞) ≤ preissBallFlatSeminorm 1 (Measure.dirac (0 : ℝ)) 0 := by
      intro _; rw [preissBallFlatSeminorm_zero_right, preissBallFlatMass_def,
        preissFlatMass_eq_iSup_lintegral]
      exact le_iSup₂_of_le (radialTent 0 1) (isPreissTestFun_radialTent 0 1)
        (by rw [lintegral_dirac' 0 hm]; simp)
    exact zero_lt_one.not_ge (ge_of_tendsto (h 1 zero_lt_one) (Eventually.of_forall hge))

section TentAttainment

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E]

/-- On a nontrivial real normed space, every admissible $1$-Lipschitz test function on
$\overline{B}(x, r)$ is pointwise bounded above by the radial tent $\tau_{x, r}$. -/
theorem IsPreissTestFun.le_radialTent {x : E} {r : ℝ} {f : E → ℝ}
    (hf : IsPreissTestFun (Metric.closedBall x r) f) (z : E) :
    f z ≤ radialTent x r z := by
  by_cases hz : z ∈ Metric.closedBall x r
  · rw [Metric.mem_closedBall, dist_eq_norm] at hz
    have hu : ∃ u : E, ‖u‖ = 1 ∧ z - x = ‖z - x‖ • u := by
      by_cases hzx : z = x
      · obtain ⟨v, hv⟩ := exists_ne (0 : E)
        refine ⟨‖v‖⁻¹ • v, ?_, by simp [hzx]⟩
        rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
      · have hnorm : ‖z - x‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hzx)
        exact ⟨‖z - x‖⁻¹ • (z - x), by
          rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ hnorm], by
          rw [smul_smul, mul_inv_cancel₀ hnorm, one_smul]⟩
    obtain ⟨u, hu_norm, hu_eq⟩ := hu
    have hr0 : 0 ≤ r := (norm_nonneg (z - x)).trans hz
    refine (le_of_forall_pos_le_add fun ε hε ↦ ?_).trans (le_max_right 0 _)
    let w : E := x + (r + ε) • u
    have hrε : 0 < r + ε := add_pos_of_nonneg_of_pos hr0 hε
    have hw_not : w ∉ Metric.closedBall x r := by
      rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_eq_abs, abs_of_pos hrε, hu_norm, mul_one, not_le]; linarith
    have hzw : dist z w = r - dist z x + ε := by
      have hsub : z - w = (‖z - x‖ - (r + ε)) • u := by
        calc
          z - w = (z - x) - (w - x) := by abel
          _ = ‖z - x‖ • u - (r + ε) • u :=
              congr_arg₂ (· - ·) hu_eq (add_sub_cancel_left x ((r + ε) • u))
          _ = (‖z - x‖ - (r + ε)) • u := (sub_smul _ _ u).symm
      rw [dist_eq_norm, hsub, norm_smul, Real.norm_eq_abs, hu_norm, mul_one, dist_eq_norm,
        abs_of_nonpos (by linarith)]; ring
    have hlip := hf.2.1.dist_le_mul z w
    rwa [NNReal.coe_one, one_mul, Real.dist_eq, hf.apply_eq_zero_of_notMem hw_not, sub_zero,
      abs_of_nonneg (hf.1 z), hzw] at hlip
  · rw [hf.apply_eq_zero_of_notMem hz]; exact radialTent_nonneg x r z

section Measurable
variable [MeasurableSpace E]

/-- **Exact radial tent attainment** in $[0, \infty]$ on nontrivial real normed spaces. -/
theorem preissFlatMass_closedBall_eq_lintegral (x : E) (r : ℝ) (μ : Measure E) :
    preissFlatMass (Metric.closedBall x r) μ =
      ∫⁻ z, ENNReal.ofReal (radialTent x r z) ∂μ := by
  rw [preissFlatMass_eq_iSup_lintegral]
  refine le_antisymm ?_ (le_iSup₂_of_le (radialTent x r) (isPreissTestFun_radialTent x r) le_rfl)
  exact iSup₂_le fun _ hf ↦ lintegral_mono fun z ↦ ENNReal.ofReal_le_ofReal (hf.le_radialTent z)

section Borel
variable [BorelSpace E]

private lemma integrable_of_isPreissTestFun_of_subset_closedBall {B : Set E} {x₀ : E} {R : ℝ}
    (hB : B ⊆ Metric.closedBall x₀ R) {μ : Measure E}
    (hμ : μ (Metric.closedBall x₀ R) ≠ ⊤) {f : E → ℝ} (hf : IsPreissTestFun B f) :
    Integrable f μ := by
  by_cases hR : 0 ≤ R
  · have hfR : IsPreissTestFun (Metric.closedBall x₀ R) f := hf.mono hB
    have hdom : Integrable ((Metric.closedBall x₀ R).indicator fun _ ↦ R) μ :=
      (integrableOn_const (hs := hμ)).integrable_indicator Metric.isClosed_closedBall.measurableSet
    refine hdom.mono' hf.continuous.aestronglyMeasurable (ae_of_all _ fun z ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hf.1 z)]
    by_cases hz : z ∈ Metric.closedBall x₀ R
    · simp only [hz, indicator_of_mem]; exact (hfR.le_radialTent z).trans (radialTent_le x₀ hR z)
    · simp [hz, hfR.apply_eq_zero_of_notMem hz]
  · have hBempty : B = ∅ := eq_empty_of_subset hB (Metric.closedBall_eq_empty.mpr (not_le.mp hR))
    subst hBempty; rcases isPreissTestFun_empty_iff.mp hf with rfl; exact integrable_zero _ _ _

/-- **Exact Bochner radial tent attainment** when $\mu(\overline{B}(x, r)) < \infty$. -/
theorem preissFlatMass_closedBall_eq_ofReal_integral {x : E} {r : ℝ} {μ : Measure E}
    (hμ : μ (Metric.closedBall x r) ≠ ⊤) :
    preissFlatMass (Metric.closedBall x r) μ = ENNReal.ofReal (∫ z, radialTent x r z ∂μ) := by
  rw [preissFlatMass_closedBall_eq_lintegral, ← ofReal_integral_eq_lintegral_ofReal
    (integrable_of_isPreissTestFun_of_subset_closedBall Subset.rfl hμ
      (isPreissTestFun_radialTent x r)) (ae_of_all _ (radialTent_nonneg x r))]

/-- Finiteness of `MeasureTheory.preissFlatMass` on finite-measure closed balls. -/
theorem preissFlatMass_closedBall_lt_top {x : E} {r : ℝ} {μ : Measure E}
    (hμ : μ (Metric.closedBall x r) ≠ ⊤) : preissFlatMass (Metric.closedBall x r) μ < ⊤ :=
  preissFlatMass_closedBall_eq_ofReal_integral hμ ▸ ENNReal.ofReal_lt_top

/-- Closed-ball flat mass of a Dirac measure $\delta_y$ equals the radial tent value
$\mathrm{ofReal}(\tau_{x, r}(y))$. -/
@[simp, grind =] lemma preissFlatMass_closedBall_dirac (x : E) (r : ℝ) (y : E) :
    preissFlatMass (Metric.closedBall x r) (Measure.dirac y) =
      ENNReal.ofReal (radialTent x r y) := by
  rw [preissFlatMass_closedBall_eq_lintegral,
    lintegral_dirac' y ((isPreissTestFun_radialTent x r).continuous.measurable.ennreal_ofReal)]

/-- Origin-centered closed-ball flat mass of a Dirac measure $\delta_y$ equals
$\mathrm{ofReal}(\tau_{0, r}(y))$. -/
@[simp, grind =] lemma preissBallFlatMass_dirac (r : ℝ) (y : E) :
    preissBallFlatMass r (Measure.dirac y) = ENNReal.ofReal (radialTent 0 r y) :=
  preissFlatMass_closedBall_dirac 0 r y

/-- Lower closed-ball bound $\mathrm{ofReal}(r / 2)\,\mu(\overline{B}(x, r / 2)) \le
F_{\overline{B}(x, r)}(\mu)$ on nontrivial real normed Borel spaces. -/
theorem ofReal_div_two_mul_measure_closedBall_le_preissFlatMass (x : E) (r : ℝ) (μ : Measure E) :
    ENNReal.ofReal (r / 2) * μ (Metric.closedBall x (r / 2)) ≤
      preissFlatMass (Metric.closedBall x r) μ := by
  rw [preissFlatMass_closedBall_eq_lintegral, ← setLIntegral_const,
    ← lintegral_indicator Metric.isClosed_closedBall.measurableSet]
  refine lintegral_mono fun z ↦ ?_
  by_cases hz : z ∈ Metric.closedBall x (r / 2)
  · simp only [hz, indicator_of_mem, radialTent_apply]
    have hdist : dist z x ≤ r / 2 := Metric.mem_closedBall.mp hz
    exact ENNReal.ofReal_le_ofReal ((by linarith : r / 2 ≤ r - dist z x).trans (le_max_right 0 _))
  · simp [hz]

/-- Upper closed-ball bound $F_{\overline{B}(x, r)}(\mu) \le
\mathrm{ofReal}(r)\,\mu(\overline{B}(x, r))$ on nontrivial real normed Borel spaces. -/
theorem preissFlatMass_closedBall_le_ofReal_mul_measure (x : E) (r : ℝ) (μ : Measure E) :
    preissFlatMass (Metric.closedBall x r) μ ≤ ENNReal.ofReal r * μ (Metric.closedBall x r) := by
  rw [preissFlatMass_closedBall_eq_lintegral, ← setLIntegral_const,
    ← lintegral_indicator Metric.isClosed_closedBall.measurableSet]
  refine lintegral_mono fun z ↦ ?_
  by_cases hz : z ∈ Metric.closedBall x r
  · simp only [hz, indicator_of_mem, radialTent_apply]
    exact ENNReal.ofReal_le_ofReal
      (max_le (dist_nonneg.trans (Metric.mem_closedBall.mp hz)) (sub_le_self r dist_nonneg))
  · simp only [hz, not_false_eq_true, indicator_of_notMem,
      radialTent_eq_zero_of_notMem_closedBall hz, ENNReal.ofReal_zero, le_rfl]

/-- Bochner integral characterization of `MeasureTheory.preissFlatSeminorm` on bounded subsets
$B \subseteq \overline{B}(x_0, R)$ when $\mu, \sigma$ are finite on $\overline{B}(x_0, R)$. -/
theorem preissFlatSeminorm_eq_iSup_ofReal_abs_integral_sub_of_subset_closedBall
    {B : Set E} {x₀ : E} {R : ℝ} (hB : B ⊆ Metric.closedBall x₀ R) {μ σ : Measure E}
    (hμ : μ (Metric.closedBall x₀ R) ≠ ⊤) (hσ : σ (Metric.closedBall x₀ R) ≠ ⊤) :
    preissFlatSeminorm B μ σ =
      ⨆ (f : E → ℝ) (_ : IsPreissTestFun B f), ENNReal.ofReal |∫ x, f x ∂μ - ∫ x, f x ∂σ| :=
  preissFlatSeminorm_eq_iSup_ofReal_abs_integral_sub
    (fun _ hf ↦ integrable_of_isPreissTestFun_of_subset_closedBall hB hμ hf)
    (fun _ hf ↦ integrable_of_isPreissTestFun_of_subset_closedBall hB hσ hf)

/-- Real-valued reverse triangle inequality $|F_r(\mu) - F_r(\sigma)| \le F_r(\mu, \sigma)$
when $\mu$ and $\sigma$ are finite on $\overline{B}(0, r)$. -/
theorem abs_toReal_preissBallFlatMass_sub_le {r : ℝ} {μ σ : Measure E}
    (hμ : μ (Metric.closedBall 0 r) ≠ ⊤) (hσ : σ (Metric.closedBall 0 r) ≠ ⊤) :
    |(preissBallFlatMass r μ).toReal - (preissBallFlatMass r σ).toReal| ≤
      (preissBallFlatSeminorm r μ σ).toReal := by
  have hmμ : preissBallFlatMass r μ ≠ ⊤ := (preissFlatMass_closedBall_lt_top hμ).ne
  have hmσ : preissBallFlatMass r σ ≠ ⊤ := (preissFlatMass_closedBall_lt_top hσ).ne
  have hF : preissBallFlatSeminorm r μ σ ≠ ⊤ := ne_top_of_le_ne_top
    (ENNReal.add_ne_top.mpr ⟨hmμ, hmσ⟩) ((preissFlatSeminorm_triangle _ μ 0 σ).trans_eq
      (by rw [preissFlatSeminorm_comm _ 0 σ]; rfl))
  have hed := (ENNReal.edist_le_iff_le_add_left _ _ _).mp (edist_preissBallFlatMass_le r μ σ)
  have h1 := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hF, hmσ⟩) hed.1
  have h2 := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hF, hmμ⟩) hed.2
  rw [ENNReal.toReal_add hF hmσ] at h1; rw [ENNReal.toReal_add hF hmμ] at h2
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

end Borel
end Measurable
end TentAttainment

section BlowUpSemigroup

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- Preiss's affine blow-up map $T_{x, r}(z) = r^{-1}(z - x)$. -/
noncomputable def affineBlowUp (x : E) (r : ℝ) (z : E) : E := r⁻¹ • (z - x)

/-- Definitional unfolding of `MeasureTheory.affineBlowUp` as a function. -/
lemma affineBlowUp_def (x : E) (r : ℝ) : affineBlowUp x r = fun z ↦ r⁻¹ • (z - x) := rfl

/-- Pointwise evaluation of `MeasureTheory.affineBlowUp`. -/
@[simp, grind =]
lemma affineBlowUp_apply (x : E) (r : ℝ) (z : E) : affineBlowUp x r z = r⁻¹ • (z - x) := rfl

/-- The affine blow-up map at $x = 0$ with scale $r = 1$ is the identity on $E$. -/
@[simp, grind =] theorem affineBlowUp_zero_one : affineBlowUp (0 : E) 1 = id := by ext; simp

/-- The affine blow-up map centered at $x$ sends $x$ to $0$. -/
lemma affineBlowUp_self (x : E) (r : ℝ) : affineBlowUp x r x = 0 := by simp

/-- Continuity of `MeasureTheory.affineBlowUp`. -/
@[fun_prop] lemma continuous_affineBlowUp (x : E) (r : ℝ) : Continuous (affineBlowUp x r) :=
  continuous_const.smul (continuous_id.sub continuous_const)

/-- Semigroup composition law for affine blow-up maps: for $s \ne 0$,
$T_{y, t} \circ T_{x, s} = T_{x + s y, s t}$. -/
theorem affineBlowUp_comp {x y : E} {s t : ℝ} (hs : s ≠ 0) :
    affineBlowUp y t ∘ affineBlowUp x s = affineBlowUp (x + s • y) (s * t) := by
  ext z; simp only [Function.comp_apply, affineBlowUp_apply]
  have hy : y = s⁻¹ • (s • y) := (inv_smul_smul₀ hs y).symm
  conv_lhs => rw [hy, ← smul_sub, smul_smul, sub_sub, mul_comm t⁻¹ s⁻¹, ← mul_inv]

private lemma preimage_affineBlowUp_closedBall {x : E} {s : ℝ} (hs : 0 < s) (y : E) (R : ℝ) :
    affineBlowUp x s ⁻¹' Metric.closedBall y R = Metric.closedBall (x + s • y) (R * s) := by
  ext z; simp only [mem_preimage, Metric.mem_closedBall, affineBlowUp_apply, dist_eq_norm]
  have hsmul : s • (s⁻¹ • (z - x) - y) = z - (x + s • y) := by
    rw [smul_sub, smul_inv_smul₀ hs.ne', sub_add_eq_sub_sub]
  have hnorm : ‖s⁻¹ • (z - x) - y‖ = s⁻¹ * ‖z - (x + s • y)‖ := by
    calc
      ‖s⁻¹ • (z - x) - y‖ = s⁻¹ * (s * ‖s⁻¹ • (z - x) - y‖) :=
        (inv_mul_cancel_left₀ hs.ne' _).symm
      _ = s⁻¹ * ‖s • (s⁻¹ • (z - x) - y)‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs]
      _ = s⁻¹ * ‖z - (x + s • y)‖ := by rw [hsmul]
  rw [hnorm, inv_mul_le_iff₀ hs, mul_comm s R]

private lemma isPreissTestFun_scale_affineBlowUp {x : E} {s : ℝ} (hs : 0 < s) {R : ℝ}
    {g : E → ℝ} (hg : IsPreissTestFun (Metric.closedBall x R) g) {y : E} :
    IsPreissTestFun (Metric.closedBall (y + s • x) (R * s))
      (fun z ↦ s * g (affineBlowUp y s z)) := by
  refine ⟨fun _ ↦ mul_nonneg hs.le (hg.1 _), LipschitzWith.of_dist_le_mul fun z₁ z₂ ↦ ?_,
    fun z hz ↦ ?_⟩
  · rw [NNReal.coe_one, one_mul, Real.dist_eq, ← mul_sub, abs_mul, abs_of_pos hs, ← Real.dist_eq]
    refine (mul_le_mul_of_nonneg_left (hg.2.1.dist_le_mul _ _) hs.le).trans_eq ?_
    rw [NNReal.coe_one, one_mul, dist_eq_norm, affineBlowUp_apply, affineBlowUp_apply,
      ← smul_sub, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hs,
      mul_inv_cancel_left₀ hs.ne', sub_sub_sub_cancel_right, ← dist_eq_norm]
  · have hmem : z ∈ affineBlowUp y s ⁻¹' Metric.closedBall x R :=
      hg.2.2 (mem_support.mpr (right_ne_zero_of_mul (mem_support.mp hz)))
    rwa [preimage_affineBlowUp_closedBall hs] at hmem

section MeasureBlowUp
variable [MeasurableSpace E]

/-- Pushforward blow-up measure $T_{x, r\#}\mu = \mathrm{map}(T_{x, r}, \mu)$. -/
noncomputable def blowUpMeasure (x : E) (r : ℝ) (μ : Measure E) : Measure E :=
  Measure.map (affineBlowUp x r) μ

/-- Definitional unfolding of `MeasureTheory.blowUpMeasure`. -/
lemma blowUpMeasure_def (x : E) (r : ℝ) (μ : Measure E) :
    blowUpMeasure x r μ = Measure.map (affineBlowUp x r) μ := rfl

/-- The pushforward blow-up of the zero measure is the zero measure. -/
@[simp, grind =]
lemma blowUpMeasure_zero_measure (x : E) (r : ℝ) : blowUpMeasure x r (0 : Measure E) = 0 :=
  Measure.map_zero _

/-- Pushforward blow-up at $0$ with scale $1$ is the identity on measures. -/
@[simp, grind =] theorem blowUpMeasure_zero_one (μ : Measure E) : blowUpMeasure 0 1 μ = μ := by
  simp [blowUpMeasure_def]

section BorelBlowUp
variable [BorelSpace E]

/-- Evaluation of `MeasureTheory.blowUpMeasure` on a measurable set $S$ via the preimage under
`MeasureTheory.affineBlowUp`. -/
lemma blowUpMeasure_apply {x : E} {r : ℝ} (μ : Measure E) {S : Set E} (hS : MeasurableSet S) :
    blowUpMeasure x r μ S = μ (affineBlowUp x r ⁻¹' S) :=
  Measure.map_apply (continuous_affineBlowUp x r).measurable hS

/-- Scalar homogeneity of pushforward blow-up measures for `c : ℝ≥0∞`. -/
@[simp, grind =] theorem blowUpMeasure_smul (x : E) (s : ℝ) (c : ℝ≥0∞) (μ : Measure E) :
    blowUpMeasure x s (c • μ) = c • blowUpMeasure x s μ :=
  Measure.map_smul c (continuous_affineBlowUp x s).aemeasurable

/-- Nonnegative real scalar homogeneity of pushforward blow-up measures for `c : ℝ≥0`. -/
@[simp, grind =] lemma blowUpMeasure_nnreal_smul (x : E) (s : ℝ) (c : ℝ≥0) (μ : Measure E) :
    blowUpMeasure x s (c • μ) = c • blowUpMeasure x s μ :=
  blowUpMeasure_smul x s (c : ℝ≥0∞) μ

/-- Semigroup composition law $T_{y, t\#}(T_{x, s\#}\mu) = T_{x + s y, s t\#}\mu$ for $s \ne 0$. -/
theorem blowUpMeasure_blowUpMeasure {x y : E} {s t : ℝ} (hs : s ≠ 0) (μ : Measure E) :
    blowUpMeasure y t (blowUpMeasure x s μ) = blowUpMeasure (x + s • y) (s * t) μ := by
  rw [blowUpMeasure_def, blowUpMeasure_def, blowUpMeasure_def,
    Measure.map_map (continuous_affineBlowUp y t).measurable
      (continuous_affineBlowUp x s).measurable, affineBlowUp_comp hs]

/-- Origin dilation semigroup law $T_{0, t\#}(T_{x, s\#}\mu) = T_{x, s t\#}\mu$ for $s \ne 0$. -/
theorem blowUpMeasure_zero_blowUpMeasure {x : E} {s t : ℝ} (hs : s ≠ 0) (μ : Measure E) :
    blowUpMeasure 0 t (blowUpMeasure x s μ) = blowUpMeasure x (s * t) μ := by
  simpa using blowUpMeasure_blowUpMeasure (y := (0 : E)) hs μ

/-- Cancellation of inverse origin dilations: $T_{0, s^{-1}\#}(T_{0, s\#}\mu) = \mu$ for
$s \ne 0$. -/
@[simp] lemma blowUpMeasure_zero_inv_blowUpMeasure_zero {s : ℝ} (hs : s ≠ 0) (μ : Measure E) :
    blowUpMeasure 0 s⁻¹ (blowUpMeasure 0 s μ) = μ := by
  rw [blowUpMeasure_zero_blowUpMeasure hs, mul_inv_cancel₀ hs, blowUpMeasure_zero_one]

/-- For nonzero scale $s \ne 0$, the pushforward blow-up $T_{x, s\#}\mu$ vanishes if and only if
$\mu = 0$. -/
@[simp, grind =] lemma blowUpMeasure_eq_zero_iff {x : E} {s : ℝ} (hs : s ≠ 0) {μ : Measure E} :
    blowUpMeasure x s μ = 0 ↔ μ = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ blowUpMeasure_zero_measure x s⟩
  have hinv := congr_arg (blowUpMeasure (-(s⁻¹ • x)) s⁻¹) h
  rwa [blowUpMeasure_zero_measure, blowUpMeasure_blowUpMeasure hs, smul_neg,
    smul_inv_smul₀ hs, add_neg_cancel, mul_inv_cancel₀ hs, blowUpMeasure_zero_one] at hinv

/-- Pushforward blow-up of a Dirac point mass: $T_{x, r\#}\delta_y = \delta_{T_{x, r}(y)}$. -/
@[simp, grind =] lemma blowUpMeasure_dirac (x : E) (r : ℝ) (y : E) :
    blowUpMeasure x r (Measure.dirac y) = Measure.dirac (affineBlowUp x r y) :=
  Measure.map_dirac' (continuous_affineBlowUp x r).measurable y

/-- Closed-ball pushforward identity $(T_{x, s\#}\mu)(\overline{B}(y, R)) =
\mu(\overline{B}(x + s y, R s))$ for $s > 0$. -/
theorem blowUpMeasure_closedBall {x : E} {s : ℝ} (hs : 0 < s) (μ : Measure E) (y : E) (R : ℝ) :
    blowUpMeasure x s μ (Metric.closedBall y R) = μ (Metric.closedBall (x + s • y) (R * s)) := by
  rw [blowUpMeasure_apply μ Metric.isClosed_closedBall.measurableSet,
    preimage_affineBlowUp_closedBall hs]

/-- Pushforward under `MeasureTheory.affineBlowUp` with nonzero scale preserves local finiteness
of Borel measures. -/
theorem isLocallyFiniteMeasure_blowUpMeasure (x : E) {s : ℝ} (hs : s ≠ 0) (μ : Measure E)
    [IsLocallyFiniteMeasure μ] : IsLocallyFiniteMeasure (blowUpMeasure x s μ) := by
  refine ⟨fun y ↦ ?_⟩
  obtain ⟨U, hyU, hU_open, hU_fin⟩ := μ.exists_isOpen_measure_lt_top (x + s • y)
  let φ : E → E := fun w ↦ x + s • w
  have hφ : Continuous φ := continuous_const.add (continuous_const.smul continuous_id)
  refine ⟨φ ⁻¹' U, (hU_open.preimage hφ).mem_nhds hyU, ?_⟩
  rw [blowUpMeasure_apply μ (hU_open.preimage hφ).measurableSet]
  have hpre : affineBlowUp x s ⁻¹' (φ ⁻¹' U) = U := by
    ext z; simp [φ, affineBlowUp_apply, smul_inv_smul₀ hs]
  rwa [hpre]

/-- **Exact flat seminorm scaling under affine blow-ups**: for $s > 0$,
$F_{\overline{B}(x, R s)}(\mu, \sigma) =
\mathrm{ofReal}(s)\,F_R(T_{x, s\#}\mu, T_{x, s\#}\sigma)$. -/
theorem preissFlatSeminorm_closedBall_mul {x : E} {s : ℝ} (hs : 0 < s) (R : ℝ)
    (μ σ : Measure E) :
    preissFlatSeminorm (Metric.closedBall x (R * s)) μ σ =
      ENNReal.ofReal s * preissBallFlatSeminorm R (blowUpMeasure x s μ) (blowUpMeasure x s σ) := by
  let Φ : (E → ℝ) → E → ℝ := fun g z ↦ s * g (affineBlowUp x s z)
  let Ψ : (E → ℝ) → E → ℝ := fun f w ↦ s⁻¹ * f (affineBlowUp (-(s⁻¹ • x)) s⁻¹ w)
  have hΦ : ∀ {g}, IsPreissTestFun (Metric.closedBall 0 R) g →
      IsPreissTestFun (Metric.closedBall x (R * s)) (Φ g) := fun hg ↦ by
    simpa [Φ] using isPreissTestFun_scale_affineBlowUp hs hg (y := x)
  have hΨ : ∀ {f}, IsPreissTestFun (Metric.closedBall x (R * s)) f →
      IsPreissTestFun (Metric.closedBall 0 R) (Ψ f) := fun hf ↦ by
    simpa [Ψ, inv_smul_smul₀ hs.ne', mul_inv_cancel_right₀ hs.ne'] using
      isPreissTestFun_scale_affineBlowUp (inv_pos.mpr hs) hf (y := -(s⁻¹ • x))
  have hlint : ∀ {g}, IsPreissTestFun (Metric.closedBall 0 R) g → ∀ (ν : Measure E),
      (∫⁻ z, ENNReal.ofReal (Φ g z) ∂ν) =
        ENNReal.ofReal s * ∫⁻ w, ENNReal.ofReal (g w) ∂(blowUpMeasure x s ν) := by
    intro g hg ν
    have hgm : Measurable fun w ↦ ENNReal.ofReal (g w) := hg.continuous.measurable.ennreal_ofReal
    simp_rw [Φ, ENNReal.ofReal_mul hs.le]
    rw [lintegral_const_mul (ENNReal.ofReal s)
        (f := fun z ↦ ENNReal.ofReal (g (affineBlowUp x s z)))
        (hgm.comp (continuous_affineBlowUp x s).measurable),
      blowUpMeasure_def, lintegral_map hgm (continuous_affineBlowUp x s).measurable]
  rw [preissBallFlatSeminorm_def, preissFlatSeminorm_def, preissFlatSeminorm_def]
  simp_rw [ENNReal.mul_iSup]
  refine le_antisymm (iSup₂_le fun f hf ↦ ?_) (iSup₂_le fun g hg ↦ ?_)
  · have hΦΨ : Φ (Ψ f) = f := by
      ext z; simp [Φ, Ψ, affineBlowUp_apply, inv_inv, sub_neg_eq_add, smul_add,
        smul_inv_smul₀ hs.ne', add_comm (z - x) x, mul_inv_cancel_left₀ hs.ne']
    rw [← hΦΨ, hlint (hΨ hf) μ, hlint (hΨ hf) σ,
      ENNReal.edist_mul_left _ _ ENNReal.ofReal_ne_top]
    exact le_iSup₂_of_le (Ψ f) (hΨ hf) le_rfl
  · rw [← ENNReal.edist_mul_left _ _ ENNReal.ofReal_ne_top, ← hlint hg μ, ← hlint hg σ]
    exact le_iSup₂_of_le (Φ g) (hΦ hg) le_rfl

/-- **Exact flat mass scaling under affine blow-ups**: for $s > 0$,
$F_{\overline{B}(x, R s)}(\mu) = \mathrm{ofReal}(s)\,F_R(T_{x, s\#}\mu)$. -/
theorem preissFlatMass_closedBall_mul {x : E} {s : ℝ} (hs : 0 < s) (R : ℝ) (μ : Measure E) :
    preissFlatMass (Metric.closedBall x (R * s)) μ =
      ENNReal.ofReal s * preissBallFlatMass R (blowUpMeasure x s μ) := by
  simpa [preissFlatMass_def, preissBallFlatMass_def] using
    preissFlatSeminorm_closedBall_mul hs R μ 0

/-- Origin-centered flat seminorm scaling under dilation $T_{0, s}$ for $s > 0$:
$F_R(T_{0, s\#}\mu, T_{0, s\#}\sigma) = \mathrm{ofReal}(s)^{-1}\,F_{R s}(\mu, \sigma)$. -/
lemma preissBallFlatSeminorm_blowUpMeasure_zero {s : ℝ} (hs : 0 < s) (R : ℝ)
    (μ σ : Measure E) :
    preissBallFlatSeminorm R (blowUpMeasure 0 s μ) (blowUpMeasure 0 s σ) =
      (ENNReal.ofReal s)⁻¹ * preissBallFlatSeminorm (R * s) μ σ := by
  have hs0 : ENNReal.ofReal s ≠ 0 := (ENNReal.ofReal_pos.mpr hs).ne'
  rw [preissBallFlatSeminorm_def (R * s), preissFlatSeminorm_closedBall_mul hs R μ σ,
    ← mul_assoc, ENNReal.inv_mul_cancel hs0 ENNReal.ofReal_ne_top, one_mul]

/-- Origin-centered flat mass scaling under dilation $T_{0, s}$ for $s > 0$:
$F_R(T_{0, s\#}\mu) = \mathrm{ofReal}(s)^{-1}\,F_{R s}(\mu)$. -/
lemma preissBallFlatMass_blowUpMeasure_zero {s : ℝ} (hs : 0 < s) (R : ℝ) (μ : Measure E) :
    preissBallFlatMass R (blowUpMeasure 0 s μ) =
      (ENNReal.ofReal s)⁻¹ * preissBallFlatMass (R * s) μ := by
  simpa using preissBallFlatSeminorm_blowUpMeasure_zero hs R μ 0

end BorelBlowUp
end MeasureBlowUp
end BlowUpSemigroup

end MeasureTheory
