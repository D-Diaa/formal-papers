module

public import PaperLib.InformationTheory.DifferentialPrivacy.Indistinguishability
public import PaperLib.InformationTheory.Renyi.Divergence
public import PaperLib.Probability.Decision.NeymanPearson
public import Mathlib.Analysis.Convex.Function

/-!
# Gaussian Differential Privacy: Tradeoff Functions and Privacy Definitions

This module defines hypothesis-testing tradeoff functions $T(P, Q)$, canonical tradeoff-function
axioms `PaperLib.InformationTheory.IsTradeoffFunction`, $f$-differential privacy
`PaperLib.InformationTheory.IsFDP`, and Rényi differential privacy
`PaperLib.InformationTheory.IsRenyiDP`, together with unfolding, monotonicity, projection, and
non-vacuity witness results:

1. **Tradeoff functions**: `PaperLib.InformationTheory.tradeoff P Q α` is the infimal Type II error
   $1 - \beta_\varphi(Q)$ over all randomized tests $\varphi$ with Type I error
   $\beta_\varphi(P) \le \alpha$, with exact evaluations for negative levels $\alpha < 0$,
   $Q = 0$, and $P = 0$.
2. **Canonical tradeoff functions**: `PaperLib.InformationTheory.IsTradeoffFunction f` requires $f$
   to be convex, antitone, and continuous on $[0, 1]$ with $0 \le f(\alpha) \le 1 - \alpha$ on $[0,
   1]$, yielding $f(1) = 0$ and concrete linear and piecewise-linear witnesses.
3. **$f$-differential privacy and Rényi differential privacy**: `PaperLib.InformationTheory.IsFDP f
   M` requires $f(\alpha) \le T(M(S), M(S'))(\alpha)$ for all adjacent datasets $S, S'$ and $\alpha
   \in [0, 1]$, while `PaperLib.InformationTheory.IsRenyiDP α ε M` requires $D_\alpha(M(S) \Vert
   M(S')) \le \varepsilon$ for all adjacent datasets $S, S'$.

## Main declarations

- `PaperLib.InformationTheory.tradeoff`, `PaperLib.InformationTheory.tradeoff_def`,
  `PaperLib.InformationTheory.tradeoff_of_neg`, `PaperLib.InformationTheory.tradeoff_zero_right`,
  `PaperLib.InformationTheory.tradeoff_zero_left`: hypothesis-testing tradeoff function and boundary
  simplifications.
- `PaperLib.InformationTheory.IsTradeoffFunction`,
  `PaperLib.InformationTheory.isTradeoffFunction_def`,
  `PaperLib.InformationTheory.isTradeoffFunction_iff`,
  `PaperLib.InformationTheory.IsTradeoffFunction.apply_one`: axiomatic characterization of tradeoff
  functions and projection API.
- `PaperLib.InformationTheory.IsFDP`, `PaperLib.InformationTheory.isFDP_def`,
  `PaperLib.InformationTheory.isFDP_iff`, `PaperLib.InformationTheory.IsFDP.mono`,
  `PaperLib.InformationTheory.IsFDP.le_tradeoff`, `PaperLib.InformationTheory.IsFDP.tradeoff_ge`:
  $f$-differential privacy and monotonicity.
- `PaperLib.InformationTheory.IsRenyiDP`, `PaperLib.InformationTheory.isRenyiDP_def`,
  `PaperLib.InformationTheory.isRenyiDP_iff`, `PaperLib.InformationTheory.IsRenyiDP.mono`,
  `PaperLib.InformationTheory.IsRenyiDP.renyiDiv_le`: Rényi differential privacy and monotonicity.
- `PaperLib.InformationTheory.exists_isTradeoffFunction`,
  `PaperLib.InformationTheory.exists_not_isTradeoffFunction`,
  `PaperLib.InformationTheory.exists_isFDP`, `PaperLib.InformationTheory.exists_not_isFDP`,
  `PaperLib.InformationTheory.exists_isRenyiDP`, `PaperLib.InformationTheory.exists_not_isRenyiDP`:
  positive and negative witnesses.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

open InformationTheory

namespace PaperLib.InformationTheory

/-! ### Hypothesis-testing tradeoff functions -/

section TradeoffDefinition

/-- The hypothesis-testing tradeoff function $T(P, Q)(\alpha)$ of testing $P$ against $Q$ at
significance level $\alpha \in \mathbb{R}$, defined as the infimal Type II error
$1 - \beta_\varphi(Q)$ over all randomized tests $\varphi$ satisfying $\beta_\varphi(P) \le \alpha$.
For $\alpha < 0$ the feasible set is empty, so `sInf ∅ = 0` by real `sInf` convention. -/
noncomputable def tradeoff {X : Type*} [MeasurableSpace X] (P Q : Measure X) (α : ℝ) : ℝ :=
  sInf ((fun φ ↦ 1 - testPower φ Q) '' {φ | IsRandomizedTest φ ∧ testPower φ P ≤ α})

/-- Definitional unfolding of `PaperLib.InformationTheory.tradeoff`. -/
lemma tradeoff_def {X : Type*} [MeasurableSpace X] (P Q : Measure X) (α : ℝ) :
    tradeoff P Q α =
      sInf ((fun φ ↦ 1 - testPower φ Q) '' {φ | IsRandomizedTest φ ∧ testPower φ P ≤ α}) :=
  (rfl)

/-- For $\alpha < 0$, no randomized test satisfies $\beta_\varphi(P) \le \alpha$, so
`tradeoff P Q α = 0`. -/
@[simp, grind =] lemma tradeoff_of_neg {X : Type*} [MeasurableSpace X] (P Q : Measure X)
    {α : ℝ} (hα : α < 0) : tradeoff P Q α = 0 := by
  have hempty : {φ : X → ℝ | IsRandomizedTest φ ∧ testPower φ P ≤ α} = ∅ := by
    ext φ
    simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and, not_le]
    intro hφ
    exact hα.trans_le (hφ.testPower_nonneg P)
  rw [tradeoff_def, hempty, image_empty, Real.sInf_empty]

/-- Under $Q = 0$ and $\alpha \ge 0$, every test has zero power under $Q$ and the zero test is
feasible, so `tradeoff P 0 α = 1`. -/
@[simp, grind =] lemma tradeoff_zero_right {X : Type*} [MeasurableSpace X] (P : Measure X)
    {α : ℝ} (hα : 0 ≤ α) : tradeoff P (0 : Measure X) α = 1 := by
  have himg : ((fun φ : X → ℝ ↦ 1 - testPower φ (0 : Measure X)) ''
      {φ | IsRandomizedTest φ ∧ testPower φ P ≤ α}) = {1} := by
    ext y
    simp only [mem_image, mem_ofPred_eq, testPower_zero_right, sub_zero, mem_singleton_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨_, _, rfl⟩; rfl
    · rintro rfl
      exact ⟨0, ⟨isRandomizedTest_const ⟨le_rfl, zero_le_one⟩, by simpa using hα⟩, rfl⟩
  rw [tradeoff_def, himg, csInf_singleton]

/-- Under $P = 0$, a finite measure $Q$, and $\alpha \ge 0$, every randomized test is feasible under
$P$ and the identically-one test minimizes $1 - \beta_\varphi(Q)$, giving
`tradeoff 0 Q α = 1 - Q.real univ`. -/
@[simp, grind =] lemma tradeoff_zero_left {X : Type*} [MeasurableSpace X] (Q : Measure X)
    [IsFiniteMeasure Q] {α : ℝ} (hα : 0 ≤ α) :
    tradeoff (0 : Measure X) Q α = 1 - Q.real univ := by
  rw [tradeoff_def]
  have hleast : IsLeast
      ((fun φ : X → ℝ ↦ 1 - testPower φ Q) ''
        {φ | IsRandomizedTest φ ∧ testPower φ (0 : Measure X) ≤ α})
      (1 - Q.real univ) := by
    refine ⟨⟨1, ⟨isRandomizedTest_const ⟨zero_le_one, le_rfl⟩, by simp [hα]⟩, by simp⟩, ?_⟩
    rintro _ ⟨φ, ⟨hφ, _⟩, rfl⟩
    have hle : testPower φ Q ≤ Q.real univ := by
      rw [testPower_def]
      exact (integral_mono (hφ.integrable Q) (integrable_const 1) hφ.le_one).trans_eq (by simp)
    linarith
  exact hleast.csInf_eq

end TradeoffDefinition

/-! ### Axiomatic tradeoff functions -/

section TradeoffFunctionAxioms

/-- A function $f : \mathbb{R} \to \mathbb{R}$ is a tradeoff function on $[0, 1]$ if it is convex,
antitone, and continuous on $[0, 1]$ and satisfies $0 \le f(\alpha) \le 1 - \alpha$ for all
$\alpha \in [0, 1]$. -/
def IsTradeoffFunction (f : ℝ → ℝ) : Prop :=
  ConvexOn ℝ (Icc (0 : ℝ) 1) f ∧ AntitoneOn f (Icc (0 : ℝ) 1) ∧
    ContinuousOn f (Icc (0 : ℝ) 1) ∧ ∀ α ∈ Icc (0 : ℝ) 1, 0 ≤ f α ∧ f α ≤ 1 - α

/-- Definitional unfolding of `PaperLib.InformationTheory.IsTradeoffFunction`. -/
lemma isTradeoffFunction_def (f : ℝ → ℝ) :
    IsTradeoffFunction f =
      (ConvexOn ℝ (Icc (0 : ℝ) 1) f ∧ AntitoneOn f (Icc (0 : ℝ) 1) ∧
        ContinuousOn f (Icc (0 : ℝ) 1) ∧ ∀ α ∈ Icc (0 : ℝ) 1, 0 ≤ f α ∧ f α ≤ 1 - α) :=
  (rfl)

/-- Equivalence characterization of `PaperLib.InformationTheory.IsTradeoffFunction`. -/
@[grind =] lemma isTradeoffFunction_iff {f : ℝ → ℝ} :
    IsTradeoffFunction f ↔
      ConvexOn ℝ (Icc (0 : ℝ) 1) f ∧ AntitoneOn f (Icc (0 : ℝ) 1) ∧
        ContinuousOn f (Icc (0 : ℝ) 1) ∧ ∀ α ∈ Icc (0 : ℝ) 1, 0 ≤ f α ∧ f α ≤ 1 - α :=
  (Iff.rfl)

/-- Convexity projection from `PaperLib.InformationTheory.IsTradeoffFunction`. -/
lemma IsTradeoffFunction.convexOn {f : ℝ → ℝ} (hf : IsTradeoffFunction f) :
    ConvexOn ℝ (Icc (0 : ℝ) 1) f := hf.1

/-- Antitonicity projection from `PaperLib.InformationTheory.IsTradeoffFunction`. -/
lemma IsTradeoffFunction.antitoneOn {f : ℝ → ℝ} (hf : IsTradeoffFunction f) :
    AntitoneOn f (Icc (0 : ℝ) 1) := hf.2.1

/-- Continuity projection from `PaperLib.InformationTheory.IsTradeoffFunction`. -/
lemma IsTradeoffFunction.continuousOn {f : ℝ → ℝ} (hf : IsTradeoffFunction f) :
    ContinuousOn f (Icc (0 : ℝ) 1) := hf.2.2.1

/-- Nonnegativity on $[0, 1]$ from `PaperLib.InformationTheory.IsTradeoffFunction`. -/
lemma IsTradeoffFunction.nonneg {f : ℝ → ℝ} (hf : IsTradeoffFunction f)
    {α : ℝ} (hα : α ∈ Icc (0 : ℝ) 1) : 0 ≤ f α := (hf.2.2.2 α hα).1

/-- Upper bound $f(\alpha) \le 1 - \alpha$ on $[0, 1]$ from
`PaperLib.InformationTheory.IsTradeoffFunction`.
-/
lemma IsTradeoffFunction.le_one_sub {f : ℝ → ℝ} (hf : IsTradeoffFunction f)
    {α : ℝ} (hα : α ∈ Icc (0 : ℝ) 1) : f α ≤ 1 - α := (hf.2.2.2 α hα).2

/-- Upper bound $f(\alpha) \le 1$ on $[0, 1]$ from `PaperLib.InformationTheory.IsTradeoffFunction`.
-/
lemma IsTradeoffFunction.le_one {f : ℝ → ℝ} (hf : IsTradeoffFunction f)
    {α : ℝ} (hα : α ∈ Icc (0 : ℝ) 1) : f α ≤ 1 :=
  (hf.le_one_sub hα).trans (sub_le_self 1 hα.1)

/-- Range containment $f(\alpha) \in [0, 1]$ on $[0, 1]$ from
`PaperLib.InformationTheory.IsTradeoffFunction`. -/
lemma IsTradeoffFunction.mem_Icc {f : ℝ → ℝ} (hf : IsTradeoffFunction f)
    {α : ℝ} (hα : α ∈ Icc (0 : ℝ) 1) : f α ∈ Icc (0 : ℝ) 1 :=
  ⟨hf.nonneg hα, hf.le_one hα⟩

/-- Every tradeoff function vanishes at $\alpha = 1$. -/
lemma IsTradeoffFunction.apply_one {f : ℝ → ℝ} (hf : IsTradeoffFunction f) : f 1 = 0 := by
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.mpr zero_le_one
  exact le_antisymm (by simpa using hf.le_one_sub h1) (hf.nonneg h1)

end TradeoffFunctionAxioms

/-! ### $f$-differential privacy and Rényi differential privacy -/

section PrivacyDefinitions

/-- A randomized mechanism $M : (\mathrm{Fin}\,n \to Z) \to \mathrm{Measure}\,Y$ is
$f$-differentially private (`IsFDP f M`) if for all adjacent datasets $S, S'$ and all
$\alpha \in [0, 1]$, $f(\alpha) \le T(M(S), M(S'))(\alpha)$. -/
def IsFDP {Z : Type*} {n : ℕ} {Y : Type*} [MeasurableSpace Y]
    (f : ℝ → ℝ) (M : (Fin n → Z) → Measure Y) : Prop :=
  ∀ ⦃S S' : Fin n → Z⦄, AdjacentDatasets S S' →
    ∀ α ∈ Icc (0 : ℝ) 1, f α ≤ tradeoff (M S) (M S') α

/-- Definitional unfolding of `PaperLib.InformationTheory.IsFDP`. -/
lemma isFDP_def {Z : Type*} {n : ℕ} {Y : Type*} [MeasurableSpace Y]
    (f : ℝ → ℝ) (M : (Fin n → Z) → Measure Y) :
    IsFDP f M = (∀ ⦃S S' : Fin n → Z⦄, AdjacentDatasets S S' →
      ∀ α ∈ Icc (0 : ℝ) 1, f α ≤ tradeoff (M S) (M S') α) := (rfl)

/-- Equivalence characterization of `PaperLib.InformationTheory.IsFDP`. -/
@[grind =] lemma isFDP_iff {Z : Type*} {n : ℕ} {Y : Type*} [MeasurableSpace Y]
    {f : ℝ → ℝ} {M : (Fin n → Z) → Measure Y} :
    IsFDP f M ↔ ∀ ⦃S S' : Fin n → Z⦄, AdjacentDatasets S S' →
      ∀ α ∈ Icc (0 : ℝ) 1, f α ≤ tradeoff (M S) (M S') α := (Iff.rfl)

/-- Pointwise monotonicity of $f$-differential privacy: if $M$ is $f$-DP and $g(\alpha) \le
f(\alpha)$ on $[0, 1]$, then $M$ is $g$-DP. -/
lemma IsFDP.mono {Z : Type*} {n : ℕ} {Y : Type*} [MeasurableSpace Y] {f g : ℝ → ℝ}
    {M : (Fin n → Z) → Measure Y} (hf : IsFDP f M)
    (hle : ∀ α ∈ Icc (0 : ℝ) 1, g α ≤ f α) : IsFDP g M :=
  fun _ _ hAdj α hα ↦ (hle α hα).trans (hf hAdj α hα)

/-- Tradeoff lower bound projection $f(\alpha) \le T(M(S), M(S'))(\alpha)$ from
`PaperLib.InformationTheory.IsFDP`. -/
lemma IsFDP.le_tradeoff {Z : Type*} {n : ℕ} {Y : Type*} [MeasurableSpace Y] {f : ℝ → ℝ}
    {M : (Fin n → Z) → Measure Y} (hf : IsFDP f M) {S S' : Fin n → Z}
    (hAdj : AdjacentDatasets S S') {α : ℝ} (hα : α ∈ Icc (0 : ℝ) 1) :
    f α ≤ tradeoff (M S) (M S') α := hf hAdj α hα

/-- Tradeoff lower bound projection $T(M(S), M(S'))(\alpha) \ge f(\alpha)$ from
`PaperLib.InformationTheory.IsFDP`. -/
lemma IsFDP.tradeoff_ge {Z : Type*} {n : ℕ} {Y : Type*} [MeasurableSpace Y] {f : ℝ → ℝ}
    {M : (Fin n → Z) → Measure Y} (hf : IsFDP f M) {S S' : Fin n → Z}
    (hAdj : AdjacentDatasets S S') {α : ℝ} (hα : α ∈ Icc (0 : ℝ) 1) :
    tradeoff (M S) (M S') α ≥ f α := hf hAdj α hα

/-- Symmetric tradeoff lower bound $f(\alpha) \le T(M(S'), M(S))(\alpha)$ from
`PaperLib.InformationTheory.IsFDP`. -/
lemma IsFDP.le_tradeoff_symm {Z : Type*} {n : ℕ} {Y : Type*} [MeasurableSpace Y] {f : ℝ → ℝ}
    {M : (Fin n → Z) → Measure Y} (hf : IsFDP f M) {S S' : Fin n → Z}
    (hAdj : AdjacentDatasets S S') {α : ℝ} (hα : α ∈ Icc (0 : ℝ) 1) :
    f α ≤ tradeoff (M S') (M S) α := hf hAdj.symm α hα

/-- Test-error lower bound from $f$-differential privacy: for any randomized test $\varphi$ with
$\beta_\varphi(M(S)) \le \alpha$, we have $f(\alpha) \le 1 - \beta_\varphi(M(S'))$. -/
lemma IsFDP.le_one_sub_testPower {Z : Type*} {n : ℕ} {Y : Type*} [MeasurableSpace Y] {f : ℝ → ℝ}
    {M : (Fin n → Z) → Measure Y} [∀ S, IsFiniteMeasure (M S)] (hf : IsFDP f M)
    {S S' : Fin n → Z} (hAdj : AdjacentDatasets S S') {α : ℝ} (hα : α ∈ Icc (0 : ℝ) 1)
    {φ : Y → ℝ} (hφ : IsRandomizedTest φ) (hφP : testPower φ (M S) ≤ α) :
    f α ≤ 1 - testPower φ (M S') := by
  refine (hf.le_tradeoff hAdj hα).trans ?_
  rw [tradeoff_def]
  refine csInf_le ⟨1 - (M S').real univ, ?_⟩ ⟨φ, ⟨hφ, hφP⟩, rfl⟩
  rintro _ ⟨ψ, ⟨hψ, _⟩, rfl⟩
  have hle : testPower ψ (M S') ≤ (M S').real univ := by
    rw [testPower_def]
    exact (integral_mono (hψ.integrable (M S')) (integrable_const 1) hψ.le_one).trans_eq (by simp)
  linarith

/-- A randomized mechanism $M : (\mathrm{Fin}\,n \to Z) \to \mathrm{Measure}\,Y$ is
$(\alpha, \varepsilon)$-Rényi differentially private (`IsRenyiDP α ε M`) if
$D_\alpha(M(S) \Vert M(S')) \le \varepsilon$ for all adjacent datasets $S, S'$. -/
def IsRenyiDP {Z : Type*} {n : ℕ} {Y : Type*} [MeasurableSpace Y]
    (α : ℝ≥0∞) (ε : ℝ) (M : (Fin n → Z) → Measure Y) : Prop :=
  ∀ ⦃S S' : Fin n → Z⦄, AdjacentDatasets S S' → renyiDiv α (M S) (M S') ≤ ENNReal.ofReal ε

/-- Definitional unfolding of `PaperLib.InformationTheory.IsRenyiDP`. -/
lemma isRenyiDP_def {Z : Type*} {n : ℕ} {Y : Type*} [MeasurableSpace Y]
    (α : ℝ≥0∞) (ε : ℝ) (M : (Fin n → Z) → Measure Y) :
    IsRenyiDP α ε M = (∀ ⦃S S' : Fin n → Z⦄, AdjacentDatasets S S' →
      renyiDiv α (M S) (M S') ≤ ENNReal.ofReal ε) := (rfl)

/-- Equivalence characterization of `PaperLib.InformationTheory.IsRenyiDP`. -/
@[grind =] lemma isRenyiDP_iff {Z : Type*} {n : ℕ} {Y : Type*} [MeasurableSpace Y]
    {α : ℝ≥0∞} {ε : ℝ} {M : (Fin n → Z) → Measure Y} :
    IsRenyiDP α ε M ↔ ∀ ⦃S S' : Fin n → Z⦄, AdjacentDatasets S S' →
      renyiDiv α (M S) (M S') ≤ ENNReal.ofReal ε := (Iff.rfl)

/-- Monotonicity of Rényi differential privacy in the divergence budget $\varepsilon$. -/
lemma IsRenyiDP.mono {Z : Type*} {n : ℕ} {Y : Type*} [MeasurableSpace Y] {α : ℝ≥0∞}
    {ε₁ ε₂ : ℝ} {M : (Fin n → Z) → Measure Y} (h : IsRenyiDP α ε₁ M) (hε : ε₁ ≤ ε₂) :
    IsRenyiDP α ε₂ M :=
  fun _ _ hAdj ↦ (h hAdj).trans (ENNReal.ofReal_le_ofReal hε)

/-- Rényi divergence bound projection from `PaperLib.InformationTheory.IsRenyiDP`. -/
lemma IsRenyiDP.renyiDiv_le {Z : Type*} {n : ℕ} {Y : Type*} [MeasurableSpace Y] {α : ℝ≥0∞}
    {ε : ℝ} {M : (Fin n → Z) → Measure Y} (h : IsRenyiDP α ε M) {S S' : Fin n → Z}
    (hAdj : AdjacentDatasets S S') : renyiDiv α (M S) (M S') ≤ ENNReal.ofReal ε :=
  h hAdj

end PrivacyDefinitions

/-! ### Basic tradeoff-function and privacy witnesses -/

section Witnesses

/-- The identity tradeoff function $\alpha \mapsto 1 - \alpha$ satisfies
`PaperLib.InformationTheory.IsTradeoffFunction`. -/
lemma isTradeoffFunction_one_sub : IsTradeoffFunction (fun α : ℝ ↦ 1 - α) := by
  refine ⟨⟨convex_Icc 0 1, fun x _ y _ a b _ _ hab ↦ ?_⟩,
    fun x _ y _ hxy ↦ sub_le_sub_left hxy 1,
    (continuous_const.sub continuous_id).continuousOn, fun α hα ↦ ⟨sub_nonneg.mpr hα.2, le_rfl⟩⟩
  simp only [smul_eq_mul]
  nlinarith

/-- The zero function $\alpha \mapsto 0$ satisfies `PaperLib.InformationTheory.IsTradeoffFunction`.
-/
lemma isTradeoffFunction_zero : IsTradeoffFunction (fun _ : ℝ ↦ (0 : ℝ)) :=
  ⟨convexOn_const 0 (convex_Icc 0 1), antitoneOn_const, continuousOn_const,
    fun _ hα ↦ ⟨le_rfl, sub_nonneg.mpr hα.2⟩⟩

/-- The piecewise-linear function $\alpha \mapsto \max(0, 1 - 2\alpha)$ satisfies
`PaperLib.InformationTheory.IsTradeoffFunction`. -/
lemma isTradeoffFunction_max_zero_one_sub_two_mul :
    IsTradeoffFunction (fun α : ℝ ↦ max 0 (1 - 2 * α)) := by
  have hlin : ConvexOn ℝ (Icc (0 : ℝ) 1) (fun α : ℝ ↦ 1 - 2 * α) :=
    ⟨convex_Icc 0 1, fun x _ y _ a b _ _ hab ↦ by
      simp only [smul_eq_mul]
      nlinarith⟩
  refine ⟨(convexOn_const 0 (convex_Icc 0 1)).sup hlin,
    fun x _ y _ hxy ↦ max_le_max le_rfl (by linarith),
    (continuous_const.max (continuous_const.sub (continuous_const.mul continuous_id))).continuousOn,
    fun α hα ↦ ⟨le_max_left _ _, max_le (sub_nonneg.mpr hα.2) (by linarith [hα.1])⟩⟩

/-- Positive witness for `PaperLib.InformationTheory.IsTradeoffFunction`. -/
lemma exists_isTradeoffFunction : ∃ f : ℝ → ℝ, IsTradeoffFunction f :=
  ⟨fun α ↦ 1 - α, isTradeoffFunction_one_sub⟩

/-- Negative witness for `PaperLib.InformationTheory.IsTradeoffFunction`. -/
lemma exists_not_isTradeoffFunction : ∃ f : ℝ → ℝ, ¬ IsTradeoffFunction f :=
  ⟨fun _ ↦ 2, fun hf ↦ by linarith [hf.apply_one]⟩

/-- Positive witness for `PaperLib.InformationTheory.IsFDP`: any dataset-independent probability
mechanism is $(1 - \alpha)$-differentially private. -/
lemma exists_isFDP :
    ∃ (Z : Type) (n : ℕ) (Y : Type) (_ : MeasurableSpace Y) (f : ℝ → ℝ)
      (M : (Fin n → Z) → Measure Y),
      (∀ S, IsProbabilityMeasure (M S)) ∧ IsTradeoffFunction f ∧ IsFDP f M := by
  refine ⟨Bool, 2, Bool, inferInstance, fun α ↦ 1 - α, fun _ ↦ Measure.dirac true,
    fun _ ↦ inferInstance, isTradeoffFunction_one_sub, fun _ _ _ α hα ↦ ?_⟩
  rw [tradeoff_def]
  refine le_csInf ⟨1, 0, ⟨isRandomizedTest_const ⟨le_rfl, zero_le_one⟩, by simp [hα.1]⟩, by simp⟩ ?_
  rintro _ ⟨φ, ⟨_, hφP⟩, rfl⟩
  linarith

/-- Negative witness for `PaperLib.InformationTheory.IsFDP`: revealing the first coordinate of a
two-sample Boolean dataset fails $(1 - \alpha)$-DP. -/
lemma exists_not_isFDP :
    ∃ (f : ℝ → ℝ) (M : (Fin 2 → Bool) → Measure Bool),
      (∀ S, IsProbabilityMeasure (M S)) ∧ IsTradeoffFunction f ∧ ¬ IsFDP f M := by
  let M : (Fin 2 → Bool) → Measure Bool := fun S ↦ Measure.dirac (S 0)
  refine ⟨fun α ↦ 1 - α, M, fun _ ↦ inferInstance, isTradeoffFunction_one_sub, fun hFDP ↦ ?_⟩
  let S : Fin 2 → Bool := fun _ ↦ false
  let S' : Fin 2 → Bool := Function.update S 0 true
  have hle := hFDP (adjacentDatasets_update S 0 true) (1 / 2) ⟨by norm_num, by norm_num⟩
  let φ : Bool → ℝ := ({true} : Set Bool).indicator 1
  have hφ : IsRandomizedTest φ := isRandomizedTest_indicator_one (MeasurableSet.singleton true)
  have hφP : testPower φ (M S) ≤ 1 / 2 := by
    simp only [M, S, φ, testPower_indicator_one (MeasurableSet.singleton true),
      measureReal_def, Measure.dirac_apply' _ (MeasurableSet.singleton true),
      mem_singleton_iff, Bool.false_eq_true, indicator_of_notMem, not_false_eq_true,
      ENNReal.toReal_zero]
    norm_num
  have hφQ : testPower φ (M S') = 1 := by
    dsimp only [φ]
    rw [testPower_indicator_one (MeasurableSet.singleton true)]
    simp [M, S']
  have htr : tradeoff (M S) (M S') (1 / 2) ≤ 0 := by
    rw [tradeoff_def]
    refine le_trans (csInf_le ⟨0, ?_⟩ ⟨φ, ⟨hφ, hφP⟩, rfl⟩) (by linarith [hφQ])
    rintro _ ⟨ψ, ⟨hψ, _⟩, rfl⟩
    linarith [hψ.testPower_le_one (M S')]
  linarith

/-- Positive witness for `PaperLib.InformationTheory.IsRenyiDP`: any dataset-independent probability
mechanism satisfies $(\alpha, \varepsilon)$-Rényi differential privacy for all $\varepsilon \in
\mathbb{R}$. -/
lemma exists_isRenyiDP (α : ℝ≥0∞) (ε : ℝ) :
    ∃ (Z : Type) (n : ℕ) (Y : Type) (_ : MeasurableSpace Y) (M : (Fin n → Z) → Measure Y),
      (∀ S, IsProbabilityMeasure (M S)) ∧ IsRenyiDP α ε M :=
  ⟨Bool, 2, Bool, inferInstance, fun _ ↦ Measure.dirac true, fun _ ↦ inferInstance,
    fun _ _ _ ↦ by simp⟩

/-- Negative witness for `PaperLib.InformationTheory.IsRenyiDP`: revealing the first coordinate of a
two-sample Boolean dataset fails $(\alpha, \varepsilon)$-Rényi differential privacy for every order
$\alpha \in [0, \infty]$ and budget $\varepsilon \in \mathbb{R}$. -/
lemma exists_not_isRenyiDP (α : ℝ≥0∞) (ε : ℝ) :
    ∃ M : (Fin 2 → Bool) → Measure Bool,
      (∀ S, IsProbabilityMeasure (M S)) ∧ ¬ IsRenyiDP α ε M := by
  let M : (Fin 2 → Bool) → Measure Bool := fun S ↦ Measure.dirac (S 0)
  refine ⟨M, fun _ ↦ inferInstance, fun hRDP ↦ ?_⟩
  let S : Fin 2 → Bool := fun _ ↦ true
  let S' : Fin 2 → Bool := Function.update S 0 false
  have hle := hRDP (adjacentDatasets_update S 0 false)
  have hnot_ac : ¬ Measure.dirac true ≪ Measure.dirac false := by
    intro hac
    have h0 : Measure.dirac true ({true} : Set Bool) = 0 := hac (by simp)
    simp at h0
  have hms : Measure.dirac true ⟂ₘ Measure.dirac false :=
    ⟨{false}, MeasurableSet.singleton false, by simp, by simp⟩
  have htop : renyiDiv α (M S) (M S') = ∞ := by
    change renyiDiv α (Measure.dirac true) (Measure.dirac false) = ∞
    rcases lt_trichotomy α 1 with hlt | rfl | hgt
    · exact (renyiDiv_eq_top_iff_mutuallySingular hlt).mpr hms
    · rw [renyiDiv_one, klDiv_of_not_ac hnot_ac]
    · by_cases hαtop : α = ∞
      · subst hαtop; rw [renyiDiv_top, maxDiv_of_not_ac hnot_ac]
      · have hα_gt : 1 < α.toReal := by
          simpa using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hαtop).2 hgt
        have hH : hellingerIntegral α.toReal (Measure.dirac true) (Measure.dirac false) = ∞ :=
          hellingerIntegral_of_one_lt_of_not_ac hα_gt hnot_ac
        rw [renyiDiv_of_ne (zero_lt_one.trans hgt).ne' hgt.ne' hαtop, hH, ENNReal.log_top]
        have hinv_pos : 0 < (α.toReal - 1)⁻¹ := inv_pos.mpr (sub_pos.mpr hα_gt)
        rw [EReal.coe_mul_top_of_pos hinv_pos, EReal.toENNReal_top]
  rw [htop] at hle
  exact not_le_of_gt ENNReal.ofReal_lt_top hle

end Witnesses

end PaperLib.InformationTheory
