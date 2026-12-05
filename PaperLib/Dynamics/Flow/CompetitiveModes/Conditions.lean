module

public import PaperLib.Dynamics.Flow.CompetitiveModes.Defs
public import PaperLib.Dynamics.Topological.FlowMixing
public import Mathlib.Analysis.Normed.Group.AddCircle

import Mathlib.Topology.Order.IntermediateValue

/-!
# Competitive Modes Conditions, Devaney Chaos for Flows, and Canonical Benchmarks

Under standard Lean axioms, the four competitive modes conditions (Yu 2006;
Yao–Yu–Essex–Davison 2006; Bhatt–Van Gorder 2018), Devaney chaos for continuous real
flows on pseudometric spaces, the canonical open `PaperLib.Dynamics.CompetitiveModesChaosConjecture`
predicate with conditional obstructions and compactness limits, and concrete benchmarks separating
regular and chaotic regimes (the 2D harmonic oscillator and the 3D Lorenz vector field).

## Main definitions

- `PaperLib.Dynamics.IsCompetitivePairAt`, `PaperLib.Dynamics.IsNearlyCompetitivePairAt`:
  exact and `ε`-nearly competitive mode pairs.
- `PaperLib.Dynamics.competitiveLocus`, `PaperLib.Dynamics.positiveCompetitiveSet`:
  competitive alignment loci and positive competitive regions.
- `PaperLib.Dynamics.HasNonconstModeFreqOn`, `PaperLib.Dynamics.HasNonconstModeFreq`,
  `PaperLib.Dynamics.HasNonconstModeForcing`, `PaperLib.Dynamics.HasStateDependentModeForcing`,
  `PaperLib.Dynamics.pureClockForcing`: Conditions (3)–(4) and pure-clock separation witness.
- `PaperLib.Dynamics.MeetsCompetitiveModesOn`, `PaperLib.Dynamics.MeetsNearlyCompetitiveModesOn`,
  `PaperLib.Dynamics.MeetsNonautCompetitiveModesAlong`: combined four-condition predicates.
- `PaperLib.Dynamics.HasSensitiveDependenceFlow`, `PaperLib.Dynamics.IsDevaneyChaoticFlow`,
  `PaperLib.Dynamics.CompetitiveModesChaosConjecture`: Devaney chaos for continuous real flows
  and the competitive modes chaos conjecture.
- `PaperLib.Dynamics.harmonic2DField`, `PaperLib.Dynamics.harmonic2DFreq`,
  `PaperLib.Dynamics.lorenzField`, `PaperLib.Dynamics.lorenzFreq`,
  `PaperLib.Dynamics.lorenzForcing`: 2D harmonic oscillator and 3D Lorenz benchmarks.

## Main results

- **Competitive pairs & alignment loci**:
  `PaperLib.Dynamics.isNearlyCompetitivePairAt_zero_iff`,
  `PaperLib.Dynamics.exists_isCompetitivePairAt_iff_modeAlignmentPairs`,
  `PaperLib.Dynamics.isCompetitivePairAt_iff_mem_inter`,
  `PaperLib.Dynamics.isClosed_competitiveLocus`,
  `PaperLib.Dynamics.isOpen_positiveCompetitiveSet`,
  `PaperLib.Dynamics.exists_mem_competitiveLocus_Icc`.
- **Conditions (3)–(4) & combined four-condition predicates**:
  `PaperLib.Dynamics.HasStateDependentModeForcing.hasNonconstModeForcing`,
  `PaperLib.Dynamics.hasNonconstModeForcing_pureClockForcing`,
  `PaperLib.Dynamics.not_hasStateDependentModeForcing_pureClockForcing`,
  `PaperLib.Dynamics.meetsNearlyCompetitiveModesOn_zero_iff`,
  `PaperLib.Dynamics.MeetsNonautCompetitiveModesAlong.meetsCompetitiveModesOn_range`.
- **Devaney chaos for flows & open conjecture**:
  `PaperLib.Dynamics.hasSensitiveDependenceFlow_rescale_iff`,
  `PaperLib.Dynamics.isDevaneyChaoticFlow_rescale_iff`,
  `PaperLib.Dynamics.not_hasSensitiveDependenceFlow_of_nonexpanding`,
  `PaperLib.Dynamics.not_isDevaneyChaoticFlow_of_nonexpanding`,
  `PaperLib.Dynamics.not_isDevaneyChaoticFlow_id`,
  `PaperLib.Dynamics.dense_periodic_addCircleFlow`,
  `PaperLib.Dynamics.not_hasSensitiveDependenceFlow_addCircleFlow`,
  `PaperLib.Dynamics.not_isDevaneyChaoticFlow_addCircleFlow`,
  `PaperLib.Dynamics.CompetitiveModesChaosConjecture.two_le_dim`,
  `PaperLib.Dynamics.CompetitiveModesChaosConjecture.not_chaotic_of_const_freqOn`,
  `PaperLib.Dynamics.CompetitiveModesChaosConjecture.not_chaotic_of_const_forcing`,
  `PaperLib.Dynamics.CompetitiveModesChaosConjecture.exists_competitiveLocus_of_continuous`.
- **Canonical benchmarks**:
  `PaperLib.Dynamics.isOscillatorDecomp_harmonic2DField`,
  `PaperLib.Dynamics.isCompetitivePairAt_harmonic2DFreq`,
  `PaperLib.Dynamics.not_hasNonconstModeFreq_harmonic2DFreq`,
  `PaperLib.Dynamics.not_hasNonconstModeForcing_zero`,
  `PaperLib.Dynamics.not_meetsNearlyCompetitiveModesOn_harmonic2D`,
  `PaperLib.Dynamics.not_meetsCompetitiveModesOn_harmonic2D`,
  `PaperLib.Dynamics.divergence_lorenzField`,
  `PaperLib.Dynamics.isOscillatorDecomp_lorenzField`,
  `PaperLib.Dynamics.meetsCompetitiveModesOn_lorenz_of_ne_zero`,
  `PaperLib.Dynamics.isCompetitivePairAt_lorenz_classic`,
  `PaperLib.Dynamics.meetsCompetitiveModesOn_lorenz_classic`.

## References

- P. Yu, *Edited Series on Advances in Nonlinear Science and Complexity* **1** (2006), 1–125.
- W. Yao, P. Yu, C. Essex, and M. Davison, *Competitive modes and their application*,
  International Journal of Bifurcation and Chaos **16** (2006), 497–522.
  DOI: `10.1142/s0218127406014976`.
- R. A. Van Gorder, *Emergence of chaotic regimes in the generalized Lorenz canonical form: a
  competitive modes analysis*, Nonlinear Dynamics **62** (2010), 427–436.
  DOI: `10.1007/s11071-010-9917-x`.
- S. R. Choudhury and R. A. Van Gorder, *Competitive modes as reliable predictors of chaos versus
  hyperchaos and as geometric mappings accurately delimiting attractors*, Nonlinear Dynamics **69**
  (2012), 2255–2267. DOI: `10.1007/s11071-012-0424-0`.
- A. Bhatt and R. A. Van Gorder, *Competitive modes for non-autonomous dynamical systems*,
  Nonlinear Dynamics **93** (2018), 641–655. DOI: `10.1007/s11071-018-4388-6`.
- R. L. Devaney, *An Introduction to Chaotic Dynamical Systems*, 2nd ed., CRC Press, 2018
  (orig. 1989). DOI: `10.4324/9780429502309`.
- E. N. Lorenz, *Deterministic Nonperiodic Flow*, Journal of the Atmospheric Sciences **20** (1963),
  130–141. DOI: `10.1175/1520-0469(1963)020<0130:dnf>2.0.co;2`.
- P. Oprocha, *Relations between distributional and Devaney chaos*, Chaos **16** (2006), 033112.
  DOI: `10.1063/1.2225513`.
-/

public section

namespace PaperLib.Dynamics

open Filter Set Topology
open _root_.Dynamics
open scoped NNReal

/-! ### Competitive mode pairs and alignment loci -/

section CompetitivePairs

variable {m : ℕ} {α : Type*}

/-- Exact competitive mode pair `(i, j)` for mode-frequency family `g : Fin m → α → ℝ` at `x`:
distinct indices `i ≠ j` whose frequencies align positively (`g i x = g j x` and `0 < g i x`). -/
@[expose] def IsCompetitivePairAt (g : Fin m → α → ℝ) (x : α) (i j : Fin m) : Prop :=
  i ≠ j ∧ g i x = g j x ∧ 0 < g i x

/-- Definitional equality for `PaperLib.Dynamics.IsCompetitivePairAt`. -/
theorem isCompetitivePairAt_def (g : Fin m → α → ℝ) (x : α) (i j : Fin m) :
    IsCompetitivePairAt g x i j = (i ≠ j ∧ g i x = g j x ∧ 0 < g i x) := rfl

/-- Equivalence characterization of `PaperLib.Dynamics.IsCompetitivePairAt`. -/
@[grind =] theorem isCompetitivePairAt_iff {g : Fin m → α → ℝ} {x : α} {i j : Fin m} :
    IsCompetitivePairAt g x i j ↔ i ≠ j ∧ g i x = g j x ∧ 0 < g i x := Iff.rfl

/-- No mode forms a competitive pair with itself. -/
theorem not_isCompetitivePairAt_self (g : Fin m → α → ℝ) (x : α) (i : Fin m) :
    ¬ IsCompetitivePairAt g x i i :=
  fun h ↦ h.1 rfl

/-- Existence of a competitive mode pair forces dimension `2 ≤ m`. -/
theorem IsCompetitivePairAt.two_le {g : Fin m → α → ℝ} {x : α} {i j : Fin m}
    (h : IsCompetitivePairAt g x i j) : 2 ≤ m := by
  have hne : i.val ≠ j.val := Fin.val_ne_of_ne h.1
  omega

/-- Symmetry of `PaperLib.Dynamics.IsCompetitivePairAt` in `(i, j)`. -/
theorem IsCompetitivePairAt.symm {g : Fin m → α → ℝ} {x : α} {i j : Fin m}
    (h : IsCompetitivePairAt g x i j) : IsCompetitivePairAt g x j i :=
  ⟨h.1.symm, h.2.1.symm, h.2.1 ▸ h.2.2⟩

/-- Symmetric equivalence for `PaperLib.Dynamics.IsCompetitivePairAt`. -/
theorem isCompetitivePairAt_comm {g : Fin m → α → ℝ} {x : α} {i j : Fin m} :
    IsCompetitivePairAt g x i j ↔ IsCompetitivePairAt g x j i :=
  ⟨IsCompetitivePairAt.symm, IsCompetitivePairAt.symm⟩

/-- Reduction of competitive pair existence to strictly ordered index pairs
`modeAlignmentPairs m`. -/
theorem exists_isCompetitivePairAt_iff_modeAlignmentPairs (g : Fin m → α → ℝ) (x : α) :
    (∃ i j : Fin m, IsCompetitivePairAt g x i j) ↔
      ∃ p ∈ modeAlignmentPairs m, IsCompetitivePairAt g x p.1 p.2 := by
  constructor
  · rintro ⟨i, j, hij⟩
    rcases lt_or_gt_of_ne hij.1 with hlt | hgt
    · exact ⟨(i, j), mem_modeAlignmentPairs.mpr hlt, hij⟩
    · exact ⟨(j, i), mem_modeAlignmentPairs.mpr hgt, hij.symm⟩
  · rintro ⟨⟨i, j⟩, _, hij⟩
    exact ⟨i, j, hij⟩

/-- `ε`-nearly competitive mode pair `(i, j)` for `g` at `x`: `i ≠ j`, `|g i x - g j x| ≤ ε`,
`0 < g i x`, and `0 < g j x`. -/
@[expose] def IsNearlyCompetitivePairAt (g : Fin m → α → ℝ) (ε : ℝ) (x : α) (i j : Fin m) : Prop :=
  i ≠ j ∧ |g i x - g j x| ≤ ε ∧ 0 < g i x ∧ 0 < g j x

/-- Definitional equality for `PaperLib.Dynamics.IsNearlyCompetitivePairAt`. -/
theorem isNearlyCompetitivePairAt_def (g : Fin m → α → ℝ) (ε : ℝ) (x : α) (i j : Fin m) :
    IsNearlyCompetitivePairAt g ε x i j =
      (i ≠ j ∧ |g i x - g j x| ≤ ε ∧ 0 < g i x ∧ 0 < g j x) := rfl

/-- Equivalence characterization of `PaperLib.Dynamics.IsNearlyCompetitivePairAt`. -/
@[grind =] theorem isNearlyCompetitivePairAt_iff {g : Fin m → α → ℝ} {ε : ℝ} {x : α}
    {i j : Fin m} :
    IsNearlyCompetitivePairAt g ε x i j ↔
      i ≠ j ∧ |g i x - g j x| ≤ ε ∧ 0 < g i x ∧ 0 < g j x := Iff.rfl

/-- No mode forms a nearly competitive pair with itself. -/
theorem not_isNearlyCompetitivePairAt_self (g : Fin m → α → ℝ) (ε : ℝ) (x : α) (i : Fin m) :
    ¬ IsNearlyCompetitivePairAt g ε x i i :=
  fun h ↦ h.1 rfl

/-- Existence of an `ε`-nearly competitive pair forces dimension `2 ≤ m`. -/
theorem IsNearlyCompetitivePairAt.two_le {g : Fin m → α → ℝ} {ε : ℝ} {x : α} {i j : Fin m}
    (h : IsNearlyCompetitivePairAt g ε x i j) : 2 ≤ m := by
  have hne : i.val ≠ j.val := Fin.val_ne_of_ne h.1
  omega

/-- Any tolerance `ε` admitting an `ε`-nearly competitive pair satisfies `0 ≤ ε`. -/
theorem IsNearlyCompetitivePairAt.nonneg {g : Fin m → α → ℝ} {ε : ℝ} {x : α} {i j : Fin m}
    (h : IsNearlyCompetitivePairAt g ε x i j) : 0 ≤ ε :=
  (abs_nonneg _).trans h.2.1

/-- Symmetry of `PaperLib.Dynamics.IsNearlyCompetitivePairAt` in `(i, j)`. -/
theorem IsNearlyCompetitivePairAt.symm {g : Fin m → α → ℝ} {ε : ℝ} {x : α} {i j : Fin m}
    (h : IsNearlyCompetitivePairAt g ε x i j) : IsNearlyCompetitivePairAt g ε x j i :=
  ⟨h.1.symm, abs_sub_comm (g j x) (g i x) ▸ h.2.1, h.2.2.2, h.2.2.1⟩

/-- Symmetric equivalence for `PaperLib.Dynamics.IsNearlyCompetitivePairAt`. -/
theorem isNearlyCompetitivePairAt_comm {g : Fin m → α → ℝ} {ε : ℝ} {x : α} {i j : Fin m} :
    IsNearlyCompetitivePairAt g ε x i j ↔ IsNearlyCompetitivePairAt g ε x j i :=
  ⟨IsNearlyCompetitivePairAt.symm, IsNearlyCompetitivePairAt.symm⟩

/-- Monotonicity of `PaperLib.Dynamics.IsNearlyCompetitivePairAt` in the tolerance `ε`. -/
theorem IsNearlyCompetitivePairAt.mono {g : Fin m → α → ℝ} {ε₁ ε₂ : ℝ} {x : α} {i j : Fin m}
    (hε : ε₁ ≤ ε₂) (h : IsNearlyCompetitivePairAt g ε₁ x i j) :
    IsNearlyCompetitivePairAt g ε₂ x i j :=
  ⟨h.1, h.2.1.trans hε, h.2.2⟩

/-- At tolerance `ε = 0`, near-competitiveness coincides with exact competitiveness. -/
theorem isNearlyCompetitivePairAt_zero_iff {g : Fin m → α → ℝ} {x : α} {i j : Fin m} :
    IsNearlyCompetitivePairAt g 0 x i j ↔ IsCompetitivePairAt g x i j := by
  simp only [isNearlyCompetitivePairAt_iff, isCompetitivePairAt_iff, abs_nonpos_iff, sub_eq_zero]
  exact ⟨fun ⟨hij, heq, hgi, _⟩ ↦ ⟨hij, heq, hgi⟩,
    fun ⟨hij, heq, hgi⟩ ↦ ⟨hij, heq, hgi, heq ▸ hgi⟩⟩

/-- Every exact competitive pair is `ε`-nearly competitive for any `ε ≥ 0`. -/
theorem IsCompetitivePairAt.isNearlyCompetitivePairAt {g : Fin m → α → ℝ} {ε : ℝ} {x : α}
    {i j : Fin m} (hε : 0 ≤ ε) (h : IsCompetitivePairAt g x i j) :
    IsNearlyCompetitivePairAt g ε x i j :=
  (isNearlyCompetitivePairAt_zero_iff.mpr h).mono hε

/-- Competitive alignment locus `{x | g i x - g j x = 0}` for mode pair `(i, j)`. -/
@[expose] def competitiveLocus (g : Fin m → α → ℝ) (i j : Fin m) : Set α := {x | g i x - g j x = 0}

/-- Definitional equality for `PaperLib.Dynamics.competitiveLocus`. -/
theorem competitiveLocus_def (g : Fin m → α → ℝ) (i j : Fin m) :
    competitiveLocus g i j = {x | g i x - g j x = 0} := rfl

/-- Membership characterization for `PaperLib.Dynamics.competitiveLocus`. -/
@[simp, grind =] theorem mem_competitiveLocus {g : Fin m → α → ℝ} {i j : Fin m} {x : α} :
    x ∈ competitiveLocus g i j ↔ g i x - g j x = 0 := Iff.rfl

/-- Symmetry of `PaperLib.Dynamics.competitiveLocus` in `(i, j)`. -/
theorem competitiveLocus_comm (g : Fin m → α → ℝ) (i j : Fin m) :
    competitiveLocus g i j = competitiveLocus g j i := by ext x; simp [sub_eq_zero, eq_comm]

/-- Diagonal alignment locus `competitiveLocus g i i = Set.univ`. -/
@[simp] theorem competitiveLocus_self (g : Fin m → α → ℝ) (i : Fin m) :
    competitiveLocus g i i = Set.univ := by ext x; simp

/-- Positive competitive region `{x | 0 < g i x ∧ 0 < g j x}` for mode pair `(i, j)`. -/
@[expose] def positiveCompetitiveSet (g : Fin m → α → ℝ) (i j : Fin m) : Set α :=
  {x | 0 < g i x ∧ 0 < g j x}

/-- Definitional equality for `PaperLib.Dynamics.positiveCompetitiveSet`. -/
theorem positiveCompetitiveSet_def (g : Fin m → α → ℝ) (i j : Fin m) :
    positiveCompetitiveSet g i j = {x | 0 < g i x ∧ 0 < g j x} := rfl

/-- Membership characterization for `PaperLib.Dynamics.positiveCompetitiveSet`. -/
@[simp, grind =] theorem mem_positiveCompetitiveSet {g : Fin m → α → ℝ} {i j : Fin m} {x : α} :
    x ∈ positiveCompetitiveSet g i j ↔ 0 < g i x ∧ 0 < g j x := Iff.rfl

/-- Symmetry of `PaperLib.Dynamics.positiveCompetitiveSet` in `(i, j)`. -/
theorem positiveCompetitiveSet_comm (g : Fin m → α → ℝ) (i j : Fin m) :
    positiveCompetitiveSet g i j = positiveCompetitiveSet g j i := by ext x; simp [and_comm]

/-- Geometric characterization: `(i, j)` is competitive at `x` iff `i ≠ j` and `x` lies in
`competitiveLocus g i j ∩ positiveCompetitiveSet g i j`. -/
theorem isCompetitivePairAt_iff_mem_inter {g : Fin m → α → ℝ} {x : α} {i j : Fin m} :
    IsCompetitivePairAt g x i j ↔
      i ≠ j ∧ x ∈ competitiveLocus g i j ∩ positiveCompetitiveSet g i j := by
  simp only [isCompetitivePairAt_iff, mem_inter_iff, mem_competitiveLocus,
    mem_positiveCompetitiveSet, sub_eq_zero]
  exact ⟨fun ⟨hij, heq, hgi⟩ ↦ ⟨hij, heq, hgi, heq ▸ hgi⟩,
    fun ⟨hij, heq, hgi, _⟩ ↦ ⟨hij, heq, hgi⟩⟩

/-- When `g i` and `g j` are continuous, `competitiveLocus g i j` is closed. -/
theorem isClosed_competitiveLocus [TopologicalSpace α] {g : Fin m → α → ℝ} {i j : Fin m}
    (hgi : Continuous (g i)) (hgj : Continuous (g j)) :
    IsClosed (competitiveLocus g i j) :=
  isClosed_eq (hgi.sub hgj) continuous_const

/-- When `g i` and `g j` are continuous, `positiveCompetitiveSet g i j` is open. -/
theorem isOpen_positiveCompetitiveSet [TopologicalSpace α] {g : Fin m → α → ℝ} {i j : Fin m}
    (hgi : Continuous (g i)) (hgj : Continuous (g j)) :
    IsOpen (positiveCompetitiveSet g i j) :=
  (isOpen_lt continuous_const hgi).inter (isOpen_lt continuous_const hgj)

/-- Intermediate-value crossing criterion: if `t ↦ g i (γ t)` and `t ↦ g j (γ t)` are continuous
on `[a, b]` (`a ≤ b`) and `g i (γ t) - g j (γ t)` changes sign from `≤ 0` at `a` to `≥ 0` at `b`,
then `γ` intersects `competitiveLocus g i j` at some `t ∈ [a, b]`. -/
theorem exists_mem_competitiveLocus_Icc {g : Fin m → α → ℝ} {γ : ℝ → α} {i j : Fin m}
    {a b : ℝ} (hab : a ≤ b)
    (hgi : ContinuousOn (fun t ↦ g i (γ t)) (Set.Icc a b))
    (hgj : ContinuousOn (fun t ↦ g j (γ t)) (Set.Icc a b))
    (ha : g i (γ a) - g j (γ a) ≤ 0) (hb : 0 ≤ g i (γ b) - g j (γ b)) :
    ∃ t ∈ Set.Icc a b, γ t ∈ competitiveLocus g i j :=
  intermediate_value_Icc hab (hgi.sub hgj) ⟨ha, hb⟩

end CompetitivePairs

/-! ### Competitive modes Conditions (3)–(4) and combined predicates -/

section FourConditions

variable {m n : ℕ} {α : Type*}

/-- Condition (3) on a set `S`: at least one mode frequency `g i` takes two distinct values on
`S`. -/
@[expose] def HasNonconstModeFreqOn (g : Fin m → α → ℝ) (S : Set α) : Prop :=
  ∃ i : Fin m, ∃ x ∈ S, ∃ y ∈ S, g i x ≠ g i y

/-- Definitional equality for `PaperLib.Dynamics.HasNonconstModeFreqOn`. -/
theorem hasNonconstModeFreqOn_def (g : Fin m → α → ℝ) (S : Set α) :
    HasNonconstModeFreqOn g S = (∃ i : Fin m, ∃ x ∈ S, ∃ y ∈ S, g i x ≠ g i y) := rfl

/-- Equivalence characterization of `PaperLib.Dynamics.HasNonconstModeFreqOn`. -/
theorem hasNonconstModeFreqOn_iff {g : Fin m → α → ℝ} {S : Set α} :
    HasNonconstModeFreqOn g S ↔ ∃ i : Fin m, ∃ x ∈ S, ∃ y ∈ S, g i x ≠ g i y := Iff.rfl

/-- Monotonicity of `PaperLib.Dynamics.HasNonconstModeFreqOn` under subset inclusion. -/
theorem HasNonconstModeFreqOn.mono {g : Fin m → α → ℝ} {S₁ S₂ : Set α} (hS : S₁ ⊆ S₂)
    (h : HasNonconstModeFreqOn g S₁) : HasNonconstModeFreqOn g S₂ := by
  rcases h with ⟨i, x, hx, y, hy, hne⟩; exact ⟨i, x, hS hx, y, hS hy, hne⟩

/-- Global Condition (3): at least one mode frequency `g i` is nonconstant on `α`. -/
@[expose] def HasNonconstModeFreq (g : Fin m → α → ℝ) : Prop := ∃ i x y, g i x ≠ g i y

/-- Definitional equality for `PaperLib.Dynamics.HasNonconstModeFreq`. -/
theorem hasNonconstModeFreq_def (g : Fin m → α → ℝ) :
    HasNonconstModeFreq g = (∃ i x y, g i x ≠ g i y) := rfl

/-- Equivalence characterization of `PaperLib.Dynamics.HasNonconstModeFreq`. -/
theorem hasNonconstModeFreq_iff {g : Fin m → α → ℝ} :
    HasNonconstModeFreq g ↔ ∃ i x y, g i x ≠ g i y := Iff.rfl

/-- `HasNonconstModeFreqOn g Set.univ` is equivalent to `HasNonconstModeFreq g`. -/
theorem hasNonconstModeFreqOn_univ_iff {g : Fin m → α → ℝ} :
    HasNonconstModeFreqOn g Set.univ ↔ HasNonconstModeFreq g := by
  simp [hasNonconstModeFreqOn_iff, hasNonconstModeFreq_iff]

/-- Nonconstancy of `g` on any subset `S` implies global `HasNonconstModeFreq g`. -/
theorem HasNonconstModeFreqOn.hasNonconstModeFreq {g : Fin m → α → ℝ} {S : Set α}
    (h : HasNonconstModeFreqOn g S) : HasNonconstModeFreq g := by
  rcases h with ⟨i, x, _, y, _, hne⟩; exact ⟨i, x, y, hne⟩

/-- Autonomous Condition (4): at least one mode-forcing function `h i` is nonconstant on
`Fin m → ℝ`. -/
@[expose] def HasNonconstModeForcing (h : Fin m → (Fin m → ℝ) → ℝ) : Prop := ∃ i x y, h i x ≠ h i y

/-- Definitional equality for `PaperLib.Dynamics.HasNonconstModeForcing`. -/
theorem hasNonconstModeForcing_def (h : Fin m → (Fin m → ℝ) → ℝ) :
    HasNonconstModeForcing h = (∃ i x y, h i x ≠ h i y) := rfl

/-- Equivalence characterization of `PaperLib.Dynamics.HasNonconstModeForcing`. -/
theorem hasNonconstModeForcing_iff {h : Fin m → (Fin m → ℝ) → ℝ} :
    HasNonconstModeForcing h ↔ ∃ i x y, h i x ≠ h i y := Iff.rfl

/-- Non-autonomous Condition (4) for a clock-suspended system on `Fin (n + 1) → ℝ`: at some fixed
time `t`, some forcing component `h i` varies genuinely with the spatial state `x : Fin n → ℝ`. -/
@[expose] def HasStateDependentModeForcing (h : Fin (n + 1) → (Fin (n + 1) → ℝ) → ℝ) : Prop :=
  ∃ (i : Fin (n + 1)) (t : ℝ) (x y : Fin n → ℝ), h i (Fin.snoc x t) ≠ h i (Fin.snoc y t)

/-- Definitional equality for `PaperLib.Dynamics.HasStateDependentModeForcing`. -/
theorem hasStateDependentModeForcing_def (h : Fin (n + 1) → (Fin (n + 1) → ℝ) → ℝ) :
    HasStateDependentModeForcing h =
      (∃ (i : Fin (n + 1)) (t : ℝ) (x y : Fin n → ℝ),
        h i (Fin.snoc x t) ≠ h i (Fin.snoc y t)) := rfl

/-- Equivalence characterization of `PaperLib.Dynamics.HasStateDependentModeForcing`. -/
theorem hasStateDependentModeForcing_iff
    {h : Fin (n + 1) → (Fin (n + 1) → ℝ) → ℝ} :
    HasStateDependentModeForcing h ↔
      ∃ (i : Fin (n + 1)) (t : ℝ) (x y : Fin n → ℝ),
        h i (Fin.snoc x t) ≠ h i (Fin.snoc y t) := Iff.rfl

/-- State-dependent mode forcing implies nonconstant mode forcing on `Fin (n + 1) → ℝ`. -/
theorem HasStateDependentModeForcing.hasNonconstModeForcing
    {h : Fin (n + 1) → (Fin (n + 1) → ℝ) → ℝ} (hh : HasStateDependentModeForcing h) :
    HasNonconstModeForcing h := by
  rcases hh with ⟨i, t, x, y, hne⟩; exact ⟨i, Fin.snoc x t, Fin.snoc y t, hne⟩

/-- Purely time-dependent mode-forcing witness on `Fin (n + 1) → ℝ`, separating
`HasNonconstModeForcing` from `HasStateDependentModeForcing`. -/
@[expose] def pureClockForcing (n : ℕ) (i : Fin (n + 1)) (y : Fin (n + 1) → ℝ) : ℝ :=
  if i = 0 then y (Fin.last n) else 0

/-- Definitional equality for `PaperLib.Dynamics.pureClockForcing`. -/
theorem pureClockForcing_def (n : ℕ) (i : Fin (n + 1)) (y : Fin (n + 1) → ℝ) :
    pureClockForcing n i y = if i = 0 then y (Fin.last n) else 0 := rfl

/-- Pointwise evaluation of `PaperLib.Dynamics.pureClockForcing`. -/
@[simp, grind =] theorem pureClockForcing_apply (n : ℕ) (i : Fin (n + 1)) (y : Fin (n + 1) → ℝ) :
    pureClockForcing n i y = if i = 0 then y (Fin.last n) else 0 := rfl

/-- `pureClockForcing n` satisfies `HasNonconstModeForcing`. -/
theorem hasNonconstModeForcing_pureClockForcing (n : ℕ) :
    HasNonconstModeForcing (pureClockForcing n) := ⟨0, Fin.snoc 0 0, Fin.snoc 0 1, by simp⟩

/-- `pureClockForcing n` fails `HasStateDependentModeForcing` because at every fixed time `t` it is
constant in the spatial state `x : Fin n → ℝ`. -/
theorem not_hasStateDependentModeForcing_pureClockForcing (n : ℕ) :
    ¬ HasStateDependentModeForcing (pureClockForcing n) := by
  rintro ⟨i, t, x, y, hne⟩; exact hne (by simp [pureClockForcing])

/-- Combined exact competitive modes Conditions (1)–(4) on a subset `S ⊆ Fin m → ℝ`. -/
@[expose] def MeetsCompetitiveModesOn (g h : Fin m → (Fin m → ℝ) → ℝ)
    (S : Set (Fin m → ℝ)) : Prop :=
  2 ≤ m ∧ (∃ x ∈ S, ∃ i j, IsCompetitivePairAt g x i j) ∧
    HasNonconstModeFreqOn g S ∧ HasNonconstModeForcing h

/-- Definitional equality for `PaperLib.Dynamics.MeetsCompetitiveModesOn`. -/
theorem meetsCompetitiveModesOn_def (g h : Fin m → (Fin m → ℝ) → ℝ) (S : Set (Fin m → ℝ)) :
    MeetsCompetitiveModesOn g h S =
      (2 ≤ m ∧ (∃ x ∈ S, ∃ i j, IsCompetitivePairAt g x i j) ∧
        HasNonconstModeFreqOn g S ∧ HasNonconstModeForcing h) := rfl

/-- Equivalence characterization of `PaperLib.Dynamics.MeetsCompetitiveModesOn`. -/
theorem meetsCompetitiveModesOn_iff {g h : Fin m → (Fin m → ℝ) → ℝ}
    {S : Set (Fin m → ℝ)} :
    MeetsCompetitiveModesOn g h S ↔
      2 ≤ m ∧ (∃ x ∈ S, ∃ i j, IsCompetitivePairAt g x i j) ∧
        HasNonconstModeFreqOn g S ∧ HasNonconstModeForcing h := Iff.rfl

/-- Combined `ε`-nearly competitive modes Conditions (1)–(4) on a subset `S ⊆ Fin m → ℝ`. -/
@[expose] def MeetsNearlyCompetitiveModesOn (g h : Fin m → (Fin m → ℝ) → ℝ) (ε : ℝ)
    (S : Set (Fin m → ℝ)) : Prop :=
  2 ≤ m ∧ (∃ x ∈ S, ∃ i j, IsNearlyCompetitivePairAt g ε x i j) ∧
    HasNonconstModeFreqOn g S ∧ HasNonconstModeForcing h

/-- Definitional equality for `PaperLib.Dynamics.MeetsNearlyCompetitiveModesOn`. -/
theorem meetsNearlyCompetitiveModesOn_def (g h : Fin m → (Fin m → ℝ) → ℝ) (ε : ℝ)
    (S : Set (Fin m → ℝ)) :
    MeetsNearlyCompetitiveModesOn g h ε S =
      (2 ≤ m ∧ (∃ x ∈ S, ∃ i j, IsNearlyCompetitivePairAt g ε x i j) ∧
        HasNonconstModeFreqOn g S ∧ HasNonconstModeForcing h) := rfl

/-- Equivalence characterization of `PaperLib.Dynamics.MeetsNearlyCompetitiveModesOn`. -/
theorem meetsNearlyCompetitiveModesOn_iff {g h : Fin m → (Fin m → ℝ) → ℝ} {ε : ℝ}
    {S : Set (Fin m → ℝ)} :
    MeetsNearlyCompetitiveModesOn g h ε S ↔
      2 ≤ m ∧ (∃ x ∈ S, ∃ i j, IsNearlyCompetitivePairAt g ε x i j) ∧
        HasNonconstModeFreqOn g S ∧ HasNonconstModeForcing h := Iff.rfl

/-- At `ε = 0`, `MeetsNearlyCompetitiveModesOn` coincides with `MeetsCompetitiveModesOn`. -/
theorem meetsNearlyCompetitiveModesOn_zero_iff {g h : Fin m → (Fin m → ℝ) → ℝ}
    {S : Set (Fin m → ℝ)} :
    MeetsNearlyCompetitiveModesOn g h 0 S ↔ MeetsCompetitiveModesOn g h S := by
  simp only [meetsNearlyCompetitiveModesOn_iff, meetsCompetitiveModesOn_iff,
    isNearlyCompetitivePairAt_zero_iff]

/-- Exact competitive modes on `S` imply `ε`-nearly competitive modes on `S` for every `ε ≥ 0`. -/
theorem MeetsCompetitiveModesOn.meetsNearlyCompetitiveModesOn {g h : Fin m → (Fin m → ℝ) → ℝ}
    {S : Set (Fin m → ℝ)} {ε : ℝ} (hε : 0 ≤ ε) (hm : MeetsCompetitiveModesOn g h S) :
    MeetsNearlyCompetitiveModesOn g h ε S := by
  rcases hm with ⟨h1, ⟨x, hx, i, j, h2⟩, h3, h4⟩
  exact ⟨h1, ⟨x, hx, i, j, h2.isNearlyCompetitivePairAt hε⟩, h3, h4⟩

/-- Subset monotonicity of `PaperLib.Dynamics.MeetsCompetitiveModesOn`. -/
theorem MeetsCompetitiveModesOn.mono {g h : Fin m → (Fin m → ℝ) → ℝ} {S₁ S₂ : Set (Fin m → ℝ)}
    (hS : S₁ ⊆ S₂) (hm : MeetsCompetitiveModesOn g h S₁) :
    MeetsCompetitiveModesOn g h S₂ := by
  rcases hm with ⟨h1, ⟨x, hx, i, j, h2⟩, h3, h4⟩
  exact ⟨h1, ⟨x, hS hx, i, j, h2⟩, h3.mono hS, h4⟩

/-- Monotonicity of `PaperLib.Dynamics.MeetsNearlyCompetitiveModesOn` in both `ε` and `S`. -/
theorem MeetsNearlyCompetitiveModesOn.mono {g h : Fin m → (Fin m → ℝ) → ℝ} {ε₁ ε₂ : ℝ}
    {S₁ S₂ : Set (Fin m → ℝ)} (hε : ε₁ ≤ ε₂) (hS : S₁ ⊆ S₂)
    (hm : MeetsNearlyCompetitiveModesOn g h ε₁ S₁) :
    MeetsNearlyCompetitiveModesOn g h ε₂ S₂ := by
  rcases hm with ⟨h1, ⟨x, hx, i, j, h2⟩, h3, h4⟩
  exact ⟨h1, ⟨x, hS hx, i, j, h2.mono hε⟩, h3.mono hS, h4⟩

/-- Non-autonomous four-condition predicate along a spatial trajectory `γ : ℝ → Fin n → ℝ` lifted
into the `(n + 1)`-dimensional clock suspension via `t ↦ Fin.snoc (γ t) t`. -/
@[expose] def MeetsNonautCompetitiveModesAlong (g h : Fin (n + 1) → (Fin (n + 1) → ℝ) → ℝ)
    (γ : ℝ → Fin n → ℝ) : Prop :=
  2 ≤ n + 1 ∧
    (∃ t i j, IsCompetitivePairAt g (Fin.snoc (γ t) t) i j) ∧
    (∃ i t₁ t₂, g i (Fin.snoc (γ t₁) t₁) ≠ g i (Fin.snoc (γ t₂) t₂)) ∧
    HasStateDependentModeForcing h

/-- Definitional equality for `PaperLib.Dynamics.MeetsNonautCompetitiveModesAlong`. -/
theorem meetsNonautCompetitiveModesAlong_def (g h : Fin (n + 1) → (Fin (n + 1) → ℝ) → ℝ)
    (γ : ℝ → Fin n → ℝ) :
    MeetsNonautCompetitiveModesAlong g h γ =
      (2 ≤ n + 1 ∧ (∃ t i j, IsCompetitivePairAt g (Fin.snoc (γ t) t) i j) ∧
        (∃ i t₁ t₂, g i (Fin.snoc (γ t₁) t₁) ≠ g i (Fin.snoc (γ t₂) t₂)) ∧
        HasStateDependentModeForcing h) := rfl

/-- Equivalence characterization of `PaperLib.Dynamics.MeetsNonautCompetitiveModesAlong`. -/
theorem meetsNonautCompetitiveModesAlong_iff
    {g h : Fin (n + 1) → (Fin (n + 1) → ℝ) → ℝ} {γ : ℝ → Fin n → ℝ} :
    MeetsNonautCompetitiveModesAlong g h γ ↔
      2 ≤ n + 1 ∧ (∃ t i j, IsCompetitivePairAt g (Fin.snoc (γ t) t) i j) ∧
        (∃ i t₁ t₂, g i (Fin.snoc (γ t₁) t₁) ≠ g i (Fin.snoc (γ t₂) t₂)) ∧
        HasStateDependentModeForcing h := Iff.rfl

/-- Meeting the non-autonomous competitive modes conditions along `γ` implies meeting the
autonomous competitive modes conditions on the suspended graph range
`Set.range (fun t : ℝ ↦ Fin.snoc (γ t) t)`. -/
theorem MeetsNonautCompetitiveModesAlong.meetsCompetitiveModesOn_range
    {g h : Fin (n + 1) → (Fin (n + 1) → ℝ) → ℝ} {γ : ℝ → Fin n → ℝ}
    (hm : MeetsNonautCompetitiveModesAlong g h γ) :
    MeetsCompetitiveModesOn g h (Set.range fun t : ℝ ↦ Fin.snoc (γ t) t) := by
  rcases hm with ⟨h1, ⟨t, i, j, h2⟩, ⟨k, t₁, t₂, h3⟩, h4⟩
  exact ⟨h1, ⟨Fin.snoc (γ t) t, ⟨t, rfl⟩, i, j, h2⟩,
    ⟨k, Fin.snoc (γ t₁) t₁, ⟨t₁, rfl⟩, Fin.snoc (γ t₂) t₂, ⟨t₂, rfl⟩, h3⟩,
    h4.hasNonconstModeForcing⟩

end FourConditions

/-! ### Devaney chaos for continuous flows and `CompetitiveModesChaosConjecture` -/

section DevaneyChaosAndConjecture

/-- Sensitive dependence on initial conditions for a continuous real flow `φ : Flow ℝ X` on a
pseudometric space `X`. Note that this condition holds vacuously when `X` is empty (whereas
`IsDevaneyChaoticFlow` additionally requires `Nontrivial X`). -/
@[expose] def HasSensitiveDependenceFlow {X : Type*} [PseudoMetricSpace X] (φ : Flow ℝ X) : Prop :=
  ∃ δ > (0 : ℝ), ∀ x : X, ∀ ε > (0 : ℝ), ∃ y : X, dist y x < ε ∧
    ∃ t ≥ (0 : ℝ), δ ≤ dist (φ t y) (φ t x)

/-- Definitional equality for `PaperLib.Dynamics.HasSensitiveDependenceFlow`. -/
theorem hasSensitiveDependenceFlow_def {X : Type*} [PseudoMetricSpace X] (φ : Flow ℝ X) :
    HasSensitiveDependenceFlow φ =
      (∃ δ > (0 : ℝ), ∀ x : X, ∀ ε > (0 : ℝ), ∃ y : X, dist y x < ε ∧
        ∃ t ≥ (0 : ℝ), δ ≤ dist (φ t y) (φ t x)) := rfl

/-- Equivalence characterization of `PaperLib.Dynamics.HasSensitiveDependenceFlow`. -/
theorem hasSensitiveDependenceFlow_iff {X : Type*} [PseudoMetricSpace X]
    {φ : Flow ℝ X} :
    HasSensitiveDependenceFlow φ ↔
      ∃ δ > (0 : ℝ), ∀ x : X, ∀ ε > (0 : ℝ), ∃ y : X, dist y x < ε ∧
        ∃ t ≥ (0 : ℝ), δ ≤ dist (φ t y) (φ t x) := Iff.rfl

/-- Devaney chaos for a continuous real flow `φ : Flow ℝ X` on a pseudometric space `X`:
`Nontrivial X`, topological transitivity, dense positive-period periodic points, and sensitive
dependence on initial conditions. -/
@[expose] def IsDevaneyChaoticFlow {X : Type*} [PseudoMetricSpace X] (φ : Flow ℝ X) : Prop :=
  Nontrivial X ∧ IsTopologicallyTransitiveFlow φ ∧
    Dense {x : X | ∃ T > (0 : ℝ), φ T x = x} ∧ HasSensitiveDependenceFlow φ

/-- Definitional equality for `PaperLib.Dynamics.IsDevaneyChaoticFlow`. -/
theorem isDevaneyChaoticFlow_def {X : Type*} [PseudoMetricSpace X] (φ : Flow ℝ X) :
    IsDevaneyChaoticFlow φ =
      (Nontrivial X ∧ IsTopologicallyTransitiveFlow φ ∧
        Dense {x : X | ∃ T > (0 : ℝ), φ T x = x} ∧ HasSensitiveDependenceFlow φ) := rfl

/-- Equivalence characterization of `PaperLib.Dynamics.IsDevaneyChaoticFlow`. -/
theorem isDevaneyChaoticFlow_iff {X : Type*} [PseudoMetricSpace X]
    {φ : Flow ℝ X} :
    IsDevaneyChaoticFlow φ ↔
      Nontrivial X ∧ IsTopologicallyTransitiveFlow φ ∧
        Dense {x : X | ∃ T > (0 : ℝ), φ T x = x} ∧ HasSensitiveDependenceFlow φ := Iff.rfl

/-- Positive time-rescaling preserves `PaperLib.Dynamics.HasSensitiveDependenceFlow`. -/
theorem hasSensitiveDependenceFlow_rescale_iff {X : Type*} [PseudoMetricSpace X] {φ : Flow ℝ X}
    {c : ℝ} (hc : 0 < c) :
    HasSensitiveDependenceFlow (φ.rescale c) ↔ HasSensitiveDependenceFlow φ := by
  constructor
  · rintro ⟨δ, hδ, hsens⟩
    refine ⟨δ, hδ, fun x ε hε ↦ ?_⟩
    obtain ⟨y, hyx, t, ht, hdist⟩ := hsens x ε hε
    exact ⟨y, hyx, c * t, mul_nonneg hc.le ht, hdist⟩
  · rintro ⟨δ, hδ, hsens⟩
    refine ⟨δ, hδ, fun x ε hε ↦ ?_⟩
    obtain ⟨y, hyx, s, hs, hdist⟩ := hsens x ε hε
    refine ⟨y, hyx, s / c, div_nonneg hs hc.le, ?_⟩
    simpa only [Flow.rescale_apply, mul_div_cancel₀ s hc.ne'] using hdist

/-- Positive time-rescaling preserves `PaperLib.Dynamics.IsDevaneyChaoticFlow`. -/
theorem isDevaneyChaoticFlow_rescale_iff {X : Type*} [PseudoMetricSpace X] {φ : Flow ℝ X}
    {c : ℝ} (hc : 0 < c) :
    IsDevaneyChaoticFlow (φ.rescale c) ↔ IsDevaneyChaoticFlow φ := by
  have hper : {x : X | ∃ T > (0 : ℝ), φ.rescale c T x = x} =
      {x : X | ∃ T > (0 : ℝ), φ T x = x} := by
    ext x
    simp only [Set.mem_ofPred_eq, Flow.rescale_apply]
    exact ⟨fun ⟨T, hT, hx⟩ ↦ ⟨c * T, mul_pos hc hT, hx⟩,
      fun ⟨S, hS, hx⟩ ↦ ⟨S / c, div_pos hS hc, by rwa [mul_div_cancel₀ S hc.ne']⟩⟩
  simp only [isDevaneyChaoticFlow_iff, isTopologicallyTransitiveFlow_rescale_iff hc, hper,
    hasSensitiveDependenceFlow_rescale_iff hc]

/-- Sharpness obstruction: on a nonempty pseudometric space, no forward non-expanding flow satisfies
`PaperLib.Dynamics.HasSensitiveDependenceFlow`. -/
theorem not_hasSensitiveDependenceFlow_of_nonexpanding {X : Type*} [PseudoMetricSpace X]
    [Nonempty X] {φ : Flow ℝ X}
    (hnonexp : ∀ t ≥ (0 : ℝ), ∀ x y : X, dist (φ t x) (φ t y) ≤ dist x y) :
    ¬ HasSensitiveDependenceFlow φ := by
  rintro ⟨δ, hδ, hsens⟩
  obtain ⟨x₀⟩ := ‹Nonempty X›
  obtain ⟨y, hyx, t, ht, hdist⟩ := hsens x₀ (δ / 2) (half_pos hδ)
  have hle := hnonexp t ht y x₀
  linarith

/-- Sharpness obstruction: no forward non-expanding flow on any pseudometric space is Devaney
chaotic. -/
theorem not_isDevaneyChaoticFlow_of_nonexpanding {X : Type*} [PseudoMetricSpace X] {φ : Flow ℝ X}
    (hnonexp : ∀ t ≥ (0 : ℝ), ∀ x y : X, dist (φ t x) (φ t y) ≤ dist x y) :
    ¬ IsDevaneyChaoticFlow φ :=
  fun h ↦ @not_hasSensitiveDependenceFlow_of_nonexpanding X _ h.1.to_nonempty φ hnonexp h.2.2.2

/-- The identity flow on any pseudometric space is not Devaney chaotic. -/
theorem not_isDevaneyChaoticFlow_id (X : Type*) [PseudoMetricSpace X] :
    ¬ IsDevaneyChaoticFlow (Flow.id ℝ X) :=
  not_isDevaneyChaoticFlow_of_nonexpanding fun _ _ _ _ ↦ le_rfl

/-- Every point of `AddCircle (1 : ℝ)` is periodic of period `1 > 0` under `addCircleFlow`, so its
positive-period periodic points are dense. -/
theorem dense_periodic_addCircleFlow :
    Dense {x : AddCircle (1 : ℝ) | ∃ T > (0 : ℝ), addCircleFlow T x = x} := by
  have huniv : {x : AddCircle (1 : ℝ) | ∃ T > (0 : ℝ), addCircleFlow T x = x} = Set.univ := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    exact ⟨1, zero_lt_one, by simp [addCircleFlow_apply, AddCircle.coe_period]⟩
  rw [huniv]
  exact dense_univ

/-- Independence of sensitive dependence for continuous flows: although `addCircleFlow` on
`AddCircle (1 : ℝ)` is nontrivial, topologically transitive, and has dense periodic points, it does
not satisfy `HasSensitiveDependenceFlow`. -/
theorem not_hasSensitiveDependenceFlow_addCircleFlow :
    ¬ HasSensitiveDependenceFlow addCircleFlow :=
  not_hasSensitiveDependenceFlow_of_nonexpanding fun t _ x y ↦ by
    simp only [addCircleFlow_apply, dist_add_left, le_rfl]

/-- `addCircleFlow` on `AddCircle (1 : ℝ)` is not Devaney chaotic. -/
theorem not_isDevaneyChaoticFlow_addCircleFlow : ¬ IsDevaneyChaoticFlow addCircleFlow :=
  fun h ↦ not_hasSensitiveDependenceFlow_addCircleFlow h.2.2.2

/-- **The Competitive Modes Chaos Conjecture** (P. Yu, *Edited Series on Advances in Nonlinear
Science and Complexity* **1** (2006), 1–125; W. Yao, P. Yu, C. Essex, and M. Davison, *Int. J.
Bifurc. Chaos* **16** (2006), 497–522): for every `n : ℕ`, every `C^1` globally `K`-Lipschitz
autonomous vector field `f : (Fin n → ℝ) → Fin n → ℝ` admitting a second-order oscillator
decomposition `IsOscillatorDecomp f g h`, and every compact flow-invariant subset `Λ ⊆ Fin n → ℝ`
on which the restricted flow is Devaney chaotic, `(g, h)` satisfies the `ε`-nearly competitive modes
conditions `MeetsNearlyCompetitiveModesOn g h ε Λ` for every `ε > 0`. -/
@[expose] def CompetitiveModesChaosConjecture : Prop :=
  ∀ (n : ℕ) (f : (Fin n → ℝ) → Fin n → ℝ) (g h : Fin n → (Fin n → ℝ) → ℝ) (K : ℝ≥0),
    ContDiff ℝ 1 f → ∀ (hlip : LipschitzWith K f), IsOscillatorDecomp f g h →
    ∀ (Λ : Set (Fin n → ℝ)), IsCompact Λ →
    ∀ (hΛ_inv : ∀ t : ℝ, Set.MapsTo (TauCeti.flowOfLipschitz f hlip t) Λ Λ),
    IsDevaneyChaoticFlow ((TauCeti.flowOfLipschitz f hlip).restrict hΛ_inv) →
    ∀ ε > (0 : ℝ), MeetsNearlyCompetitiveModesOn g h ε Λ

/-- Definitional equality for `PaperLib.Dynamics.CompetitiveModesChaosConjecture`. -/
theorem competitiveModesChaosConjecture_def :
    CompetitiveModesChaosConjecture =
      (∀ (n : ℕ) (f : (Fin n → ℝ) → Fin n → ℝ) (g h : Fin n → (Fin n → ℝ) → ℝ) (K : ℝ≥0),
        ContDiff ℝ 1 f → ∀ (hlip : LipschitzWith K f), IsOscillatorDecomp f g h →
        ∀ (Λ : Set (Fin n → ℝ)), IsCompact Λ →
        ∀ (hΛ_inv : ∀ t : ℝ, Set.MapsTo (TauCeti.flowOfLipschitz f hlip t) Λ Λ),
        IsDevaneyChaoticFlow ((TauCeti.flowOfLipschitz f hlip).restrict hΛ_inv) →
        ∀ ε > (0 : ℝ), MeetsNearlyCompetitiveModesOn g h ε Λ) := rfl

/-- Equivalence characterization of `PaperLib.Dynamics.CompetitiveModesChaosConjecture`. -/
theorem competitiveModesChaosConjecture_iff :
    CompetitiveModesChaosConjecture ↔
      ∀ (n : ℕ) (f : (Fin n → ℝ) → Fin n → ℝ) (g h : Fin n → (Fin n → ℝ) → ℝ) (K : ℝ≥0),
        ContDiff ℝ 1 f → ∀ (hlip : LipschitzWith K f), IsOscillatorDecomp f g h →
        ∀ (Λ : Set (Fin n → ℝ)), IsCompact Λ →
        ∀ (hΛ_inv : ∀ t : ℝ, Set.MapsTo (TauCeti.flowOfLipschitz f hlip t) Λ Λ),
        IsDevaneyChaoticFlow ((TauCeti.flowOfLipschitz f hlip).restrict hΛ_inv) →
        ∀ ε > (0 : ℝ), MeetsNearlyCompetitiveModesOn g h ε Λ := Iff.rfl

/-- Conditional dimension lower bound: under `CompetitiveModesChaosConjecture`, any `C^1` Lipschitz
autonomous system admitting an oscillator decomposition and a compact invariant Devaney-chaotic set
has state dimension `2 ≤ n`. -/
theorem CompetitiveModesChaosConjecture.two_le_dim (hconj : CompetitiveModesChaosConjecture)
    {n : ℕ} {f : (Fin n → ℝ) → Fin n → ℝ} {g h : Fin n → (Fin n → ℝ) → ℝ} {K : ℝ≥0}
    (hf : ContDiff ℝ 1 f) (hlip : LipschitzWith K f) (hd : IsOscillatorDecomp f g h)
    {Λ : Set (Fin n → ℝ)} (hΛ_comp : IsCompact Λ)
    (hΛ_inv : ∀ t : ℝ, Set.MapsTo (TauCeti.flowOfLipschitz f hlip t) Λ Λ)
    (hchaos : IsDevaneyChaoticFlow ((TauCeti.flowOfLipschitz f hlip).restrict hΛ_inv)) :
    2 ≤ n :=
  (hconj n f g h K hf hlip hd Λ hΛ_comp hΛ_inv hchaos 1 zero_lt_one).1

/-- Conditional constant-frequency obstruction: under `CompetitiveModesChaosConjecture`, no `C^1`
Lipschitz autonomous field whose mode frequencies `g` are constant on `Λ` admits Devaney chaos on
the compact invariant set `Λ`. -/
theorem CompetitiveModesChaosConjecture.not_chaotic_of_const_freqOn
    (hconj : CompetitiveModesChaosConjecture) {n : ℕ} {f : (Fin n → ℝ) → Fin n → ℝ}
    {g h : Fin n → (Fin n → ℝ) → ℝ} {K : ℝ≥0} (hf : ContDiff ℝ 1 f) (hlip : LipschitzWith K f)
    (hd : IsOscillatorDecomp f g h) {Λ : Set (Fin n → ℝ)} (hΛ_comp : IsCompact Λ)
    (hΛ_inv : ∀ t : ℝ, Set.MapsTo (TauCeti.flowOfLipschitz f hlip t) Λ Λ)
    (hg : ¬ HasNonconstModeFreqOn g Λ) :
    ¬ IsDevaneyChaoticFlow ((TauCeti.flowOfLipschitz f hlip).restrict hΛ_inv) :=
  fun hchaos ↦ hg (hconj n f g h K hf hlip hd Λ hΛ_comp hΛ_inv hchaos 1 zero_lt_one).2.2.1

/-- Conditional constant-forcing obstruction: under `CompetitiveModesChaosConjecture`, no `C^1`
Lipschitz autonomous field with constant mode forcing (`¬ HasNonconstModeForcing h`) admits a
compact invariant Devaney-chaotic set. -/
theorem CompetitiveModesChaosConjecture.not_chaotic_of_const_forcing
    (hconj : CompetitiveModesChaosConjecture) {n : ℕ} {f : (Fin n → ℝ) → Fin n → ℝ}
    {g h : Fin n → (Fin n → ℝ) → ℝ} {K : ℝ≥0} (hf : ContDiff ℝ 1 f) (hlip : LipschitzWith K f)
    (hd : IsOscillatorDecomp f g h) {Λ : Set (Fin n → ℝ)} (hΛ_comp : IsCompact Λ)
    (hΛ_inv : ∀ t : ℝ, Set.MapsTo (TauCeti.flowOfLipschitz f hlip t) Λ Λ)
    (hh : ¬ HasNonconstModeForcing h) :
    ¬ IsDevaneyChaoticFlow ((TauCeti.flowOfLipschitz f hlip).restrict hΛ_inv) :=
  fun hchaos ↦ hh (hconj n f g h K hf hlip hd Λ hΛ_comp hΛ_inv hchaos 1 zero_lt_one).2.2.2

/-- Conditional compactness limit: under `CompetitiveModesChaosConjecture`, if each `g i` is
continuous, passing to `ε = (k + 1)⁻¹ → 0` on compact `Λ` yields `i ≠ j` and `x₀ ∈ Λ` lying on
`competitiveLocus g i j` with nonnegative common frequency `0 ≤ g i x₀`. -/
theorem CompetitiveModesChaosConjecture.exists_competitiveLocus_of_continuous
    (hconj : CompetitiveModesChaosConjecture) {n : ℕ} {f : (Fin n → ℝ) → Fin n → ℝ}
    {g h : Fin n → (Fin n → ℝ) → ℝ} {K : ℝ≥0} (hf : ContDiff ℝ 1 f) (hlip : LipschitzWith K f)
    (hd : IsOscillatorDecomp f g h) (hg : ∀ i, Continuous (g i)) {Λ : Set (Fin n → ℝ)}
    (hΛ_comp : IsCompact Λ)
    (hΛ_inv : ∀ t : ℝ, Set.MapsTo (TauCeti.flowOfLipschitz f hlip t) Λ Λ)
    (hchaos : IsDevaneyChaoticFlow ((TauCeti.flowOfLipschitz f hlip).restrict hΛ_inv)) :
    ∃ i j : Fin n, i ≠ j ∧ ∃ x₀ ∈ Λ, x₀ ∈ competitiveLocus g i j ∧ 0 ≤ g i x₀ := by
  have hseq : ∀ k : ℕ, ∃ x ∈ Λ, ∃ p : Fin n × Fin n,
      IsNearlyCompetitivePairAt g (1 / ((k : ℝ) + 1)) x p.1 p.2 := fun k ↦ by
    obtain ⟨x, hx, i, j, hij⟩ :=
      (hconj n f g h K hf hlip hd Λ hΛ_comp hΛ_inv hchaos (1 / ((k : ℝ) + 1)) (by positivity)).2.1
    exact ⟨x, hx, (i, j), hij⟩
  choose x hx p hp using hseq
  obtain ⟨x₀, hx₀, φ, hφ_mono, hφ_tend⟩ := hΛ_comp.tendsto_subseq hx
  have hfreq_pigeonhole : ∃ q : Fin n × Fin n, ∃ᶠ k in atTop, p (φ k) = q := by
    by_contra! hnot
    have hall : ∀ s : Finset (Fin n × Fin n), ∀ᶠ k in atTop, ∀ q ∈ s, p (φ k) ≠ q := by
      classical
      refine fun s ↦ Finset.induction_on s (by simp) fun q s _ ih ↦ ?_
      filter_upwards [hnot q, ih] with k h1 h2 r hr
      rcases Finset.mem_insert.mp hr with rfl | hrs
      · exact h1
      · exact h2 r hrs
    obtain ⟨k, hk⟩ := (hall Finset.univ).exists
    exact hk (p (φ k)) (Finset.mem_univ _) rfl
  obtain ⟨⟨i, j⟩, hfreq⟩ := hfreq_pigeonhole
  obtain ⟨k₀, hk₀⟩ := hfreq.exists
  have hij : i ≠ j := by
    have h := (hp (φ k₀)).1
    rwa [hk₀] at h
  have hdiff_tend : Tendsto (fun k ↦ |g i (x (φ k)) - g j (x (φ k))|) atTop
      (𝓝 |g i x₀ - g j x₀|) :=
    (((hg i).sub (hg j)).norm.continuousAt.tendsto).comp hφ_tend
  have hzero_tend : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 (0 : ℝ)) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have habs_le : |g i x₀ - g j x₀| ≤ 0 := by
    by_contra! hpos
    have hev₁ : ∀ᶠ k : ℕ in atTop, |g i x₀ - g j x₀| / 2 < |g i (x (φ k)) - g j (x (φ k))| :=
      (tendsto_order.mp hdiff_tend).1 _ (half_lt_self hpos)
    have hev₂ : ∀ᶠ k : ℕ in atTop, (1 : ℝ) / ((k : ℝ) + 1) < |g i x₀ - g j x₀| / 2 :=
      (tendsto_order.mp hzero_tend).2 _ (half_pos hpos)
    obtain ⟨k, hpk, hk₁, hk₂⟩ := (hfreq.and_eventually (hev₁.and hev₂)).exists
    have hle_φ : (k : ℝ) + 1 ≤ (φ k : ℝ) + 1 := by
      exact_mod_cast Nat.add_le_add_right (hφ_mono.id_le k) 1
    have hbound : |g i (x (φ k)) - g j (x (φ k))| ≤ 1 / ((k : ℝ) + 1) := by
      have hb := (hp (φ k)).2.1
      rw [hpk] at hb
      exact hb.trans (one_div_le_one_div_of_le (by positivity) hle_φ)
    linarith
  have hgi_nonneg : 0 ≤ g i x₀ := by
    by_contra! hneg
    have hev : ∀ᶠ k in atTop, g i (x (φ k)) < 0 :=
      (tendsto_order.mp ((hg i).continuousAt.tendsto.comp hφ_tend)).2 0 hneg
    obtain ⟨k, hpk, hk_lt⟩ := (hfreq.and_eventually hev).exists
    have hk_pos : 0 < g i (x (φ k)) := by
      have hp_pos := (hp (φ k)).2.2.1
      rwa [hpk] at hp_pos
    linarith
  exact ⟨i, j, hij, x₀, hx₀, abs_nonpos_iff.mp habs_le, hgi_nonneg⟩

end DevaneyChaosAndConjecture

/-! ### Canonical benchmarks: 2D harmonic oscillator and 3D Lorenz field -/

section HarmonicBenchmark

/-- Uncoupled planar linear harmonic oscillator vector field `x ↦ ![ω * x 1, -(ω * x 0)]`. -/
@[expose] def harmonic2DField (ω : ℝ) (x : Fin 2 → ℝ) : Fin 2 → ℝ := ![ω * x 1, -(ω * x 0)]

/-- Definitional equality for `PaperLib.Dynamics.harmonic2DField`. -/
theorem harmonic2DField_def (ω : ℝ) (x : Fin 2 → ℝ) :
    harmonic2DField ω x = ![ω * x 1, -(ω * x 0)] := rfl

/-- Coordinate evaluation of `PaperLib.Dynamics.harmonic2DField` at `0`. -/
@[simp, grind =] theorem harmonic2DField_zero_apply (ω : ℝ) (x : Fin 2 → ℝ) :
    harmonic2DField ω x 0 = ω * x 1 := rfl

/-- Coordinate evaluation of `PaperLib.Dynamics.harmonic2DField` at `1`. -/
@[simp, grind =] theorem harmonic2DField_one_apply (ω : ℝ) (x : Fin 2 → ℝ) :
    harmonic2DField ω x 1 = -(ω * x 0) := rfl

/-- Constant squared mode-frequency family `(i, x) ↦ ω ^ 2` of `harmonic2DField ω`. -/
@[expose] def harmonic2DFreq (ω : ℝ) : Fin 2 → (Fin 2 → ℝ) → ℝ := fun _ _ ↦ ω ^ 2

/-- Definitional equality for `PaperLib.Dynamics.harmonic2DFreq`. -/
theorem harmonic2DFreq_def (ω : ℝ) : harmonic2DFreq ω = fun _ _ ↦ ω ^ 2 := rfl

/-- Pointwise evaluation of `PaperLib.Dynamics.harmonic2DFreq`. -/
@[simp, grind =] theorem harmonic2DFreq_apply (ω : ℝ) (i : Fin 2) (x : Fin 2 → ℝ) :
    harmonic2DFreq ω i x = ω ^ 2 := rfl

/-- Exact second-order oscillator decomposition of `harmonic2DField ω`: `g = harmonic2DFreq ω` and
`h = 0`. -/
theorem isOscillatorDecomp_harmonic2DField (ω : ℝ) :
    IsOscillatorDecomp (harmonic2DField ω) (harmonic2DFreq ω) 0 := by
  refine ⟨fun i ↦ isCoordIndependent_const i 0, fun i x ↦ ?_⟩
  fin_cases i
  · change secondOrderField (harmonic2DField ω) x 0 =
        -(x 0) * harmonic2DFreq ω 0 x + (0 : Fin 2 → (Fin 2 → ℝ) → ℝ) 0 x
    have hf0 : HasFDerivAt (fun y : Fin 2 → ℝ ↦ harmonic2DField ω y 0)
        (ω • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1) x :=
      (hasFDerivAt_apply 1 x).const_mul ω
    rw [secondOrderField_eq_of_hasFDerivAt hf0]
    simp only [smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
      harmonic2DField_one_apply, harmonic2DFreq_apply, Pi.zero_apply]
    ring
  · change secondOrderField (harmonic2DField ω) x 1 =
        -(x 1) * harmonic2DFreq ω 1 x + (0 : Fin 2 → (Fin 2 → ℝ) → ℝ) 1 x
    have hf1 : HasFDerivAt (fun y : Fin 2 → ℝ ↦ harmonic2DField ω y 1)
        (-(ω • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0)) x :=
      ((hasFDerivAt_apply 0 x).const_mul ω).neg
    rw [secondOrderField_eq_of_hasFDerivAt hf1]
    simp only [neg_apply, smul_apply,
      ContinuousLinearMap.proj_apply, smul_eq_mul, harmonic2DField_zero_apply,
      harmonic2DFreq_apply, Pi.zero_apply]
    ring

/-- When `ω ≠ 0`, modes `(0, 1)` of `harmonic2DFreq ω` form an exact competitive pair everywhere on
`Fin 2 → ℝ` (satisfying Conditions 1 and 2). -/
theorem isCompetitivePairAt_harmonic2DFreq {ω : ℝ} (hω : ω ≠ 0) (x : Fin 2 → ℝ) :
    IsCompetitivePairAt (harmonic2DFreq ω) x 0 1 :=
  ⟨by decide, rfl, sq_pos_of_ne_zero hω⟩

/-- `harmonic2DFreq ω` fails Condition (3) (`¬ HasNonconstModeFreq`). -/
theorem not_hasNonconstModeFreq_harmonic2DFreq (ω : ℝ) :
    ¬ HasNonconstModeFreq (harmonic2DFreq ω) := by
  rintro ⟨_, _, _, hne⟩
  exact hne rfl

/-- Zero forcing fails Condition (4) (`¬ HasNonconstModeForcing 0`). -/
theorem not_hasNonconstModeForcing_zero {m : ℕ} :
    ¬ HasNonconstModeForcing (0 : Fin m → (Fin m → ℝ) → ℝ) := by
  rintro ⟨_, _, _, hne⟩
  exact hne rfl

/-- For every tolerance `ε` and subset `S`, the 2D harmonic oscillator decomposition fails
`MeetsNearlyCompetitiveModesOn`. -/
theorem not_meetsNearlyCompetitiveModesOn_harmonic2D (ω ε : ℝ) (S : Set (Fin 2 → ℝ)) :
    ¬ MeetsNearlyCompetitiveModesOn (harmonic2DFreq ω) 0 ε S :=
  fun h ↦ not_hasNonconstModeFreq_harmonic2DFreq ω h.2.2.1.hasNonconstModeFreq

/-- For every subset `S`, the 2D harmonic oscillator decomposition fails
`MeetsCompetitiveModesOn`. -/
theorem not_meetsCompetitiveModesOn_harmonic2D (ω : ℝ) (S : Set (Fin 2 → ℝ)) :
    ¬ MeetsCompetitiveModesOn (harmonic2DFreq ω) 0 S :=
  fun h ↦ not_hasNonconstModeFreq_harmonic2DFreq ω h.2.2.1.hasNonconstModeFreq

end HarmonicBenchmark

section LorenzBenchmark

/-- Classical 3D autonomous Lorenz vector field
`u ↦ ![σ * (u 1 - u 0), ρ * u 0 - u 1 - u 0 * u 2, u 0 * u 1 - β * u 2]`. -/
@[expose] def lorenzField (σ ρ β : ℝ) (u : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![σ * (u 1 - u 0), ρ * u 0 - u 1 - u 0 * u 2, u 0 * u 1 - β * u 2]

/-- Definitional equality for `PaperLib.Dynamics.lorenzField`. -/
theorem lorenzField_def (σ ρ β : ℝ) (u : Fin 3 → ℝ) :
    lorenzField σ ρ β u =
      ![σ * (u 1 - u 0), ρ * u 0 - u 1 - u 0 * u 2, u 0 * u 1 - β * u 2] := rfl

/-- Coordinate `0` of `PaperLib.Dynamics.lorenzField`. -/
@[simp, grind =] theorem lorenzField_zero_apply (σ ρ β : ℝ) (u : Fin 3 → ℝ) :
    lorenzField σ ρ β u 0 = σ * (u 1 - u 0) := rfl

/-- Coordinate `1` of `PaperLib.Dynamics.lorenzField`. -/
@[simp, grind =] theorem lorenzField_one_apply (σ ρ β : ℝ) (u : Fin 3 → ℝ) :
    lorenzField σ ρ β u 1 = ρ * u 0 - u 1 - u 0 * u 2 := rfl

/-- Coordinate `2` of `PaperLib.Dynamics.lorenzField`. -/
@[simp, grind =] theorem lorenzField_two_apply (σ ρ β : ℝ) (u : Fin 3 → ℝ) :
    lorenzField σ ρ β u 2 = u 0 * u 1 - β * u 2 := rfl

/-- Mode-frequency functions `g` of the 3D Lorenz vector field `lorenzField σ ρ β`. -/
@[expose] def lorenzFreq (σ ρ β : ℝ) : Fin 3 → (Fin 3 → ℝ) → ℝ :=
  ![fun u ↦ -σ ^ 2 - σ * (ρ - u 2),
    fun u ↦ -1 - σ * (ρ - u 2) + u 0 ^ 2,
    fun u ↦ -β ^ 2 + u 0 ^ 2]

/-- Definitional equality for `PaperLib.Dynamics.lorenzFreq`. -/
theorem lorenzFreq_def (σ ρ β : ℝ) :
    lorenzFreq σ ρ β =
      ![fun u ↦ -σ ^ 2 - σ * (ρ - u 2),
        fun u ↦ -1 - σ * (ρ - u 2) + u 0 ^ 2,
        fun u ↦ -β ^ 2 + u 0 ^ 2] := rfl

/-- Mode `0` of `PaperLib.Dynamics.lorenzFreq`. -/
@[simp, grind =] theorem lorenzFreq_zero_apply (σ ρ β : ℝ) (u : Fin 3 → ℝ) :
    lorenzFreq σ ρ β 0 u = -σ ^ 2 - σ * (ρ - u 2) := rfl

/-- Mode `1` of `PaperLib.Dynamics.lorenzFreq`. -/
@[simp, grind =] theorem lorenzFreq_one_apply (σ ρ β : ℝ) (u : Fin 3 → ℝ) :
    lorenzFreq σ ρ β 1 u = -1 - σ * (ρ - u 2) + u 0 ^ 2 := rfl

/-- Mode `2` of `PaperLib.Dynamics.lorenzFreq`. -/
@[simp, grind =] theorem lorenzFreq_two_apply (σ ρ β : ℝ) (u : Fin 3 → ℝ) :
    lorenzFreq σ ρ β 2 u = -β ^ 2 + u 0 ^ 2 := rfl

/-- Coordinate-independent mode-forcing functions `h` of the 3D Lorenz vector field
`lorenzField σ ρ β`. -/
@[expose] def lorenzForcing (σ ρ β : ℝ) : Fin 3 → (Fin 3 → ℝ) → ℝ :=
  ![fun u ↦ -(σ + σ ^ 2) * u 1,
    fun u ↦ -(1 + σ) * ρ * u 0 + (1 + σ + β) * u 0 * u 2,
    fun u ↦ -(1 + σ + β) * u 0 * u 1 + ρ * u 0 ^ 2 + σ * u 1 ^ 2]

/-- Definitional equality for `PaperLib.Dynamics.lorenzForcing`. -/
theorem lorenzForcing_def (σ ρ β : ℝ) :
    lorenzForcing σ ρ β =
      ![fun u ↦ -(σ + σ ^ 2) * u 1,
        fun u ↦ -(1 + σ) * ρ * u 0 + (1 + σ + β) * u 0 * u 2,
        fun u ↦ -(1 + σ + β) * u 0 * u 1 + ρ * u 0 ^ 2 + σ * u 1 ^ 2] := rfl

/-- Mode `0` of `PaperLib.Dynamics.lorenzForcing`. -/
@[simp, grind =] theorem lorenzForcing_zero_apply (σ ρ β : ℝ) (u : Fin 3 → ℝ) :
    lorenzForcing σ ρ β 0 u = -(σ + σ ^ 2) * u 1 := rfl

/-- Mode `1` of `PaperLib.Dynamics.lorenzForcing`. -/
@[simp, grind =] theorem lorenzForcing_one_apply (σ ρ β : ℝ) (u : Fin 3 → ℝ) :
    lorenzForcing σ ρ β 1 u = -(1 + σ) * ρ * u 0 + (1 + σ + β) * u 0 * u 2 := rfl

/-- Mode `2` of `PaperLib.Dynamics.lorenzForcing`. -/
@[simp, grind =] theorem lorenzForcing_two_apply (σ ρ β : ℝ) (u : Fin 3 → ℝ) :
    lorenzForcing σ ρ β 2 u = -(1 + σ + β) * u 0 * u 1 + ρ * u 0 ^ 2 + σ * u 1 ^ 2 := rfl

/-- Constant volume-contraction divergence of `lorenzField σ ρ β`:
`divergence (lorenzField σ ρ β) u = -σ - 1 - β`. -/
theorem divergence_lorenzField (σ ρ β : ℝ) (u : Fin 3 → ℝ) :
    divergence (lorenzField σ ρ β) u = -σ - 1 - β := by
  let p : Fin 3 → (Fin 3 → ℝ) →L[ℝ] ℝ :=
    fun k ↦ ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) k
  have hf0 : HasFDerivAt (fun y : Fin 3 → ℝ ↦ lorenzField σ ρ β y 0)
      (σ • (p 1 - p 0)) u :=
    ((hasFDerivAt_apply 1 u).sub (hasFDerivAt_apply 0 u)).const_mul σ
  have hf1 : HasFDerivAt (fun y : Fin 3 → ℝ ↦ lorenzField σ ρ β y 1)
      ((ρ • p 0 - p 1) - (u 0 • p 2 + u 2 • p 0)) u :=
    (((hasFDerivAt_apply 0 u).const_mul ρ).sub (hasFDerivAt_apply 1 u)).sub
      ((hasFDerivAt_apply 0 u).mul (hasFDerivAt_apply 2 u))
  have hf2 : HasFDerivAt (fun y : Fin 3 → ℝ ↦ lorenzField σ ρ β y 2)
      ((u 0 • p 1 + u 1 • p 0) - β • p 2) u :=
    ((hasFDerivAt_apply 0 u).mul (hasFDerivAt_apply 1 u)).sub
      ((hasFDerivAt_apply 2 u).const_mul β)
  rw [divergence_def, Fin.sum_univ_three]
  simp only [partialDeriv_apply, hf0.fderiv, hf1.fderiv, hf2.fderiv, p,
    smul_apply, sub_apply, add_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
  simp only [Pi.single_apply]
  norm_num
  ring

/-- `(lorenzFreq σ ρ β, lorenzForcing σ ρ β)` is an exact second-order oscillator decomposition of
`lorenzField σ ρ β` for all parameters `σ, ρ, β : ℝ`. -/
theorem isOscillatorDecomp_lorenzField (σ ρ β : ℝ) :
    IsOscillatorDecomp (lorenzField σ ρ β) (lorenzFreq σ ρ β) (lorenzForcing σ ρ β) := by
  let p : Fin 3 → (Fin 3 → ℝ) →L[ℝ] ℝ :=
    fun k ↦ ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) k
  refine ⟨fun i u v ↦ ?_, fun i u ↦ ?_⟩
  · fin_cases i <;> simp
  · fin_cases i
    · change secondOrderField (lorenzField σ ρ β) u 0 =
          -(u 0) * lorenzFreq σ ρ β 0 u + lorenzForcing σ ρ β 0 u
      have hf0 : HasFDerivAt (fun y : Fin 3 → ℝ ↦ lorenzField σ ρ β y 0)
          (σ • (p 1 - p 0)) u :=
        ((hasFDerivAt_apply 1 u).sub (hasFDerivAt_apply 0 u)).const_mul σ
      rw [secondOrderField_eq_of_hasFDerivAt hf0]
      simp only [p, smul_apply, sub_apply,
        ContinuousLinearMap.proj_apply, smul_eq_mul, lorenzField_zero_apply,
        lorenzField_one_apply, lorenzFreq_zero_apply, lorenzForcing_zero_apply]
      ring
    · change secondOrderField (lorenzField σ ρ β) u 1 =
          -(u 1) * lorenzFreq σ ρ β 1 u + lorenzForcing σ ρ β 1 u
      have hf1 : HasFDerivAt (fun y : Fin 3 → ℝ ↦ lorenzField σ ρ β y 1)
          ((ρ • p 0 - p 1) - (u 0 • p 2 + u 2 • p 0)) u :=
        (((hasFDerivAt_apply 0 u).const_mul ρ).sub (hasFDerivAt_apply 1 u)).sub
          ((hasFDerivAt_apply 0 u).mul (hasFDerivAt_apply 2 u))
      rw [secondOrderField_eq_of_hasFDerivAt hf1]
      simp only [p, sub_apply, add_apply,
        smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
        lorenzField_zero_apply, lorenzField_one_apply, lorenzField_two_apply,
        lorenzFreq_one_apply, lorenzForcing_one_apply]
      ring
    · change secondOrderField (lorenzField σ ρ β) u 2 =
          -(u 2) * lorenzFreq σ ρ β 2 u + lorenzForcing σ ρ β 2 u
      have hf2 : HasFDerivAt (fun y : Fin 3 → ℝ ↦ lorenzField σ ρ β y 2)
          ((u 0 • p 1 + u 1 • p 0) - β • p 2) u :=
        ((hasFDerivAt_apply 0 u).mul (hasFDerivAt_apply 1 u)).sub
          ((hasFDerivAt_apply 2 u).const_mul β)
      rw [secondOrderField_eq_of_hasFDerivAt hf2]
      simp only [p, sub_apply, add_apply,
        smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
        lorenzField_zero_apply, lorenzField_one_apply, lorenzField_two_apply,
        lorenzFreq_two_apply, lorenzForcing_two_apply]
      ring

/-- Whenever `σ ≠ 0`, the Lorenz decomposition `(lorenzFreq σ ρ β, lorenzForcing σ ρ β)` satisfies
all four exact competitive modes conditions `MeetsCompetitiveModesOn` on `Set.univ`. -/
theorem meetsCompetitiveModesOn_lorenz_of_ne_zero {σ : ℝ} (hσ : σ ≠ 0) (ρ β : ℝ) :
    MeetsCompetitiveModesOn (lorenzFreq σ ρ β) (lorenzForcing σ ρ β) Set.univ := by
  refine ⟨by decide, ?_, ?_, ?_⟩
  · let u : Fin 3 → ℝ := ![|β| + 1, 0, ρ - (β ^ 2 - 1) / σ]
    have hu0 : u 0 = |β| + 1 := rfl
    have hu2 : u 2 = ρ - (β ^ 2 - 1) / σ := rfl
    have hmul : σ * (ρ - u 2) = β ^ 2 - 1 := by
      rw [hu2]
      field_simp [hσ]
      ring
    refine ⟨u, Set.mem_univ _, 1, 2, by decide, ?_, ?_⟩
    · rw [lorenzFreq_one_apply, lorenzFreq_two_apply, hu0, hmul]
      ring
    · rw [lorenzFreq_one_apply, hu0, hmul]
      have hsq : β ^ 2 = |β| ^ 2 := (sq_abs β).symm
      have habs : 0 ≤ |β| := abs_nonneg β
      nlinarith
  · refine ⟨2, ![0, 0, 0], Set.mem_univ _, ![1, 0, 0], Set.mem_univ _, ?_⟩
    simp
  · refine ⟨2, ![0, 0, 0], ![0, 1, 0], ?_⟩
    simpa using hσ.symm

/-- Explicit competitive mode pair `(1, 2)` at `![3, 0, 493 / 18]` for Lorenz's classical chaotic
parameters `(σ, ρ, β) = (10, 28, 8 / 3)` (where `g 1 u = g 2 u = 17 / 9 > 0`). -/
theorem isCompetitivePairAt_lorenz_classic :
    IsCompetitivePairAt (lorenzFreq 10 28 (8 / 3)) ![3, 0, 493 / 18] 1 2 := by
  refine ⟨by decide, ?_, ?_⟩ <;> simp <;> norm_num

/-- At Lorenz's classical parameters `(σ, ρ, β) = (10, 28, 8 / 3)`,
`MeetsCompetitiveModesOn (lorenzFreq 10 28 (8 / 3)) (lorenzForcing 10 28 (8 / 3)) Set.univ`
holds. -/
theorem meetsCompetitiveModesOn_lorenz_classic :
    MeetsCompetitiveModesOn (lorenzFreq 10 28 (8 / 3)) (lorenzForcing 10 28 (8 / 3)) Set.univ :=
  meetsCompetitiveModesOn_lorenz_of_ne_zero (by norm_num) 28 (8 / 3)

end LorenzBenchmark

end PaperLib.Dynamics
