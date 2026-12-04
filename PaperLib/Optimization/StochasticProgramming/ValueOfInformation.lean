module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Fin

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.ConditionallyCompleteLattice.Finset
import Mathlib.Tactic.Linarith

/-!
# Non-Anticipativity and Value of Information in Stochastic Programming

This module develops the finite-scenario theory of non-anticipativity constraints and value of
information in maximization-form stochastic programming (Birge–Louveaux, *Introduction to
Stochastic Programming*, Chapter 4):

1. **History equivalence classes and weighted non-anticipativity**:
   `StochasticProgramming.historyClass`, `StochasticProgramming.IsNonAnticipative`, and the
   Rockafellar–Wets weighted-average formulation
   `StochasticProgramming.SatisfiesWeightedNonAnticipativity`, together with their exact
   equivalence under nonzero class probabilities
   (`StochasticProgramming.satisfiesWeightedNonAnticipativity_iff_isNonAnticipative`,
   `StochasticProgramming.satisfiesWeightedNonAnticipativity_iff_isNonAnticipative_of_pos`) and a
   zero-weight sharpness counterexample
   (`StochasticProgramming.exists_satisfiesWeightedNonAnticipativity_not_isNonAnticipative`).
2. **Wait-and-See (WS), Recourse Problem (RP), EVPI, and VSS**:
   `StochasticProgramming.expectedObj`, `StochasticProgramming.scenarioFeasible`,
   `StochasticProgramming.wsValue`, `StochasticProgramming.rpValue`,
   `StochasticProgramming.evpi`, and `StochasticProgramming.vss`.
3. **Birge–Louveaux inequality chain and monotonicity**:
   exact identification of `wsValue` as the non-anticipativity-free supremum
   (`StochasticProgramming.wsValue_eq_sSup_scenarioFeasible`), nonnegativity of EVPI and VSS
   (`StochasticProgramming.evpi_nonneg`, `StochasticProgramming.vss_nonneg`), the chain
   `EEV ≤ RP ≤ WS` (`StochasticProgramming.expectedObj_le_rpValue_le_wsValue`), monotonicity under
   feasible-set enlargement (`StochasticProgramming.rpValue_mono_feasible`,
   `StochasticProgramming.wsValue_mono_feasible`), and collapse of EVPI when non-anticipativity is
   absent (`StochasticProgramming.evpi_eq_zero_of_univ`).
4. **Strict separation witness**: a concrete two-scenario newsvendor instance on `Fin 2`
   (`StochasticProgramming.evpi_vss_strict_witness`) proving `EEV = 1 / 2 < RP = 1 < WS = 2`,
   hence `VSS = 1 / 2 > 0` and `EVPI = 1 > 0`.

## Main declarations

- `StochasticProgramming.historyClass`, `StochasticProgramming.historyClass_def`,
  `StochasticProgramming.mem_historyClass`, `StochasticProgramming.historyClass_eq_of_rel`,
  `StochasticProgramming.IsNonAnticipative`,
  `StochasticProgramming.SatisfiesWeightedNonAnticipativity`,
  `StochasticProgramming.IsNonAnticipative.satisfiesWeightedNonAnticipativity`,
  `StochasticProgramming.satisfiesWeightedNonAnticipativity_iff_isNonAnticipative`,
  `StochasticProgramming.satisfiesWeightedNonAnticipativity_iff_isNonAnticipative_of_pos`,
  `StochasticProgramming.exists_satisfiesWeightedNonAnticipativity_not_isNonAnticipative`.
- `StochasticProgramming.expectedObj`, `StochasticProgramming.scenarioFeasible`,
  `StochasticProgramming.wsValue`, `StochasticProgramming.rpValue`,
  `StochasticProgramming.evpi`, `StochasticProgramming.vss`,
  `StochasticProgramming.bddAbove_expectedObj_scenarioFeasible`,
  `StochasticProgramming.bddAbove_expectedObj_image`,
  `StochasticProgramming.wsValue_eq_sSup_scenarioFeasible`,
  `StochasticProgramming.rpValue_le_wsValue`, `StochasticProgramming.evpi_nonneg`,
  `StochasticProgramming.expectedObj_le_rpValue`, `StochasticProgramming.vss_nonneg`,
  `StochasticProgramming.expectedObj_le_rpValue_le_wsValue`,
  `StochasticProgramming.evpi_add_vss_eq`, `StochasticProgramming.rpValue_mono_feasible`,
  `StochasticProgramming.wsValue_mono_feasible`, `StochasticProgramming.evpi_eq_zero_of_univ`,
  `StochasticProgramming.evpi_vss_strict_witness`.
-/

@[expose] public section

namespace StochasticProgramming

/-! ### History equivalence classes and weighted non-anticipativity -/

section NonAnticipativity

variable {S α : Type*}

/-- The finite set of scenarios sharing history with `s` under relation `r`. -/
def historyClass [Fintype S] (r : S → S → Prop) [DecidableRel r] (s : S) : Finset S :=
  Finset.univ.filter (fun s' ↦ r s s')

lemma historyClass_def [Fintype S] (r : S → S → Prop) [DecidableRel r] (s : S) :
    historyClass r s = Finset.univ.filter (fun s' ↦ r s s') :=
  rfl

@[simp, grind =]
lemma mem_historyClass [Fintype S] {r : S → S → Prop} [DecidableRel r] {s s' : S} :
    s' ∈ historyClass r s ↔ r s s' := by
  simp [historyClass]

/-- Every scenario belongs to its own history class when `r` is an equivalence relation. -/
theorem mem_historyClass_self [Fintype S] {r : S → S → Prop} [DecidableRel r]
    (hr : Equivalence r) (s : S) :
    s ∈ historyClass r s :=
  mem_historyClass.mpr (hr.refl s)

/-- Related scenarios have identical history classes under an equivalence relation. -/
theorem historyClass_eq_of_rel [Fintype S] {r : S → S → Prop} [DecidableRel r]
    (hr : Equivalence r) {s₁ s₂ : S} (h : r s₁ s₂) :
    historyClass r s₁ = historyClass r s₂ := by
  ext s'
  simp only [mem_historyClass]
  exact ⟨fun h₁ ↦ hr.trans (hr.symm h) h₁, fun h₂ ↦ hr.trans h h₂⟩

/-- A scenario-indexed decision `x : S → α` is non-anticipative with respect to a history
relation `r` if scenarios related by `r` receive identical decisions. -/
def IsNonAnticipative (r : S → S → Prop) (x : S → α) : Prop :=
  ∀ s s', r s s' → x s = x s'

lemma isNonAnticipative_def (r : S → S → Prop) (x : S → α) :
    IsNonAnticipative r x = (∀ s s', r s s' → x s = x s') :=
  rfl

lemma isNonAnticipative_iff {r : S → S → Prop} {x : S → α} :
    IsNonAnticipative r x ↔ ∀ s s', r s s' → x s = x s' :=
  Iff.rfl

/-- The Rockafellar–Wets weighted-average form of non-anticipativity: for every scenario `s`,
`∑ s' ∈ historyClass r s, p s' * x s' = x s * ∑ s' ∈ historyClass r s, p s'`. -/
def SatisfiesWeightedNonAnticipativity [Fintype S] (r : S → S → Prop) [DecidableRel r]
    (p : S → ℝ) (x : S → ℝ) : Prop :=
  ∀ s, ∑ s' ∈ historyClass r s, p s' * x s' = x s * ∑ s' ∈ historyClass r s, p s'

lemma satisfiesWeightedNonAnticipativity_def [Fintype S] (r : S → S → Prop) [DecidableRel r]
    (p : S → ℝ) (x : S → ℝ) :
    SatisfiesWeightedNonAnticipativity r p x =
      (∀ s, ∑ s' ∈ historyClass r s, p s' * x s' = x s * ∑ s' ∈ historyClass r s, p s') :=
  rfl

lemma satisfiesWeightedNonAnticipativity_iff [Fintype S] {r : S → S → Prop} [DecidableRel r]
    {p x : S → ℝ} :
    SatisfiesWeightedNonAnticipativity r p x ↔
      ∀ s, ∑ s' ∈ historyClass r s, p s' * x s' = x s * ∑ s' ∈ historyClass r s, p s' :=
  Iff.rfl

/-- Every non-anticipative real-valued decision satisfies weighted non-anticipativity for
arbitrary scenario weights `p`. -/
theorem IsNonAnticipative.satisfiesWeightedNonAnticipativity [Fintype S] {r : S → S → Prop}
    [DecidableRel r] {p x : S → ℝ} (hx : IsNonAnticipative r x) :
    SatisfiesWeightedNonAnticipativity r p x := by
  intro s
  have hsum :
      ∑ s' ∈ historyClass r s, p s' * x s' = ∑ s' ∈ historyClass r s, x s * p s' := by
    refine Finset.sum_congr rfl fun s' hs' ↦ ?_
    rw [← hx s s' (mem_historyClass.mp hs'), mul_comm]
  rw [hsum, ← Finset.mul_sum]

/-- When `r` is an equivalence relation and every history class has nonzero total weight, the
weighted-average non-anticipativity equations are equivalent to `IsNonAnticipative r x`. -/
theorem satisfiesWeightedNonAnticipativity_iff_isNonAnticipative [Fintype S] {r : S → S → Prop}
    [DecidableRel r] {p x : S → ℝ} (hr : Equivalence r)
    (hp : ∀ s, ∑ s' ∈ historyClass r s, p s' ≠ 0) :
    SatisfiesWeightedNonAnticipativity r p x ↔ IsNonAnticipative r x := by
  refine ⟨fun hw s₁ s₂ h₁₂ ↦ ?_, IsNonAnticipative.satisfiesWeightedNonAnticipativity⟩
  have hcls : historyClass r s₁ = historyClass r s₂ := historyClass_eq_of_rel hr h₁₂
  have h₁ := hw s₁
  have h₂ := hw s₂
  rw [← hcls] at h₂
  exact mul_right_cancel₀ (hp s₁) (h₁.symm.trans h₂)

/-- Specialization of `satisfiesWeightedNonAnticipativity_iff_isNonAnticipative` to strictly
positive scenario probabilities. -/
theorem satisfiesWeightedNonAnticipativity_iff_isNonAnticipative_of_pos [Fintype S]
    {r : S → S → Prop} [DecidableRel r] {p x : S → ℝ} (hr : Equivalence r)
    (hp : ∀ s, 0 < p s) :
    SatisfiesWeightedNonAnticipativity r p x ↔ IsNonAnticipative r x := by
  refine satisfiesWeightedNonAnticipativity_iff_isNonAnticipative hr fun s ↦ ?_
  have hpos : 0 < ∑ s' ∈ historyClass r s, p s' :=
    Finset.sum_pos (fun s' _ ↦ hp s') ⟨s, mem_historyClass_self hr s⟩
  exact ne_of_gt hpos

/-- Sharpness witness: when a history class has total weight zero, weighted non-anticipativity
does not force `IsNonAnticipative`. -/
theorem exists_satisfiesWeightedNonAnticipativity_not_isNonAnticipative :
    ∃ (p x : Fin 2 → ℝ),
      SatisfiesWeightedNonAnticipativity (fun _ _ : Fin 2 ↦ True) p x ∧
        ¬ IsNonAnticipative (fun _ _ : Fin 2 ↦ True) x := by
  refine ⟨fun _ ↦ 0, ![0, 1], ?_, ?_⟩
  · intro s
    simp
  · intro h
    have h01 : (![(0 : ℝ), 1] : Fin 2 → ℝ) 0 = (![(0 : ℝ), 1] : Fin 2 → ℝ) 1 :=
      h 0 1 trivial
    norm_num at h01

end NonAnticipativity

/-! ### Wait-and-See (WS), Recourse Problem (RP), EVPI, and VSS -/

section ValueOfInformation

variable {S D : Type*}

/-- Expected objective `∑ s, p s * f s (x s)` of a scenario-indexed decision `x`. -/
def expectedObj [Fintype S] (p : S → ℝ) (f : S → D → ℝ) (x : S → D) : ℝ :=
  ∑ s, p s * f s (x s)

lemma expectedObj_def [Fintype S] (p : S → ℝ) (f : S → D → ℝ) (x : S → D) :
    expectedObj p f x = ∑ s, p s * f s (x s) :=
  rfl

/-- Set of scenario-wise feasible policies `x : S → D` satisfying `x s ∈ F s` for every `s`. -/
def scenarioFeasible (F : S → Set D) : Set (S → D) :=
  {x | ∀ s, x s ∈ F s}

lemma scenarioFeasible_def (F : S → Set D) :
    scenarioFeasible F = {x | ∀ s, x s ∈ F s} :=
  rfl

lemma mem_scenarioFeasible {F : S → Set D} {x : S → D} :
    x ∈ scenarioFeasible F ↔ ∀ s, x s ∈ F s :=
  Iff.rfl

/-- Wait-and-See (perfect-information) value `∑ s, p s * sSup (f s '' F s)`. -/
noncomputable def wsValue [Fintype S] (p : S → ℝ) (f : S → D → ℝ) (F : S → Set D) : ℝ :=
  ∑ s, p s * sSup (f s '' F s)

lemma wsValue_def [Fintype S] (p : S → ℝ) (f : S → D → ℝ) (F : S → Set D) :
    wsValue p f F = ∑ s, p s * sSup (f s '' F s) :=
  rfl

/-- Recourse-problem (stochastic) optimal value subject to scenario feasibility and a
non-anticipativity set `NA`. -/
noncomputable def rpValue [Fintype S] (p : S → ℝ) (f : S → D → ℝ) (F : S → Set D)
    (NA : Set (S → D)) : ℝ :=
  sSup (expectedObj p f '' (scenarioFeasible F ∩ NA))

lemma rpValue_def [Fintype S] (p : S → ℝ) (f : S → D → ℝ) (F : S → Set D) (NA : Set (S → D)) :
    rpValue p f F NA = sSup (expectedObj p f '' (scenarioFeasible F ∩ NA)) :=
  rfl

/-- Expected Value of Perfect Information `EVPI = WS - RP` in maximization form. -/
noncomputable def evpi [Fintype S] (p : S → ℝ) (f : S → D → ℝ) (F : S → Set D)
    (NA : Set (S → D)) : ℝ :=
  wsValue p f F - rpValue p f F NA

lemma evpi_def [Fintype S] (p : S → ℝ) (f : S → D → ℝ) (F : S → Set D) (NA : Set (S → D)) :
    evpi p f F NA = wsValue p f F - rpValue p f F NA :=
  rfl

/-- Value of the Stochastic Solution `VSS = RP - expectedObj p f xDet` relative to a reference
policy `xDet` (such as the evaluated expected-value solution). -/
noncomputable def vss [Fintype S] (p : S → ℝ) (f : S → D → ℝ) (F : S → Set D)
    (NA : Set (S → D)) (xDet : S → D) : ℝ :=
  rpValue p f F NA - expectedObj p f xDet

lemma vss_def [Fintype S] (p : S → ℝ) (f : S → D → ℝ) (F : S → Set D) (NA : Set (S → D))
    (xDet : S → D) :
    vss p f F NA xDet = rpValue p f F NA - expectedObj p f xDet :=
  rfl

/-- Every scenario-feasible policy has expected objective bounded above by `wsValue`. -/
theorem expectedObj_le_wsValue [Fintype S] {p : S → ℝ} {f : S → D → ℝ} {F : S → Set D}
    {x : S → D} (hp : ∀ s, 0 ≤ p s) (hbdd : ∀ s, BddAbove (f s '' F s))
    (hx : x ∈ scenarioFeasible F) :
    expectedObj p f x ≤ wsValue p f F := by
  rw [expectedObj_def, wsValue_def]
  refine Finset.sum_le_sum fun s _ ↦ ?_
  exact mul_le_mul_of_nonneg_left (le_csSup (hbdd s) ⟨x s, hx s, rfl⟩) (hp s)

/-- Upper boundedness of the expected objective over all scenario-feasible policies. -/
theorem bddAbove_expectedObj_scenarioFeasible [Fintype S] {p : S → ℝ} {f : S → D → ℝ}
    {F : S → Set D} (hp : ∀ s, 0 ≤ p s) (hbdd : ∀ s, BddAbove (f s '' F s)) :
    BddAbove (expectedObj p f '' scenarioFeasible F) := by
  refine ⟨wsValue p f F, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  exact expectedObj_le_wsValue hp hbdd hx

/-- Upper boundedness of the expected objective over non-anticipative feasible policies. -/
theorem bddAbove_expectedObj_image [Fintype S] {p : S → ℝ} {f : S → D → ℝ} {F : S → Set D}
    {NA : Set (S → D)} (hp : ∀ s, 0 ≤ p s) (hbdd : ∀ s, BddAbove (f s '' F s)) :
    BddAbove (expectedObj p f '' (scenarioFeasible F ∩ NA)) :=
  (bddAbove_expectedObj_scenarioFeasible hp hbdd).mono
    (Set.image_mono Set.inter_subset_left)

/-- The Wait-and-See value equals the supremum of expected objectives over all scenario-feasible
policies without non-anticipativity constraints. -/
theorem wsValue_eq_sSup_scenarioFeasible [Fintype S] {p : S → ℝ} {f : S → D → ℝ} {F : S → Set D}
    (hp : ∀ s, 0 ≤ p s) (hne : ∀ s, (F s).Nonempty) (hbdd : ∀ s, BddAbove (f s '' F s)) :
    wsValue p f F = sSup (expectedObj p f '' scenarioFeasible F) := by
  have hne_all : (scenarioFeasible F).Nonempty := by
    choose x hx using hne
    exact ⟨x, hx⟩
  refine le_antisymm ?_ ?_
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    let P : ℝ := ∑ s, p s
    have hP_nonneg : 0 ≤ P := Finset.sum_nonneg fun s _ ↦ hp s
    let δ : ℝ := ε / (P + 1)
    have hδ_pos : 0 < δ := div_pos hε (by linarith)
    have hex : ∀ s, ∃ d ∈ F s, sSup (f s '' F s) - δ < f s d := by
      intro s
      have hsne : (f s '' F s).Nonempty := (hne s).image (f s)
      obtain ⟨y, ⟨d, hd, rfl⟩, hy⟩ := exists_lt_of_lt_csSup hsne (sub_lt_self _ hδ_pos)
      exact ⟨d, hd, hy⟩
    choose x hxF hxgt using hex
    have hle_sup : expectedObj p f x ≤ sSup (expectedObj p f '' scenarioFeasible F) :=
      le_csSup (bddAbove_expectedObj_scenarioFeasible hp hbdd) ⟨x, hxF, rfl⟩
    have hsum :
        wsValue p f F - P * δ ≤ expectedObj p f x := by
      rw [wsValue_def, expectedObj_def]
      have hsub :
          (∑ s, p s * sSup (f s '' F s)) - P * δ =
            ∑ s, p s * (sSup (f s '' F s) - δ) := by
        simp only [P, Finset.sum_mul, ← Finset.sum_sub_distrib, mul_sub]
      rw [hsub]
      exact Finset.sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_left (le_of_lt (hxgt s)) (hp s)
    have hPδ : P * δ ≤ ε := by
      have hP1 : (0 : ℝ) < P + 1 := by linarith
      calc
        P * (ε / (P + 1)) = (P / (P + 1)) * ε := by ring
        _ ≤ 1 * ε := by
          gcongr
          exact (div_le_one hP1).mpr (by linarith)
        _ = ε := one_mul ε
    linarith
  · refine csSup_le (hne_all.image _) ?_
    rintro _ ⟨x, hx, rfl⟩
    exact expectedObj_le_wsValue hp hbdd hx

/-- The recourse-problem value never exceeds the Wait-and-See value (`RP ≤ WS`). -/
theorem rpValue_le_wsValue [Fintype S] {p : S → ℝ} {f : S → D → ℝ} {F : S → Set D}
    {NA : Set (S → D)} (hp : ∀ s, 0 ≤ p s) (hbdd : ∀ s, BddAbove (f s '' F s))
    (hne : (scenarioFeasible F ∩ NA).Nonempty) :
    rpValue p f F NA ≤ wsValue p f F := by
  rw [rpValue_def]
  refine csSup_le (hne.image _) ?_
  rintro _ ⟨x, ⟨hxF, _⟩, rfl⟩
  exact expectedObj_le_wsValue hp hbdd hxF

/-- Expected Value of Perfect Information is nonnegative (`0 ≤ EVPI`). -/
theorem evpi_nonneg [Fintype S] {p : S → ℝ} {f : S → D → ℝ} {F : S → Set D} {NA : Set (S → D)}
    (hp : ∀ s, 0 ≤ p s) (hbdd : ∀ s, BddAbove (f s '' F s))
    (hne : (scenarioFeasible F ∩ NA).Nonempty) :
    0 ≤ evpi p f F NA :=
  sub_nonneg.mpr (rpValue_le_wsValue hp hbdd hne)

/-- Every feasible non-anticipative policy achieves expected objective at most `RP`. -/
theorem expectedObj_le_rpValue [Fintype S] {p : S → ℝ} {f : S → D → ℝ} {F : S → Set D}
    {NA : Set (S → D)} {xDet : S → D} (hp : ∀ s, 0 ≤ p s)
    (hbdd : ∀ s, BddAbove (f s '' F s)) (hx : xDet ∈ scenarioFeasible F ∩ NA) :
    expectedObj p f xDet ≤ rpValue p f F NA :=
  le_csSup (bddAbove_expectedObj_image hp hbdd) ⟨xDet, hx, rfl⟩

/-- Value of the Stochastic Solution is nonnegative (`0 ≤ VSS`) for any feasible non-anticipative
reference policy. -/
theorem vss_nonneg [Fintype S] {p : S → ℝ} {f : S → D → ℝ} {F : S → Set D} {NA : Set (S → D)}
    {xDet : S → D} (hp : ∀ s, 0 ≤ p s) (hbdd : ∀ s, BddAbove (f s '' F s))
    (hx : xDet ∈ scenarioFeasible F ∩ NA) :
    0 ≤ vss p f F NA xDet :=
  sub_nonneg.mpr (expectedObj_le_rpValue hp hbdd hx)

/-- The Birge–Louveaux inequality chain `EEV ≤ RP ≤ WS` in maximization form. -/
theorem expectedObj_le_rpValue_le_wsValue [Fintype S] {p : S → ℝ} {f : S → D → ℝ} {F : S → Set D}
    {NA : Set (S → D)} {xDet : S → D} (hp : ∀ s, 0 ≤ p s)
    (hbdd : ∀ s, BddAbove (f s '' F s)) (hx : xDet ∈ scenarioFeasible F ∩ NA) :
    expectedObj p f xDet ≤ rpValue p f F NA ∧ rpValue p f F NA ≤ wsValue p f F :=
  ⟨expectedObj_le_rpValue hp hbdd hx, rpValue_le_wsValue hp hbdd ⟨xDet, hx⟩⟩

/-- Additive decomposition `EVPI + VSS = WS - expectedObj p f xDet`. -/
theorem evpi_add_vss_eq [Fintype S] (p : S → ℝ) (f : S → D → ℝ) (F : S → Set D)
    (NA : Set (S → D)) (xDet : S → D) :
    evpi p f F NA + vss p f F NA xDet = wsValue p f F - expectedObj p f xDet := by
  rw [evpi_def, vss_def]
  ring

/-- Enlarging scenario feasible sets or relaxing non-anticipativity monotonically increases `RP`. -/
theorem rpValue_mono_feasible [Fintype S] {p : S → ℝ} {f : S → D → ℝ}
    {F₁ F₂ : S → Set D} {NA₁ NA₂ : Set (S → D)}
    (hp : ∀ s, 0 ≤ p s) (hbdd₂ : ∀ s, BddAbove (f s '' F₂ s))
    (hne₁ : (scenarioFeasible F₁ ∩ NA₁).Nonempty)
    (hF : ∀ s, F₁ s ⊆ F₂ s) (hNA : NA₁ ⊆ NA₂) :
    rpValue p f F₁ NA₁ ≤ rpValue p f F₂ NA₂ := by
  rw [rpValue_def, rpValue_def]
  refine csSup_le_csSup (bddAbove_expectedObj_image hp hbdd₂) (hne₁.image _) ?_
  refine Set.image_mono fun x hx ↦ ⟨fun s ↦ hF s (hx.1 s), hNA hx.2⟩

/-- Enlarging scenario feasible sets monotonically increases `WS`. -/
theorem wsValue_mono_feasible [Fintype S] {p : S → ℝ} {f : S → D → ℝ} {F₁ F₂ : S → Set D}
    (hp : ∀ s, 0 ≤ p s) (hne₁ : ∀ s, (F₁ s).Nonempty)
    (hbdd₂ : ∀ s, BddAbove (f s '' F₂ s)) (hF : ∀ s, F₁ s ⊆ F₂ s) :
    wsValue p f F₁ ≤ wsValue p f F₂ := by
  rw [wsValue_def, wsValue_def]
  refine Finset.sum_le_sum fun s _ ↦ ?_
  exact mul_le_mul_of_nonneg_left
    (csSup_le_csSup (hbdd₂ s) ((hne₁ s).image _) (Set.image_mono (hF s))) (hp s)

/-- When non-anticipativity imposes no restriction (`NA = Set.univ`), `EVPI = 0`. -/
theorem evpi_eq_zero_of_univ [Fintype S] {p : S → ℝ} {f : S → D → ℝ} {F : S → Set D}
    (hp : ∀ s, 0 ≤ p s) (hne : ∀ s, (F s).Nonempty) (hbdd : ∀ s, BddAbove (f s '' F s)) :
    evpi p f F Set.univ = 0 := by
  rw [evpi_def, rpValue_def, Set.inter_univ, wsValue_eq_sSup_scenarioFeasible hp hne hbdd, sub_self]

/-- Strict separation witness on a two-scenario newsvendor problem (`Fin 2`): with equal weights
`1/2`, demands `![0, 2]`, feasible orders `q ∈ [0, 2]`, profit `3 * min q d - q`, and constant
non-anticipative ordering, the mean-demand solution `q = 1` gives `EEV = 1/2`, the recourse
optimum gives `RP = 1`, and perfect information gives `WS = 2`, so `VSS = 1/2 > 0` and
`EVPI = 1 > 0`. -/
theorem evpi_vss_strict_witness :
    let p : Fin 2 → ℝ := fun _ ↦ (1 : ℝ) / 2
    let d : Fin 2 → ℝ := ![0, 2]
    let f : Fin 2 → ℝ → ℝ := fun s q ↦ 3 * min q (d s) - q
    let F : Fin 2 → Set ℝ := fun _ ↦ Set.Icc 0 2
    let NA : Set (Fin 2 → ℝ) := {x | x 0 = x 1}
    let xDet : Fin 2 → ℝ := fun _ ↦ 1
    expectedObj p f xDet = 1 / 2 ∧
      rpValue p f F NA = 1 ∧
      wsValue p f F = 2 ∧
      vss p f F NA xDet = 1 / 2 ∧
      evpi p f F NA = 1 ∧
      0 < vss p f F NA xDet ∧
      0 < evpi p f F NA := by
  intro p d f F NA xDet
  have hexp : expectedObj p f xDet = 1 / 2 := by
    simp [expectedObj, p, f, d, xDet, Fin.sum_univ_two]
    norm_num
  have hsup0 : sSup (f 0 '' F 0) = 0 := by
    refine le_antisymm ?_ ?_
    · refine csSup_le ⟨f 0 0, ⟨0, ⟨by norm_num, by norm_num⟩, rfl⟩⟩ ?_
      rintro _ ⟨q, ⟨hq0, _⟩, rfl⟩
      simp only [f, d, Matrix.cons_val_zero, min_eq_right hq0]
      linarith
    · refine le_csSup ?_ ⟨0, ⟨by norm_num, by norm_num⟩, by simp [f, d]⟩
      refine ⟨0, ?_⟩
      rintro _ ⟨q, ⟨hq0, _⟩, rfl⟩
      simp only [f, d, Matrix.cons_val_zero, min_eq_right hq0]
      linarith
  have hsup1 : sSup (f 1 '' F 1) = 4 := by
    refine le_antisymm ?_ ?_
    · refine csSup_le ⟨f 1 2, ⟨2, ⟨by norm_num, by norm_num⟩, rfl⟩⟩ ?_
      rintro _ ⟨q, ⟨_, hq2⟩, rfl⟩
      simp only [f, d, Matrix.cons_val_one, Matrix.cons_val_zero, min_eq_left hq2]
      linarith
    · refine le_csSup ?_ ⟨2, ⟨by norm_num, by norm_num⟩, by norm_num [f, d]⟩
      refine ⟨4, ?_⟩
      rintro _ ⟨q, ⟨_, hq2⟩, rfl⟩
      simp only [f, d, Matrix.cons_val_one, Matrix.cons_val_zero, min_eq_left hq2]
      linarith
  have hws : wsValue p f F = 2 := by
    rw [wsValue_def, Fin.sum_univ_two, hsup0, hsup1]
    simp only [p]
    norm_num
  have hrp : rpValue p f F NA = 1 := by
    have hmem2 : (fun _ : Fin 2 ↦ (2 : ℝ)) ∈ scenarioFeasible F ∩ NA :=
      ⟨fun _ ↦ ⟨by norm_num, by norm_num⟩, rfl⟩
    have hval2 : expectedObj p f (fun _ ↦ 2) = 1 := by
      simp [expectedObj, p, f, d, Fin.sum_univ_two]
      norm_num
    have hbdd : BddAbove (expectedObj p f '' (scenarioFeasible F ∩ NA)) := by
      refine ⟨1, ?_⟩
      rintro _ ⟨x, ⟨hxF, hxNA⟩, rfl⟩
      have hx0 : 0 ≤ x 0 := (hxF 0).1
      have hx2 : x 0 ≤ 2 := (hxF 0).2
      have hxeq : x 1 = x 0 := hxNA.symm
      rw [expectedObj_def, Fin.sum_univ_two, hxeq]
      simp only [p, f, d, Matrix.cons_val_zero, Matrix.cons_val_one,
        min_eq_right hx0, min_eq_left hx2]
      linarith
    rw [rpValue_def]
    refine le_antisymm ?_ ?_
    · refine csSup_le ⟨1, ⟨fun _ ↦ 2, hmem2, hval2⟩⟩ ?_
      rintro _ ⟨x, ⟨hxF, hxNA⟩, rfl⟩
      have hx0 : 0 ≤ x 0 := (hxF 0).1
      have hx2 : x 0 ≤ 2 := (hxF 0).2
      have hxeq : x 1 = x 0 := hxNA.symm
      rw [expectedObj_def, Fin.sum_univ_two, hxeq]
      simp only [p, f, d, Matrix.cons_val_zero, Matrix.cons_val_one,
        min_eq_right hx0, min_eq_left hx2]
      linarith
    · exact le_csSup hbdd ⟨fun _ ↦ 2, hmem2, hval2⟩
  have hvss : vss p f F NA xDet = 1 / 2 := by
    rw [vss_def, hrp, hexp]
    norm_num
  have hevpi : evpi p f F NA = 1 := by
    rw [evpi_def, hws, hrp]
    norm_num
  exact ⟨hexp, hrp, hws, hvss, hevpi, by linarith, by linarith⟩

end ValueOfInformation

end StochasticProgramming
