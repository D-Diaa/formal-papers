/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.AnalyticOMinimality.ExpansionBridge.Pfaffian
public import PaperLib.Meta.Megatheorem
public import Mathlib.NumberTheory.Real.Irrational

import PaperLib.Analysis.AnalyticOMinimality.AnalyticOMinimality
import PaperLib.Analysis.AnalyticOMinimality.AnalyticPowerField
import PaperLib.Analysis.AnalyticOMinimality.GabrielovComplement
import PaperLib.Analysis.AnalyticOMinimality.PowerField.PowerComplete
import PaperLib.Analysis.AnalyticOMinimality.PowerFieldQE
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Gabrielov's Complement Theorem, $\mathbb{R}_{\mathrm{an}}$, and Miller's Power-Field Expansions

Declares the canonical missing-pillar `megatheorem`s for:
1. **Gabrielov's Theorem of the Complement, Model Completeness, First-Order O-Minimality, and
   Denef–van den Dries Rational Exponents for $\mathbb{R}_{\mathrm{an}}$**
   (`Real.gabrielov_subanalytic_oMinimal`);
2. **Miller's Polynomially Bounded Analytic Power-Field Expansions $\mathbb{R}_{\mathrm{an}}^K$**
   (`Real.miller_analyticPowerField_oMinimal`); and
3. **Miller–Bianconi Pure Power-Field Expansions $\mathbb{R}^K$**
   (`Real.miller_powerField_oMinimal`);
derives their standard `@[megatheorem_corollary]` consequences (existential definable-set
elimination, compact-box analytic definability, non-definability of global $\sin$, $\exp$, and
irrational powers, faithful order-embeddings of the real subfield lattice into polynomially bounded
o-minimal structures, strict separation from $\mathbb{R}_{\mathrm{an}}$, non-Pfaffianity, and
power-law asymptotics), and proves unmarked (under standard Lean axioms) base-case and
hypothesis-sharpness witnesses.

## Main declarations

* `Real.gabrielov_subanalytic_oMinimal`, `Real.miller_analyticPowerField_oMinimal`,
  `Real.miller_powerField_oMinimal`: canonical `megatheorem` pillars.
* `Real.isModelComplete_restrictedAnalytic`, `Real.isOMinimal_restrictedAnalytic`,
  `Real.restrictedAnalyticOMinimalStructure`, `Real.restrictedAnalyticOMinimalStructure_def`,
  `Real.mem_restrictedAnalyticOMinimalStructure_definableSets_iff`,
  `Real.isExpansion_restrictedAnalyticOMinimalStructure`,
  `Real.isPolynomiallyBounded_restrictedAnalyticOMinimalStructure`,
  `Real.definableExponents_restrictedAnalyticOMinimalStructure`,
  `Real.hasExistentialDefinableElimination_restrictedAnalytic`,
  `Real.isDefinableFun_compactBox_restrictedAnalytic_of_analyticOnNhd`,
  `Real.not_isDefinableFun_sin_restrictedAnalytic`,
  `Real.not_isEventuallyDefinableFun_exp_restrictedAnalytic`,
  `Real.not_isDefinableFun_exp_restrictedAnalytic`,
  `Real.not_eventuallyDefinable_irrational_rpow_restrictedAnalytic`,
  `Real.not_isPfaffianClosed_restrictedAnalyticOMinimalStructure`,
  `Real.exists_unique_power_asymptotics_restrictedAnalytic`.
* `Real.isModelComplete_anPower`, `Real.isOMinimal_anPower`, `Real.anPowerOMinimalStructure`,
  `Real.anPowerOMinimalStructure_def`, `Real.mem_anPowerOMinimalStructure_definableSets_iff`,
  `Real.isExpansion_anPowerOMinimalStructure`,
  `Real.isPolynomiallyBounded_anPowerOMinimalStructure`,
  `Real.definableExponents_anPowerOMinimalStructure`,
  `Real.hasExistentialDefinableElimination_anPower`, `Real.anPowerOMinimalStructure_le_iff`,
  `Real.anPowerOMinimalStructure_definableSets_subset_iff_le`,
  `Real.anPowerOMinimalStructure_eq_iff`, `Real.restrictedAnalyticOMinimalStructure_le_anPower`,
  `Real.anPowerOMinimalStructure_ne_restrictedAnalytic_of_irrational`,
  `Real.restrictedAnalyticOMinimalStructure_lt_anPower_of_irrational`,
  `Real.not_isPfaffianClosed_anPowerOMinimalStructure`,
  `Real.not_isEventuallyDefinableFun_exp_anPower`,
  `Real.exists_unique_power_asymptotics_anPower`.
* `Real.isModelComplete_powerField`, `Real.isOMinimal_powerField`,
  `Real.powerFieldOMinimalStructure`, `Real.powerFieldOMinimalStructure_def`,
  `Real.mem_powerFieldOMinimalStructure_definableSets_iff`,
  `Real.isExpansion_powerFieldOMinimalStructure`,
  `Real.isPolynomiallyBounded_powerFieldOMinimalStructure`,
  `Real.definableExponents_powerFieldOMinimalStructure`,
  `Real.hasExistentialDefinableElimination_powerField`, `Real.powerFieldOMinimalStructure_le_iff`,
  `Real.powerFieldOMinimalStructure_definableSets_subset_iff_le`,
  `Real.powerFieldOMinimalStructure_eq_iff`, `Real.not_isEventuallyDefinableFun_exp_powerField`,
  `Real.not_isPfaffianClosed_powerFieldOMinimalStructure`,
  `Real.powerFieldOMinimalStructure_le_anPower`,
  `Real.powerFieldOMinimalStructure_definableSets_subset_anPower`,
  `Real.exists_unique_power_asymptotics_powerField`.
* `Real.gabrielov_baseCase_emptyFamily`, `Real.miller_powerField_baseCase_bot`,
  `Real.unrestrictedAnalyticFamily`, `Real.sinUnaryFun_mem_unrestrictedAnalyticFamily`,
  `Real.not_isOMinimal_unrestrictedAnalyticFamily`: unmarked (under standard Lean axioms) base-case
  and sharpness
  witnesses.
-/

@[expose] public section

namespace Real

open FirstOrder FirstOrder.Language Topology Filter

/-! ### Section 1: Canonical Gabrielov and Miller Megatheorems -/

/-- **Gabrielov's Theorem of the Complement, Model Completeness, First-Order O-Minimality, and
Denef–van den Dries Rational Exponents for $\mathbb{R}_{\mathrm{an}}$**:
1. existentially definable subsets of $\mathbb{R}^n$ in `Real.restrictedAnalyticFamily` are closed
   under complement, and `realExpansionTheory restrictedAnalyticFamily` is model-complete;
2. `realExpansion restrictedAnalyticFamily` is first-order o-minimal on $\mathbb{R}$;
3. the induced geometric o-minimal structure on $\mathbb{R}$ is polynomially bounded with rational
   exponent field `Set.range (Rat.cast : ℚ → ℝ)`. -/
theorem gabrielov_subanalytic_oMinimal :
    (∀ (n : ℕ) (S : Set (Fin n → ℝ)),
      IsExistentialDefinableIn restrictedAnalyticFamily S →
        IsExistentialDefinableIn restrictedAnalyticFamily Sᶜ) ∧
    (realExpansionTheory restrictedAnalyticFamily).IsModelComplete ∧
    ∃ hOmin : (realExpansion restrictedAnalyticFamily).IsOMinimal ℝ,
      (toOMinimalStructureOfRealExpansion hOmin).IsPolynomiallyBounded ∧
      (toOMinimalStructureOfRealExpansion hOmin).definableExponents =
        Set.range (Rat.cast : ℚ → ℝ) :=
  ⟨isExistentialDefinableIn_compl_restrictedAnalytic,
   isModelComplete_realExpansionTheory_restrictedAnalytic,
   ⟨isOMinimal_restrictedAnalytic_real,
    isPolynomiallyBounded_restrictedAnalytic,
    definableExponents_restrictedAnalytic⟩⟩

/-- **Miller's Polynomially Bounded Analytic Power-Field Theorem for $\mathbb{R}_{\mathrm{an}}^K$**:
for every subfield `K : Subfield ℝ`:
1. existentially definable subsets of $\mathbb{R}^n$ in `Real.anPowerFamily K` are closed under
   complement, and `realExpansionTheory (anPowerFamily K)` is model-complete;
2. `realExpansion (anPowerFamily K)` is first-order o-minimal on $\mathbb{R}$;
3. the induced geometric o-minimal structure on $\mathbb{R}$ is polynomially bounded with exact
   exponent field `(K : Set ℝ)`. -/
theorem miller_analyticPowerField_oMinimal (K : Subfield ℝ) :
    (∀ (n : ℕ) (S : Set (Fin n → ℝ)),
      IsExistentialDefinableIn (anPowerFamily K) S →
        IsExistentialDefinableIn (anPowerFamily K) Sᶜ) ∧
    (realExpansionTheory (anPowerFamily K)).IsModelComplete ∧
    ∃ hOmin : (realExpansion (anPowerFamily K)).IsOMinimal ℝ,
      (toOMinimalStructureOfRealExpansion hOmin).IsPolynomiallyBounded ∧
      (toOMinimalStructureOfRealExpansion hOmin).definableExponents = ↑K :=
  miller_analyticPowerField_oMinimal_proof K

/-- **Miller–Bianconi Pure Power-Field Theorem for $\mathbb{R}^K$**:
for every subfield `K : Subfield ℝ`:
1. existentially definable subsets of $\mathbb{R}^n$ in `Real.powerFunctionFamily K` are closed
   under complement, and `realExpansionTheory (powerFunctionFamily K)` is model-complete;
2. `realExpansion (powerFunctionFamily K)` is first-order o-minimal on $\mathbb{R}$;
3. the induced geometric o-minimal structure on $\mathbb{R}$ is polynomially bounded with exact
   exponent field `(K : Set ℝ)`. -/
theorem miller_powerField_oMinimal (K : Subfield ℝ) :
    (∀ (n : ℕ) (S : Set (Fin n → ℝ)),
      IsExistentialDefinableIn (powerFunctionFamily K) S →
        IsExistentialDefinableIn (powerFunctionFamily K) Sᶜ) ∧
    (realExpansionTheory (powerFunctionFamily K)).IsModelComplete ∧
    ∃ hOmin : (realExpansion (powerFunctionFamily K)).IsOMinimal ℝ,
      (toOMinimalStructureOfRealExpansion hOmin).IsPolynomiallyBounded ∧
      (toOMinimalStructureOfRealExpansion hOmin).definableExponents = ↑K :=
  miller_powerField_oMinimal_proved K

/-! ### Section 2: Standard Corollaries for $\mathbb{R}_{\mathrm{an}}$ -/

/-- The complete first-order theory of $\mathbb{R}_{\mathrm{an}}$ is model-complete. -/
theorem isModelComplete_restrictedAnalytic :
    (realExpansionTheory restrictedAnalyticFamily).IsModelComplete :=
  gabrielov_subanalytic_oMinimal.2.1

/-- First-order o-minimality of $\mathbb{R}_{\mathrm{an}}$ on `ℝ`. -/
theorem isOMinimal_restrictedAnalytic :
    (realExpansion restrictedAnalyticFamily).IsOMinimal ℝ :=
  gabrielov_subanalytic_oMinimal.2.2.choose

/-- The canonical geometric o-minimal structure $\mathbb{R}_{\mathrm{an}}$ on `ℝ`. -/
def restrictedAnalyticOMinimalStructure : Real.OMinimalStructure :=
  toOMinimalStructureOfRealExpansion isOMinimal_restrictedAnalytic

/-- Defining equation of `Real.restrictedAnalyticOMinimalStructure`. -/
lemma restrictedAnalyticOMinimalStructure_def :
    restrictedAnalyticOMinimalStructure =
      toOMinimalStructureOfRealExpansion isOMinimal_restrictedAnalytic := rfl

/-- Membership in `restrictedAnalyticOMinimalStructure.definableSets n` coincides with
`ℝ`-definability in `realExpansion restrictedAnalyticFamily`. -/
@[simp, grind =]
lemma mem_restrictedAnalyticOMinimalStructure_definableSets_iff {n : ℕ} {S : Set (Fin n → ℝ)} :
    S ∈ restrictedAnalyticOMinimalStructure.definableSets n ↔
      (Set.univ : Set ℝ).Definable (realExpansion restrictedAnalyticFamily) S := by
  rw [restrictedAnalyticOMinimalStructure_def,
    mem_toOMinimalStructureOfRealExpansion_definableSets_iff]

/-- The geometric o-minimal structure $\mathbb{R}_{\mathrm{an}}$ expands
`Real.restrictedAnalyticFamily`. -/
theorem isExpansion_restrictedAnalyticOMinimalStructure :
    restrictedAnalyticOMinimalStructure.IsExpansion restrictedAnalyticFamily :=
  isExpansion_toOMinimalStructureOfRealExpansion isOMinimal_restrictedAnalytic

/-- Polynomial boundedness of $\mathbb{R}_{\mathrm{an}}$. -/
theorem isPolynomiallyBounded_restrictedAnalyticOMinimalStructure :
    restrictedAnalyticOMinimalStructure.IsPolynomiallyBounded :=
  gabrielov_subanalytic_oMinimal.2.2.choose_spec.1

/-- The subfield of definable exponents of $\mathbb{R}_{\mathrm{an}}$ is `ℚ`. -/
theorem definableExponents_restrictedAnalyticOMinimalStructure :
    restrictedAnalyticOMinimalStructure.definableExponents = Set.range (Rat.cast : ℚ → ℝ) :=
  gabrielov_subanalytic_oMinimal.2.2.choose_spec.2

/-- Every $\mathbb{R}$-definable subset of $\mathbb{R}^n$ in $\mathbb{R}_{\mathrm{an}}$ is
existentially definable (`HasExistentialDefinableElimination`). -/
theorem hasExistentialDefinableElimination_restrictedAnalytic :
    HasExistentialDefinableElimination restrictedAnalyticFamily :=
  hasExistentialDefinableElimination_iff_compl_closed.mpr gabrielov_subanalytic_oMinimal.1

/-- Every function real-analytic on an open neighborhood of a nondegenerate compact box
`Real.compactBox a b` is definable on that box in $\mathbb{R}_{\mathrm{an}}$. -/
theorem isDefinableFun_compactBox_restrictedAnalytic_of_analyticOnNhd
    {m : ℕ} {a b : Fin m → ℝ} (hab : ∀ i, a i < b i) {U : Set (Fin m → ℝ)} (hU : IsOpen U)
    (hBox : compactBox a b ⊆ U) {g : (Fin m → ℝ) → ℝ} (hg : AnalyticOnNhd ℝ g U) :
    restrictedAnalyticOMinimalStructure.IsDefinableFun (compactBox a b) g :=
  OMinimalStructure.isDefinableFun_compactBox_of_analyticOnNhd
    isExpansion_restrictedAnalyticOMinimalStructure hab hU hBox hg

/-- The global sine function `Real.sinUnaryFun` is not definable in $\mathbb{R}_{\mathrm{an}}$. -/
theorem not_isDefinableFun_sin_restrictedAnalytic :
    ¬ restrictedAnalyticOMinimalStructure.IsDefinableFun Set.univ sinUnaryFun := by
  rw [sinUnaryFun_def]
  exact restrictedAnalyticOMinimalStructure.not_isDefinableFun_sin

/-- `Real.exp` is not eventually definable at $+\infty$ in $\mathbb{R}_{\mathrm{an}}$. -/
theorem not_isEventuallyDefinableFun_exp_restrictedAnalytic :
    ¬ restrictedAnalyticOMinimalStructure.IsEventuallyDefinableFun Real.exp :=
  fun hexp ↦ OMinimalStructure.not_isPolynomiallyBounded_of_eventuallyDefinable_exp hexp
    isPolynomiallyBounded_restrictedAnalyticOMinimalStructure

/-- The global exponential `Real.expUnaryFun` is not definable in $\mathbb{R}_{\mathrm{an}}$. -/
theorem not_isDefinableFun_exp_restrictedAnalytic :
    ¬ restrictedAnalyticOMinimalStructure.IsDefinableFun Set.univ expUnaryFun :=
  fun hexp ↦ not_isEventuallyDefinableFun_exp_restrictedAnalytic
    ⟨0, (hexp.mono (OMinimalStructure.IsDefinable.const_lt_coord _ 0 0)
      (Set.subset_univ _)).congr fun x _ ↦ expUnaryFun_apply x⟩

/-- No irrational power function `t ↦ t ^ r` is eventually definable in
$\mathbb{R}_{\mathrm{an}}$. -/
theorem not_eventuallyDefinable_irrational_rpow_restrictedAnalytic
    {r : ℝ} (hr : Irrational r) :
    ¬ restrictedAnalyticOMinimalStructure.IsEventuallyDefinableFun (fun t : ℝ ↦ t ^ r) := by
  rw [← OMinimalStructure.mem_definableExponents_iff,
    definableExponents_restrictedAnalyticOMinimalStructure]
  exact hr

/-- $\mathbb{R}_{\mathrm{an}}$ is not Pfaffian closed. -/
theorem not_isPfaffianClosed_restrictedAnalyticOMinimalStructure :
    ¬ restrictedAnalyticOMinimalStructure.IsPfaffianClosed :=
  OMinimalStructure.not_isPfaffianClosed_of_isPolynomiallyBounded
    isPolynomiallyBounded_restrictedAnalyticOMinimalStructure

/-- Power-law asymptotics with rational exponents in $\mathbb{R}_{\mathrm{an}}$. -/
theorem exists_unique_power_asymptotics_restrictedAnalytic {f : ℝ → ℝ}
    (hf : restrictedAnalyticOMinimalStructure.IsEventuallyDefinableFun f)
    (hne : ∀ᶠ t in atTop, f t ≠ 0) :
    ∃ a > (0 : ℝ), ∃ f' : ℝ → ℝ,
      restrictedAnalyticOMinimalStructure.IsDefinableFun {t : Fin 1 → ℝ | a < t 0}
        (fun t ↦ f' (t 0)) ∧
      (∀ x > a, HasDerivAt f (f' x) x) ∧
      ∃! e : ℝ, ∃! c : ℝ,
        e ∈ Set.range (Rat.cast : ℚ → ℝ) ∧ c ≠ 0 ∧
        Tendsto (fun x ↦ f x * x ^ (-e)) atTop (𝓝 c) ∧
        Tendsto (fun x ↦ (f x - c * x ^ e) / f x) atTop (𝓝 0) ∧
        Tendsto (fun x ↦ x * f' x / f x) atTop (𝓝 e) := by
  simpa only [definableExponents_restrictedAnalyticOMinimalStructure] using
    OMinimalStructure.exists_unique_power_asymptotics_of_isPolynomiallyBounded
      isPolynomiallyBounded_restrictedAnalyticOMinimalStructure hf hne

/-! ### Section 3: Standard Corollaries for $\mathbb{R}_{\mathrm{an}}^K$ -/

/-- The complete first-order theory of $\mathbb{R}_{\mathrm{an}}^K$ is model-complete. -/
theorem isModelComplete_anPower (K : Subfield ℝ) :
    (realExpansionTheory (anPowerFamily K)).IsModelComplete :=
  (miller_analyticPowerField_oMinimal K).2.1

/-- First-order o-minimality of $\mathbb{R}_{\mathrm{an}}^K$ on `ℝ`. -/
theorem isOMinimal_anPower (K : Subfield ℝ) :
    (realExpansion (anPowerFamily K)).IsOMinimal ℝ :=
  (miller_analyticPowerField_oMinimal K).2.2.choose

/-- The canonical geometric o-minimal structure $\mathbb{R}_{\mathrm{an}}^K$ on `ℝ`. -/
def anPowerOMinimalStructure (K : Subfield ℝ) : Real.OMinimalStructure :=
  toOMinimalStructureOfRealExpansion (isOMinimal_anPower K)

/-- Defining equation of `Real.anPowerOMinimalStructure`. -/
lemma anPowerOMinimalStructure_def (K : Subfield ℝ) :
    anPowerOMinimalStructure K = toOMinimalStructureOfRealExpansion (isOMinimal_anPower K) := rfl

/-- Membership in `(anPowerOMinimalStructure K).definableSets n` coincides with `ℝ`-definability
in `realExpansion (anPowerFamily K)`. -/
@[simp, grind =]
lemma mem_anPowerOMinimalStructure_definableSets_iff (K : Subfield ℝ) {n : ℕ}
    {S : Set (Fin n → ℝ)} :
    S ∈ (anPowerOMinimalStructure K).definableSets n ↔
      (Set.univ : Set ℝ).Definable (realExpansion (anPowerFamily K)) S := by
  rw [anPowerOMinimalStructure_def, mem_toOMinimalStructureOfRealExpansion_definableSets_iff]

/-- The geometric o-minimal structure $\mathbb{R}_{\mathrm{an}}^K$ expands `Real.anPowerFamily K`.
-/
theorem isExpansion_anPowerOMinimalStructure (K : Subfield ℝ) :
    (anPowerOMinimalStructure K).IsExpansion (anPowerFamily K) :=
  isExpansion_toOMinimalStructureOfRealExpansion (isOMinimal_anPower K)

/-- Polynomial boundedness of $\mathbb{R}_{\mathrm{an}}^K$. -/
theorem isPolynomiallyBounded_anPowerOMinimalStructure (K : Subfield ℝ) :
    (anPowerOMinimalStructure K).IsPolynomiallyBounded :=
  (miller_analyticPowerField_oMinimal K).2.2.choose_spec.1

/-- Exact exponent field of $\mathbb{R}_{\mathrm{an}}^K$: `definableExponents = ↑K`. -/
theorem definableExponents_anPowerOMinimalStructure (K : Subfield ℝ) :
    (anPowerOMinimalStructure K).definableExponents = ↑K :=
  (miller_analyticPowerField_oMinimal K).2.2.choose_spec.2

/-- Every $\mathbb{R}$-definable subset of $\mathbb{R}^n$ in $\mathbb{R}_{\mathrm{an}}^K$ is
existentially definable (`HasExistentialDefinableElimination`). -/
theorem hasExistentialDefinableElimination_anPower (K : Subfield ℝ) :
    HasExistentialDefinableElimination (anPowerFamily K) :=
  hasExistentialDefinableElimination_iff_compl_closed.mpr (miller_analyticPowerField_oMinimal K).1

/-- Faithful order-embedding of real subfields into polynomially bounded o-minimal structures via
$K \mapsto \mathbb{R}_{\mathrm{an}}^K$. -/
theorem anPowerOMinimalStructure_le_iff (K₁ K₂ : Subfield ℝ) :
    anPowerOMinimalStructure K₁ ≤ anPowerOMinimalStructure K₂ ↔ K₁ ≤ K₂ := by
  constructor
  · intro hle
    have hsub := OMinimalStructure.definableExponents_mono hle
    rw [definableExponents_anPowerOMinimalStructure,
      definableExponents_anPowerOMinimalStructure] at hsub
    exact hsub
  · intro hK
    rw [OMinimalStructure.le_def]
    intro n S hS
    rw [mem_anPowerOMinimalStructure_definableSets_iff] at hS ⊢
    exact realExpansion_definable_mono
      (fun m _ hf ↦ mem_anPowerFamily_iff.mpr
        ((mem_anPowerFamily_iff.mp hf).imp_right fun hp ↦ powerFunctionFamily_mono hK m hp)) hS

/-- Arity-wise subset form of `Real.anPowerOMinimalStructure_le_iff`. -/
theorem anPowerOMinimalStructure_definableSets_subset_iff_le (K₁ K₂ : Subfield ℝ) :
    (∀ n, (anPowerOMinimalStructure K₁).definableSets n ⊆
      (anPowerOMinimalStructure K₂).definableSets n) ↔ K₁ ≤ K₂ := by
  rw [← OMinimalStructure.le_def, anPowerOMinimalStructure_le_iff]

/-- Injectivity of $K \mapsto \mathbb{R}_{\mathrm{an}}^K$ on subfields of `ℝ`. -/
@[simp] theorem anPowerOMinimalStructure_eq_iff (K₁ K₂ : Subfield ℝ) :
    anPowerOMinimalStructure K₁ = anPowerOMinimalStructure K₂ ↔ K₁ = K₂ :=
  ⟨fun heq ↦ le_antisymm
      ((anPowerOMinimalStructure_le_iff K₁ K₂).mp heq.le)
      ((anPowerOMinimalStructure_le_iff K₂ K₁).mp heq.ge),
    fun h ↦ h ▸ rfl⟩

/-- Reduct inclusion $\mathbb{R}_{\mathrm{an}} \le \mathbb{R}_{\mathrm{an}}^K$ for every subfield
`K : Subfield ℝ`. -/
theorem restrictedAnalyticOMinimalStructure_le_anPower (K : Subfield ℝ) :
    restrictedAnalyticOMinimalStructure ≤ anPowerOMinimalStructure K := by
  rw [OMinimalStructure.le_def]
  intro n S hS
  rw [mem_restrictedAnalyticOMinimalStructure_definableSets_iff] at hS
  rw [mem_anPowerOMinimalStructure_definableSets_iff]
  exact realExpansion_definable_mono (fun _ _ hf ↦ mem_anPowerFamily_iff.mpr (Or.inl hf)) hS

/-- Any subfield `K` containing an irrational real yields an expansion $\mathbb{R}_{\mathrm{an}}^K$
distinct from $\mathbb{R}_{\mathrm{an}}$. -/
theorem anPowerOMinimalStructure_ne_restrictedAnalytic_of_irrational
    {K : Subfield ℝ} {r : ℝ} (hrK : r ∈ K) (hr : Irrational r) :
    anPowerOMinimalStructure K ≠ restrictedAnalyticOMinimalStructure := fun heq ↦ by
  have hmem : r ∈ (anPowerOMinimalStructure K).definableExponents := by
    rw [definableExponents_anPowerOMinimalStructure]; exact hrK
  rw [heq, definableExponents_restrictedAnalyticOMinimalStructure] at hmem
  exact hr hmem

/-- Strict separation $\mathbb{R}_{\mathrm{an}} < \mathbb{R}_{\mathrm{an}}^K$ whenever `K`
contains an irrational real. -/
theorem restrictedAnalyticOMinimalStructure_lt_anPower_of_irrational
    {K : Subfield ℝ} {r : ℝ} (hrK : r ∈ K) (hr : Irrational r) :
    restrictedAnalyticOMinimalStructure < anPowerOMinimalStructure K :=
  lt_of_le_of_ne (restrictedAnalyticOMinimalStructure_le_anPower K)
    (anPowerOMinimalStructure_ne_restrictedAnalytic_of_irrational hrK hr).symm

/-- No analytic power-field expansion $\mathbb{R}_{\mathrm{an}}^K$ is Pfaffian closed. -/
theorem not_isPfaffianClosed_anPowerOMinimalStructure (K : Subfield ℝ) :
    ¬ (anPowerOMinimalStructure K).IsPfaffianClosed :=
  OMinimalStructure.not_isPfaffianClosed_of_isPolynomiallyBounded
    (isPolynomiallyBounded_anPowerOMinimalStructure K)

/-- `Real.exp` is not eventually definable at $+\infty$ in $\mathbb{R}_{\mathrm{an}}^K$. -/
theorem not_isEventuallyDefinableFun_exp_anPower (K : Subfield ℝ) :
    ¬ (anPowerOMinimalStructure K).IsEventuallyDefinableFun Real.exp :=
  fun hexp ↦ OMinimalStructure.not_isPolynomiallyBounded_of_eventuallyDefinable_exp hexp
    (isPolynomiallyBounded_anPowerOMinimalStructure K)

/-- Power-law asymptotics with exponents in `K` for $\mathbb{R}_{\mathrm{an}}^K$. -/
theorem exists_unique_power_asymptotics_anPower (K : Subfield ℝ)
    {f : ℝ → ℝ} (hf : (anPowerOMinimalStructure K).IsEventuallyDefinableFun f)
    (hne : ∀ᶠ t in atTop, f t ≠ 0) :
    ∃ a > (0 : ℝ), ∃ f' : ℝ → ℝ,
      (anPowerOMinimalStructure K).IsDefinableFun {t : Fin 1 → ℝ | a < t 0}
        (fun t ↦ f' (t 0)) ∧
      (∀ x > a, HasDerivAt f (f' x) x) ∧
      ∃! e : ℝ, ∃! c : ℝ,
        e ∈ K ∧ c ≠ 0 ∧
        Tendsto (fun x ↦ f x * x ^ (-e)) atTop (𝓝 c) ∧
        Tendsto (fun x ↦ (f x - c * x ^ e) / f x) atTop (𝓝 0) ∧
        Tendsto (fun x ↦ x * f' x / f x) atTop (𝓝 e) := by
  simpa only [definableExponents_anPowerOMinimalStructure, SetLike.mem_coe] using
    OMinimalStructure.exists_unique_power_asymptotics_of_isPolynomiallyBounded
      (isPolynomiallyBounded_anPowerOMinimalStructure K) hf hne

/-! ### Section 4: Standard Corollaries for $\mathbb{R}^K$ -/

/-- The complete first-order theory of $\mathbb{R}^K$ is model-complete. -/
theorem isModelComplete_powerField (K : Subfield ℝ) :
    (realExpansionTheory (powerFunctionFamily K)).IsModelComplete :=
  (miller_powerField_oMinimal K).2.1

/-- First-order o-minimality of $\mathbb{R}^K$ on `ℝ`. -/
theorem isOMinimal_powerField (K : Subfield ℝ) :
    (realExpansion (powerFunctionFamily K)).IsOMinimal ℝ :=
  (miller_powerField_oMinimal K).2.2.choose

/-- The canonical geometric o-minimal structure $\mathbb{R}^K$ on `ℝ`. -/
def powerFieldOMinimalStructure (K : Subfield ℝ) :
    Real.OMinimalStructure :=
  toOMinimalStructureOfRealExpansion (isOMinimal_powerField K)

/-- Defining equation of `Real.powerFieldOMinimalStructure`. -/
lemma powerFieldOMinimalStructure_def (K : Subfield ℝ) :
    powerFieldOMinimalStructure K = toOMinimalStructureOfRealExpansion (isOMinimal_powerField K) :=
  rfl

/-- Membership in `(powerFieldOMinimalStructure K).definableSets n` coincides with
`ℝ`-definability in `realExpansion (powerFunctionFamily K)`. -/
@[simp, grind =]
lemma mem_powerFieldOMinimalStructure_definableSets_iff (K : Subfield ℝ) {n : ℕ}
    {S : Set (Fin n → ℝ)} :
    S ∈ (powerFieldOMinimalStructure K).definableSets n ↔
      (Set.univ : Set ℝ).Definable (realExpansion (powerFunctionFamily K)) S := by
  rw [powerFieldOMinimalStructure_def, mem_toOMinimalStructureOfRealExpansion_definableSets_iff]

/-- The geometric o-minimal structure $\mathbb{R}^K$ expands `Real.powerFunctionFamily K`. -/
theorem isExpansion_powerFieldOMinimalStructure (K : Subfield ℝ) :
    (powerFieldOMinimalStructure K).IsExpansion (powerFunctionFamily K) :=
  isExpansion_toOMinimalStructureOfRealExpansion (isOMinimal_powerField K)

/-- Polynomial boundedness of $\mathbb{R}^K$. -/
theorem isPolynomiallyBounded_powerFieldOMinimalStructure
    (K : Subfield ℝ) : (powerFieldOMinimalStructure K).IsPolynomiallyBounded :=
  (miller_powerField_oMinimal K).2.2.choose_spec.1

/-- Exact exponent field of $\mathbb{R}^K$: `definableExponents = ↑K`. -/
theorem definableExponents_powerFieldOMinimalStructure (K : Subfield ℝ) :
    (powerFieldOMinimalStructure K).definableExponents = ↑K :=
  (miller_powerField_oMinimal K).2.2.choose_spec.2

/-- Every $\mathbb{R}$-definable subset of $\mathbb{R}^n$ in $\mathbb{R}^K$ is existentially
definable (`HasExistentialDefinableElimination`). -/
theorem hasExistentialDefinableElimination_powerField (K : Subfield ℝ) :
    HasExistentialDefinableElimination (powerFunctionFamily K) :=
  hasExistentialDefinableElimination_iff_compl_closed.mpr (miller_powerField_oMinimal K).1

/-- Faithful order-embedding of real subfields into polynomially bounded o-minimal structures via
$K \mapsto \mathbb{R}^K$. -/
theorem powerFieldOMinimalStructure_le_iff (K₁ K₂ : Subfield ℝ) :
    powerFieldOMinimalStructure K₁ ≤ powerFieldOMinimalStructure K₂ ↔ K₁ ≤ K₂ := by
  constructor
  · intro hle
    have hsub := OMinimalStructure.definableExponents_mono hle
    rw [definableExponents_powerFieldOMinimalStructure,
      definableExponents_powerFieldOMinimalStructure] at hsub
    exact hsub
  · intro hK
    rw [OMinimalStructure.le_def]
    intro n S hS
    rw [mem_powerFieldOMinimalStructure_definableSets_iff] at hS ⊢
    exact realExpansion_definable_mono (powerFunctionFamily_mono hK) hS

/-- Arity-wise subset form of `Real.powerFieldOMinimalStructure_le_iff`. -/
theorem powerFieldOMinimalStructure_definableSets_subset_iff_le (K₁ K₂ : Subfield ℝ) :
    (∀ n, (powerFieldOMinimalStructure K₁).definableSets n ⊆
      (powerFieldOMinimalStructure K₂).definableSets n) ↔ K₁ ≤ K₂ := by
  rw [← OMinimalStructure.le_def, powerFieldOMinimalStructure_le_iff]

/-- Injectivity of $K \mapsto \mathbb{R}^K$ on subfields of `ℝ`. -/
@[simp] theorem powerFieldOMinimalStructure_eq_iff (K₁ K₂ : Subfield ℝ) :
    powerFieldOMinimalStructure K₁ = powerFieldOMinimalStructure K₂ ↔ K₁ = K₂ :=
  ⟨fun heq ↦ le_antisymm
      ((powerFieldOMinimalStructure_le_iff K₁ K₂).mp heq.le)
      ((powerFieldOMinimalStructure_le_iff K₂ K₁).mp heq.ge),
    fun h ↦ h ▸ rfl⟩

/-- `Real.exp` is not eventually definable at $+\infty$ in $\mathbb{R}^K$. -/
theorem not_isEventuallyDefinableFun_exp_powerField (K : Subfield ℝ) :
    ¬ (powerFieldOMinimalStructure K).IsEventuallyDefinableFun Real.exp :=
  fun hexp ↦ OMinimalStructure.not_isPolynomiallyBounded_of_eventuallyDefinable_exp hexp
    (isPolynomiallyBounded_powerFieldOMinimalStructure K)

/-- No pure power-field expansion $\mathbb{R}^K$ is Pfaffian closed. -/
theorem not_isPfaffianClosed_powerFieldOMinimalStructure
    (K : Subfield ℝ) : ¬ (powerFieldOMinimalStructure K).IsPfaffianClosed :=
  OMinimalStructure.not_isPfaffianClosed_of_isPolynomiallyBounded
    (isPolynomiallyBounded_powerFieldOMinimalStructure K)

/-- Reduct inclusion $\mathbb{R}^K \le \mathbb{R}_{\mathrm{an}}^K$ for every subfield
`K : Subfield ℝ`. -/
theorem powerFieldOMinimalStructure_le_anPower (K : Subfield ℝ) :
    powerFieldOMinimalStructure K ≤ anPowerOMinimalStructure K := by
  rw [OMinimalStructure.le_def]
  intro n S hS
  rw [mem_powerFieldOMinimalStructure_definableSets_iff] at hS
  rw [mem_anPowerOMinimalStructure_definableSets_iff]
  exact realExpansion_definable_mono (fun _ _ hf ↦ mem_anPowerFamily_iff.mpr (Or.inr hf)) hS

/-- Arity-wise subset form of `Real.powerFieldOMinimalStructure_le_anPower`. -/
theorem powerFieldOMinimalStructure_definableSets_subset_anPower (K : Subfield ℝ) (n : ℕ) :
    (powerFieldOMinimalStructure K).definableSets n ⊆
      (anPowerOMinimalStructure K).definableSets n :=
  (OMinimalStructure.le_def _ _ ▸ powerFieldOMinimalStructure_le_anPower K) n

/-- Power-law asymptotics with exponents in `K` for $\mathbb{R}^K$. -/
theorem exists_unique_power_asymptotics_powerField (K : Subfield ℝ)
    {f : ℝ → ℝ} (hf : (powerFieldOMinimalStructure K).IsEventuallyDefinableFun f)
    (hne : ∀ᶠ t in atTop, f t ≠ 0) :
    ∃ a > (0 : ℝ), ∃ f' : ℝ → ℝ,
      (powerFieldOMinimalStructure K).IsDefinableFun {t : Fin 1 → ℝ | a < t 0}
        (fun t ↦ f' (t 0)) ∧
      (∀ x > a, HasDerivAt f (f' x) x) ∧
      ∃! e : ℝ, ∃! c : ℝ,
        e ∈ K ∧ c ≠ 0 ∧
        Tendsto (fun x ↦ f x * x ^ (-e)) atTop (𝓝 c) ∧
        Tendsto (fun x ↦ (f x - c * x ^ e) / f x) atTop (𝓝 0) ∧
        Tendsto (fun x ↦ x * f' x / f x) atTop (𝓝 e) := by
  simpa only [definableExponents_powerFieldOMinimalStructure, SetLike.mem_coe] using
    OMinimalStructure.exists_unique_power_asymptotics_of_isPolynomiallyBounded
      (isPolynomiallyBounded_powerFieldOMinimalStructure K) hf hne

/-! ### Section 5: Base-Case and Sharpness Witnesses (under standard Lean axioms) -/

/-- **Base Case (under standard Lean axioms) (Empty Family)**: `Real.emptyFunctionFamily`
unconditionally satisfies all
five conclusions of Gabrielov's theorem under standard Lean axioms (existential complement
closure, model
completeness, first-order o-minimality, polynomial boundedness, and rational exponent field `ℚ`).
-/
theorem gabrielov_baseCase_emptyFamily :
    (∀ (n : ℕ) (S : Set (Fin n → ℝ)),
      IsExistentialDefinableIn emptyFunctionFamily S →
        IsExistentialDefinableIn emptyFunctionFamily Sᶜ) ∧
    (realExpansionTheory emptyFunctionFamily).IsModelComplete ∧
    ∃ hOmin : (realExpansion emptyFunctionFamily).IsOMinimal ℝ,
      (toOMinimalStructureOfRealExpansion hOmin).IsPolynomiallyBounded ∧
      (toOMinimalStructureOfRealExpansion hOmin).definableExponents =
        Set.range (Rat.cast : ℚ → ℝ) :=
  ⟨hasExistentialDefinableElimination_iff_compl_closed.mp
      hasExistentialDefinableElimination_empty,
    isModelComplete_realExpansionTheory_empty,
    isOMinimal_realExpansion_empty,
    toOMinimalStructureOfRealExpansion_empty_eq_semialgebraic.symm ▸
      isPolynomiallyBounded_semialgebraicOMinimalStructure,
    toOMinimalStructureOfRealExpansion_empty_eq_semialgebraic.symm ▸
      definableExponents_semialgebraicOMinimalStructure⟩

/-- **Base Case (under standard Lean axioms) (Prime Subfield `⊥ = ℚ`)**: every function in
`Real.powerFunctionFamily (⊥ : Subfield ℝ)` is globally definable in
`Real.semialgebraicOMinimalStructure`, and `realExpansion (powerFunctionFamily ⊥)` is
unconditionally first-order o-minimal under standard Lean axioms, inducing
`Real.semialgebraicOMinimalStructure`
with polynomial boundedness and exponent field `⊥`. -/
theorem miller_powerField_baseCase_bot :
    semialgebraicOMinimalStructure.IsExpansion (powerFunctionFamily (⊥ : Subfield ℝ)) ∧
    ∃ hOmin : (realExpansion (powerFunctionFamily (⊥ : Subfield ℝ))).IsOMinimal ℝ,
      toOMinimalStructureOfRealExpansion hOmin = semialgebraicOMinimalStructure ∧
      (toOMinimalStructureOfRealExpansion hOmin).IsPolynomiallyBounded ∧
      (toOMinimalStructureOfRealExpansion hOmin).definableExponents = ↑(⊥ : Subfield ℝ) := by
  have hbot : ((⊥ : Subfield ℝ) : Set ℝ) = Set.range (Rat.cast : ℚ → ℝ) := by
    ext r
    refine ⟨fun hr ↦ ?_, fun ⟨q, hq⟩ ↦ hq ▸ SubfieldClass.ratCast_mem (⊥ : Subfield ℝ) q⟩
    obtain ⟨q, rfl⟩ := (bot_le : (⊥ : Subfield ℝ) ≤ (Rat.castHom ℝ).fieldRange) hr
    exact ⟨q, rfl⟩
  have hExp :
      semialgebraicOMinimalStructure.IsExpansion (powerFunctionFamily (⊥ : Subfield ℝ)) := by
    rw [OMinimalStructure.isExpansion_powerFunctionFamily_iff_subset_definableExponents,
      definableExponents_semialgebraicOMinimalStructure, hbot]
  have hOmin : (realExpansion (powerFunctionFamily (⊥ : Subfield ℝ))).IsOMinimal ℝ :=
    isOMinimal_realExpansion_of_isQFDefinableIn
      (semialgebraicOMinimalStructure.isDefinable_of_isQFDefinableIn hExp)
  have heq : toOMinimalStructureOfRealExpansion hOmin = semialgebraicOMinimalStructure := by
    apply le_antisymm
    · rw [OMinimalStructure.le_def]
      intro n S hS
      rw [mem_toOMinimalStructureOfRealExpansion_definableSets_iff] at hS
      exact OMinimalStructure.isDefinable_iff.mp
        (isDefinable_of_definable_realExpansion
          (semialgebraicOMinimalStructure.isDefinable_of_isQFDefinableIn hExp) hS)
    · rw [← toOMinimalStructureOfRealExpansion_empty_eq_semialgebraic, OMinimalStructure.le_def]
      intro n S hS
      rw [mem_toOMinimalStructureOfRealExpansion_definableSets_iff] at hS ⊢
      exact realExpansion_definable_mono
        (fun _ _ hf ↦ by rw [emptyFunctionFamily_apply] at hf; exact hf.elim) hS
  refine ⟨hExp, hOmin, heq, heq.symm ▸ isPolynomiallyBounded_semialgebraicOMinimalStructure, ?_⟩
  rw [heq, definableExponents_semialgebraicOMinimalStructure, hbot]

/-- The unrestricted family of globally real-analytic functions on `Fin n → ℝ`, obtained by
dropping the compact unit-cube restriction from `Real.restrictedAnalyticFamily`. -/
def unrestrictedAnalyticFamily : Real.FunctionFamily := fun _ ↦ {f | AnalyticOnNhd ℝ f Set.univ}

lemma unrestrictedAnalyticFamily_def :
    unrestrictedAnalyticFamily = fun _ ↦ {f | AnalyticOnNhd ℝ f Set.univ} := rfl

@[simp, grind =] lemma mem_unrestrictedAnalyticFamily_iff {n : ℕ} {f : (Fin n → ℝ) → ℝ} :
    f ∈ unrestrictedAnalyticFamily n ↔ AnalyticOnNhd ℝ f Set.univ := Iff.rfl

/-- `Real.sinUnaryFun` belongs to `Real.unrestrictedAnalyticFamily 1`. -/
theorem sinUnaryFun_mem_unrestrictedAnalyticFamily :
    sinUnaryFun ∈ unrestrictedAnalyticFamily 1 := by
  rw [mem_unrestrictedAnalyticFamily_iff, sinUnaryFun_def]
  exact fun x _ ↦ Real.analyticAt_sin.comp
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) (0 : Fin 1)).analyticAt x)

/-- **Sharpness (under standard Lean axioms) Counterexample (Compact Restriction Necessary)**:
dropping the unit-cube
restriction from `Real.restrictedAnalyticFamily` to `Real.unrestrictedAnalyticFamily` destroys
first-order o-minimality on `ℝ`, because global sine belongs to `unrestrictedAnalyticFamily 1`. -/
theorem not_isOMinimal_unrestrictedAnalyticFamily :
    ¬ (realExpansion unrestrictedAnalyticFamily).IsOMinimal ℝ := fun hOmin ↦ by
  have hsub : ∀ n, sinFunctionFamily n ⊆ unrestrictedAnalyticFamily n := fun n f hf ↦ by
    match n with
    | 0 => rw [sinFunctionFamily_zero] at hf; exact hf.elim
    | 1 =>
      rw [mem_sinFunctionFamily_one_iff] at hf
      exact hf ▸ sinUnaryFun_mem_unrestrictedAnalyticFamily
    | n + 2 => rw [sinFunctionFamily_add_two] at hf; exact hf.elim
  refine not_isOMinimal_realExpansion_sin (isOMinimal_iff.mpr fun _ hs ↦ ?_)
  exact hOmin.isFiniteUnionOfPointsAndIntervals_of_definable₁
    (realExpansion_definable_mono hsub hs)

end Real
