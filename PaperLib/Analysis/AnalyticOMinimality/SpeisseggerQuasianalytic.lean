module

public import PaperLib.Analysis.AnalyticOMinimality.ExpansionBridge.Pfaffian
public import PaperLib.Analysis.AnalyticOMinimality.ExpansionBridge.Quasianalytic
public import PaperLib.Meta.Megatheorem

import PaperLib.Analysis.AnalyticOMinimality.ExpansionBridge.MonomialDivision
import PaperLib.Analysis.AnalyticOMinimality.Quasianalytic.Ominimality
import PaperLib.Analysis.AnalyticOMinimality.SpeisseggerProof

/-!
# Speissegger's Pfaffian Closure and Rolin–Speissegger–Wilkie Quasianalytic Expansions

This module declares the canonical proved megatheorems for:

1. **Speissegger's Pfaffian Closure Theorem** (`Real.speissegger_pfaffianClosure`): every
   geometric o-minimal structure on `ℝ` admits a minimal Pfaffian-closed o-minimal expansion
   (`Real.OMinimalStructure.IsPfaffianClosureOf`); and
2. **Rolin–Speissegger–Wilkie's Quasianalytic O-Minimality, Model Completeness, and Polynomial
   Boundedness Theorem** (`Real.rolinSpeisseggerWilkie_quasianalytic_oMinimal`): for every
   generalized quasianalytic class closed under monomial division at the origin, the unit-cube
   restricted expansion `Real.restrictedQuasianalyticFamily C` has existential definable-set
   elimination, a model-complete theory, first-order o-minimality, polynomial boundedness, and
   rational exponent field `ℚ`.

It derives their standard `@[megatheorem_corollary]` consequences (Kuratowski-type hull properties
of `Real.pfaffianClosure`, global antiderivative and first-order linear ODE closure, exponential
and power-family expansion, full real exponent field, strict expansion over every polynomially
bounded structure, rational power asymptotics via Miller's valuation theorem, and strict Pfaffian
expansion over quasianalytic classes), together with unmarked (under standard Lean axioms)
base-case,
positive
non-vacuity, and hypothesis-sharpness witnesses.

## Main declarations

* `Real.speissegger_pfaffianClosure`: canonical `megatheorem` for Speissegger's Pfaffian closure
  theorem (1999).
* `Real.rolinSpeisseggerWilkie_quasianalytic_oMinimal`: canonical `megatheorem` for the
  Rolin–Speissegger–Wilkie quasianalytic o-minimality, model completeness, and polynomial
  boundedness theorem (2003).
* `Real.pfaffianClosure`, `Real.isPfaffianClosureOf_pfaffianClosure`,
  `Real.eq_pfaffianClosure_of_isPfaffianClosureOf`, `Real.le_pfaffianClosure`,
  `Real.isPfaffianClosed_pfaffianClosure`, `Real.pfaffianClosure_min`, `Real.pfaffianClosure_mono`,
  `Real.pfaffianClosure_idem`, `Real.pfaffianClosure_eq_self_iff`,
  `Real.isDefinableFun_pfaffianClosure_of_hasDerivAt`,
  `Real.isDefinableFun_pfaffianClosure_linear_ode`, `Real.isExpansion_exp_pfaffianClosure`,
  `Real.isExpansion_power_pfaffianClosure`, `Real.definableExponents_pfaffianClosure`,
  `Real.not_isPolynomiallyBounded_pfaffianClosure`,
  `Real.ne_pfaffianClosure_of_isPolynomiallyBounded`,
  `Real.lt_pfaffianClosure_of_isPolynomiallyBounded`: standard `@[megatheorem_corollary]`
  consequences of Speissegger's Pfaffian closure theorem.
* `Real.isModelComplete_quasianalytic`, `Real.isOMinimal_quasianalytic`,
  `Real.quasianalyticOMinimalStructure`, `Real.quasianalyticOMinimalStructure_def`,
  `Real.mem_quasianalyticOMinimalStructure_definableSets_iff`,
  `Real.isExpansion_quasianalyticOMinimalStructure`,
  `Real.hasExistentialDefinableElimination_quasianalytic`,
  `Real.isPolynomiallyBounded_quasianalyticOMinimalStructure`,
  `Real.definableExponents_quasianalyticOMinimalStructure`,
  `Real.isDefinableFun_unitCube_quasianalytic`,
  `Real.exists_unique_power_asymptotics_quasianalytic`,
  `Real.quasianalyticOMinimalStructure_ne_pfaffianClosure`,
  `Real.quasianalyticOMinimalStructure_lt_pfaffianClosure`: standard `@[megatheorem_corollary]`
  consequences of the Rolin–Speissegger–Wilkie theorem.
* `Real.speissegger_baseCase_isPfaffianClosed`,
  `Real.not_isPfaffianClosed_semialgebraicOMinimalStructure`,
  `Real.speissegger_nonIntegrable_rolleLeaf_witness`,
  `Real.rsw_nonVacuity_unitCubeAnalytic`, `Real.rsw_baseCase_mvPolynomial`,
  `Real.rsw_sharpness_smooth_non_quasianalytic`, `Real.rsw_sharpness_monomial_division_failure`:
  unmarked (under standard Lean axioms) base-case, positive non-vacuity, and hypothesis-sharpness
  witnesses.
-/

@[expose] public section

namespace Real

open FirstOrder FirstOrder.Language

/-! ### 1. Canonical Megatheorems -/

/-- **Speissegger's Pfaffian Closure Theorem** (Speissegger 1999, *J. Reine Angew. Math.* 508,
189–211): every geometric o-minimal structure `D` on `ℝ` admits a minimal Pfaffian-closed
o-minimal expansion `P` (`D.IsPfaffianClosureOf P`). -/
theorem speissegger_pfaffianClosure (D : Real.OMinimalStructure) :
    ∃ P : Real.OMinimalStructure, D.IsPfaffianClosureOf P :=
  speissegger_pfaffianClosure_proof D

/-- **Rolin–Speissegger–Wilkie Quasianalytic O-Minimality Theorem** (Rolin–Speissegger–Wilkie
2003, *J. Amer. Math. Soc.* 16(4), 751–777): for every generalized quasianalytic class `C` closed
under monomial division at the origin, the unit-cube restricted expansion
`realExpansion (restrictedQuasianalyticFamily C)` has complement-closed existentially definable
sets, a model-complete complete theory, and first-order o-minimality whose induced geometric
o-minimal structure is polynomially bounded with rational exponent field `ℚ`. -/
theorem rolinSpeisseggerWilkie_quasianalytic_oMinimal (C : Real.FunctionFamily)
    (hC : Real.IsQuasianalyticClass C) (hdiv : Real.HasMonomialDivisionAtOrigin C) :
    (∀ (n : ℕ) (S : Set (Fin n → ℝ)),
      IsExistentialDefinableIn (restrictedQuasianalyticFamily C) S →
        IsExistentialDefinableIn (restrictedQuasianalyticFamily C) Sᶜ) ∧
    (realExpansionTheory (restrictedQuasianalyticFamily C)).IsModelComplete ∧
    ∃ hOmin : (realExpansion (restrictedQuasianalyticFamily C)).IsOMinimal ℝ,
      (toOMinimalStructureOfRealExpansion hOmin).IsPolynomiallyBounded ∧
      (toOMinimalStructureOfRealExpansion hOmin).definableExponents =
        Set.range (Rat.cast : ℚ → ℝ) :=
  ⟨hC.compl_closed_restrictedQuasianalytic hdiv,
    hC.isModelComplete_restrictedQuasianalytic hdiv,
    hC.isOMinimal_restrictedQuasianalytic hdiv,
    hC.isPolynomiallyBounded_restrictedQuasianalytic hdiv _,
    hC.definableExponents_restrictedQuasianalytic hdiv _⟩

/-! ### 2. Standard Corollaries of Speissegger's Pfaffian Closure Theorem -/

section SpeisseggerCorollaries

/-- The canonical Pfaffian closure `pfaffianClosure D` of an o-minimal structure `D` on `ℝ`,
extracted from `Real.speissegger_pfaffianClosure`. -/
noncomputable def pfaffianClosure (D : Real.OMinimalStructure) : Real.OMinimalStructure :=
  (speissegger_pfaffianClosure D).choose

/-- `Real.pfaffianClosure D` is a Pfaffian closure of `D` (`D.IsPfaffianClosureOf`). -/
theorem isPfaffianClosureOf_pfaffianClosure (D : Real.OMinimalStructure) :
    D.IsPfaffianClosureOf (pfaffianClosure D) :=
  (speissegger_pfaffianClosure D).choose_spec

/-- Uniqueness characterization: every Pfaffian closure `P` of `D` equals
`Real.pfaffianClosure D`. -/
theorem eq_pfaffianClosure_of_isPfaffianClosureOf {D P : Real.OMinimalStructure}
    (h : D.IsPfaffianClosureOf P) : P = pfaffianClosure D :=
  h.unique (isPfaffianClosureOf_pfaffianClosure D)

/-- Every o-minimal structure `D` on `ℝ` is a reduct of its Pfaffian closure:
`D ≤ pfaffianClosure D`. -/
theorem le_pfaffianClosure (D : Real.OMinimalStructure) : D ≤ pfaffianClosure D :=
  (Real.OMinimalStructure.isPfaffianClosureOf_iff_forall.mp
    (isPfaffianClosureOf_pfaffianClosure D)).1

/-- The Pfaffian closure `Real.pfaffianClosure D` is Pfaffian closed. -/
theorem isPfaffianClosed_pfaffianClosure (D : Real.OMinimalStructure) :
    (pfaffianClosure D).IsPfaffianClosed :=
  (Real.OMinimalStructure.isPfaffianClosureOf_iff_forall.mp
    (isPfaffianClosureOf_pfaffianClosure D)).2.1

/-- Minimality of `Real.pfaffianClosure D`: every Pfaffian-closed o-minimal expansion `D'` of `D`
satisfies `pfaffianClosure D ≤ D'`. -/
theorem pfaffianClosure_min {D D' : Real.OMinimalStructure}
    (hle : D ≤ D') (hPf : D'.IsPfaffianClosed) : pfaffianClosure D ≤ D' :=
  (Real.OMinimalStructure.isPfaffianClosureOf_iff_forall.mp
    (isPfaffianClosureOf_pfaffianClosure D)).2.2 D' hle hPf

/-- Monotonicity of the Pfaffian closure operator: `D₁ ≤ D₂` implies
`pfaffianClosure D₁ ≤ pfaffianClosure D₂`. -/
theorem pfaffianClosure_mono {D₁ D₂ : Real.OMinimalStructure} (hle : D₁ ≤ D₂) :
    pfaffianClosure D₁ ≤ pfaffianClosure D₂ :=
  pfaffianClosure_min (hle.trans (le_pfaffianClosure D₂)) (isPfaffianClosed_pfaffianClosure D₂)

/-- Idempotence of the Pfaffian closure operator:
`pfaffianClosure (pfaffianClosure D) = pfaffianClosure D`. -/
@[simp]
theorem pfaffianClosure_idem (D : Real.OMinimalStructure) :
    pfaffianClosure (pfaffianClosure D) = pfaffianClosure D :=
  le_antisymm (pfaffianClosure_min le_rfl (isPfaffianClosed_pfaffianClosure D))
    (le_pfaffianClosure _)

/-- An o-minimal structure `D` on `ℝ` equals its Pfaffian closure if and only if `D` is Pfaffian
closed. -/
theorem pfaffianClosure_eq_self_iff {D : Real.OMinimalStructure} :
    pfaffianClosure D = D ↔ D.IsPfaffianClosed :=
  ⟨fun h ↦ h ▸ isPfaffianClosed_pfaffianClosure D,
    fun h ↦ (eq_pfaffianClosure_of_isPfaffianClosureOf
      (Real.OMinimalStructure.isPfaffianClosureOf_self_of_isPfaffianClosed h)).symm⟩

/-- Antiderivative closure of `Real.pfaffianClosure D`: every global antiderivative of a globally
`pfaffianClosure D`-definable `C¹` function `a : ℝ → ℝ` is globally definable in
`pfaffianClosure D`. -/
theorem isDefinableFun_pfaffianClosure_of_hasDerivAt (D : Real.OMinimalStructure)
    {a g : ℝ → ℝ} (ha_c1 : ContDiff ℝ 1 a)
    (ha_def : (pfaffianClosure D).IsDefinableFun (Set.univ : Set (Fin 1 → ℝ)) (fun x ↦ a (x 0)))
    (hg : ∀ t : ℝ, HasDerivAt g (a t) t) :
    (pfaffianClosure D).IsDefinableFun (Set.univ : Set (Fin 1 → ℝ)) (fun x ↦ g (x 0)) :=
  Real.OMinimalStructure.isDefinableFun_of_isPfaffianClosed_of_hasDerivAt
    (isPfaffianClosed_pfaffianClosure D) ha_c1 ha_def hg

/-- Linear ODE closure of `Real.pfaffianClosure D`: every global solution `g : ℝ → ℝ` of a
first-order linear ODE `g'(t) = a(t) * g(t) + b(t)` with globally `pfaffianClosure D`-definable
`C¹` coefficients `a, b` is globally definable in `pfaffianClosure D`. -/
theorem isDefinableFun_pfaffianClosure_linear_ode (D : Real.OMinimalStructure)
    {a b g : ℝ → ℝ} (ha_c1 : ContDiff ℝ 1 a) (hb_c1 : ContDiff ℝ 1 b)
    (ha_def : (pfaffianClosure D).IsDefinableFun (Set.univ : Set (Fin 1 → ℝ)) (fun x ↦ a (x 0)))
    (hb_def : (pfaffianClosure D).IsDefinableFun (Set.univ : Set (Fin 1 → ℝ)) (fun x ↦ b (x 0)))
    (hg : ∀ t : ℝ, HasDerivAt g (a t * g t + b t) t) :
    (pfaffianClosure D).IsDefinableFun (Set.univ : Set (Fin 1 → ℝ)) (fun x ↦ g (x 0)) :=
  Real.OMinimalStructure.isDefinableFun_of_isPfaffianClosed_linear_ode
    (isPfaffianClosed_pfaffianClosure D) ha_c1 hb_c1 ha_def hb_def hg

/-- `Real.pfaffianClosure D` expands `Real.expFunctionFamily` for every o-minimal structure `D`. -/
theorem isExpansion_exp_pfaffianClosure (D : Real.OMinimalStructure) :
    (pfaffianClosure D).IsExpansion Real.expFunctionFamily :=
  Real.OMinimalStructure.isExpansion_exp_of_isPfaffianClosed (isPfaffianClosed_pfaffianClosure D)

/-- `Real.pfaffianClosure D` expands `Real.powerFunctionFamily K` for every subfield
`K : Subfield ℝ`. -/
theorem isExpansion_power_pfaffianClosure (D : Real.OMinimalStructure) (K : Subfield ℝ) :
    (pfaffianClosure D).IsExpansion (Real.powerFunctionFamily K) :=
  Real.OMinimalStructure.isExpansion_powerFunctionFamily_of_isExpansion_exp
    (isExpansion_exp_pfaffianClosure D) K

/-- `Real.pfaffianClosure D` has full real exponent field `Set.univ`. -/
theorem definableExponents_pfaffianClosure (D : Real.OMinimalStructure) :
    (pfaffianClosure D).definableExponents = Set.univ :=
  Real.OMinimalStructure.definableExponents_eq_univ_of_isExpansion_exp
    (isExpansion_exp_pfaffianClosure D)

/-- `Real.pfaffianClosure D` is never polynomially bounded. -/
theorem not_isPolynomiallyBounded_pfaffianClosure (D : Real.OMinimalStructure) :
    ¬ (pfaffianClosure D).IsPolynomiallyBounded :=
  Real.OMinimalStructure.not_isPolynomiallyBounded_of_isPfaffianClosed
    (isPfaffianClosed_pfaffianClosure D)

/-- Every polynomially bounded o-minimal structure `D` on `ℝ` is distinct from its Pfaffian
closure `pfaffianClosure D`. -/
theorem ne_pfaffianClosure_of_isPolynomiallyBounded {D : Real.OMinimalStructure}
    (hpoly : D.IsPolynomiallyBounded) : D ≠ pfaffianClosure D :=
  fun heq ↦ not_isPolynomiallyBounded_pfaffianClosure D (heq ▸ hpoly)

/-- Strictness of Pfaffian closure over any polynomially bounded o-minimal structure `D` on `ℝ`:
`D < pfaffianClosure D`. -/
theorem lt_pfaffianClosure_of_isPolynomiallyBounded {D : Real.OMinimalStructure}
    (hpoly : D.IsPolynomiallyBounded) : D < pfaffianClosure D :=
  lt_of_le_of_ne (le_pfaffianClosure D) (ne_pfaffianClosure_of_isPolynomiallyBounded hpoly)

end SpeisseggerCorollaries

/-! ### 3. Standard Corollaries of the Rolin–Speissegger–Wilkie Theorem -/

section RolinSpeisseggerWilkieCorollaries

/-- Model completeness of the complete theory of the unit-cube restricted quasianalytic expansion
`realExpansionTheory (restrictedQuasianalyticFamily C)`. -/
theorem isModelComplete_quasianalytic {C : Real.FunctionFamily}
    (hC : Real.IsQuasianalyticClass C) (hdiv : Real.HasMonomialDivisionAtOrigin C) :
    (realExpansionTheory (restrictedQuasianalyticFamily C)).IsModelComplete :=
  (rolinSpeisseggerWilkie_quasianalytic_oMinimal C hC hdiv).2.1

/-- First-order o-minimality of `realExpansion (restrictedQuasianalyticFamily C)` on `ℝ`. -/
theorem isOMinimal_quasianalytic {C : Real.FunctionFamily}
    (hC : Real.IsQuasianalyticClass C) (hdiv : Real.HasMonomialDivisionAtOrigin C) :
    (realExpansion (restrictedQuasianalyticFamily C)).IsOMinimal ℝ :=
  (rolinSpeisseggerWilkie_quasianalytic_oMinimal C hC hdiv).2.2.choose

/-- The geometric o-minimal structure on `ℝ` induced by a monomial-division quasianalytic class
`C`. -/
def quasianalyticOMinimalStructure {C : Real.FunctionFamily}
    (hC : Real.IsQuasianalyticClass C) (hdiv : Real.HasMonomialDivisionAtOrigin C) :
    Real.OMinimalStructure :=
  toOMinimalStructureOfRealExpansion (isOMinimal_quasianalytic hC hdiv)

/-- Defining formula of `Real.quasianalyticOMinimalStructure`. -/
lemma quasianalyticOMinimalStructure_def {C : Real.FunctionFamily}
    (hC : Real.IsQuasianalyticClass C) (hdiv : Real.HasMonomialDivisionAtOrigin C) :
    quasianalyticOMinimalStructure hC hdiv =
      toOMinimalStructureOfRealExpansion (isOMinimal_quasianalytic hC hdiv) := rfl

/-- Definable sets of `Real.quasianalyticOMinimalStructure hC hdiv` coincide with `ℝ`-definable
sets in `realExpansion (restrictedQuasianalyticFamily C)`. -/
@[simp, grind =]
lemma mem_quasianalyticOMinimalStructure_definableSets_iff {C : Real.FunctionFamily}
    (hC : Real.IsQuasianalyticClass C) (hdiv : Real.HasMonomialDivisionAtOrigin C)
    {n : ℕ} {S : Set (Fin n → ℝ)} :
    S ∈ (quasianalyticOMinimalStructure hC hdiv).definableSets n ↔
      (Set.univ : Set ℝ).Definable (realExpansion (restrictedQuasianalyticFamily C)) S :=
  mem_toOMinimalStructureOfRealExpansion_definableSets_iff (isOMinimal_quasianalytic hC hdiv)

/-- `Real.quasianalyticOMinimalStructure hC hdiv` expands `restrictedQuasianalyticFamily C`. -/
theorem isExpansion_quasianalyticOMinimalStructure {C : Real.FunctionFamily}
    (hC : Real.IsQuasianalyticClass C) (hdiv : Real.HasMonomialDivisionAtOrigin C) :
    (quasianalyticOMinimalStructure hC hdiv).IsExpansion (restrictedQuasianalyticFamily C) :=
  isExpansion_toOMinimalStructureOfRealExpansion (isOMinimal_quasianalytic hC hdiv)

/-- Existential definable-set elimination for `restrictedQuasianalyticFamily C`. -/
theorem hasExistentialDefinableElimination_quasianalytic {C : Real.FunctionFamily}
    (hC : Real.IsQuasianalyticClass C) (hdiv : Real.HasMonomialDivisionAtOrigin C) :
    HasExistentialDefinableElimination (restrictedQuasianalyticFamily C) :=
  hasExistentialDefinableElimination_iff_compl_closed.mpr
    (rolinSpeisseggerWilkie_quasianalytic_oMinimal C hC hdiv).1

/-- Polynomial boundedness of `Real.quasianalyticOMinimalStructure hC hdiv`. -/
theorem isPolynomiallyBounded_quasianalyticOMinimalStructure {C : Real.FunctionFamily}
    (hC : Real.IsQuasianalyticClass C) (hdiv : Real.HasMonomialDivisionAtOrigin C) :
    (quasianalyticOMinimalStructure hC hdiv).IsPolynomiallyBounded :=
  (rolinSpeisseggerWilkie_quasianalytic_oMinimal C hC hdiv).2.2.choose_spec.1

/-- Rational exponent field `ℚ` of `Real.quasianalyticOMinimalStructure hC hdiv`. -/
theorem definableExponents_quasianalyticOMinimalStructure {C : Real.FunctionFamily}
    (hC : Real.IsQuasianalyticClass C) (hdiv : Real.HasMonomialDivisionAtOrigin C) :
    (quasianalyticOMinimalStructure hC hdiv).definableExponents = Set.range (Rat.cast : ℚ → ℝ) :=
  (rolinSpeisseggerWilkie_quasianalytic_oMinimal C hC hdiv).2.2.choose_spec.2

/-- Every function `g ∈ C n` in a monomial-division quasianalytic class is definable on the closed
unit cube `Real.unitCube n` in `Real.quasianalyticOMinimalStructure hC hdiv`. -/
theorem isDefinableFun_unitCube_quasianalytic {C : Real.FunctionFamily}
    (hC : Real.IsQuasianalyticClass C) (hdiv : Real.HasMonomialDivisionAtOrigin C)
    {n : ℕ} {g : (Fin n → ℝ) → ℝ} (hg : g ∈ C n) :
    (quasianalyticOMinimalStructure hC hdiv).IsDefinableFun (Real.unitCube n) g := by
  have hind : (quasianalyticOMinimalStructure hC hdiv).IsDefinableFun Set.univ
      ((Real.unitCube n).indicator g) :=
    (Real.OMinimalStructure.isExpansion_iff.mp
      (isExpansion_quasianalyticOMinimalStructure hC hdiv))
      (indicator_unitCube_mem_restrictedQuasianalyticFamily hg)
  have hcube : (quasianalyticOMinimalStructure hC hdiv).IsDefinable (Real.unitCube n) := by
    rw [Real.unitCube_def]
    exact Real.OMinimalStructure.isDefinable_pi_Icc _ _ _
  exact (hind.mono hcube (Set.subset_univ _)).congr fun x hx ↦ Set.indicator_of_mem hx g

/-- Rational power-law asymptotics at `+∞` in `Real.quasianalyticOMinimalStructure hC hdiv`:
combining Rolin–Speissegger–Wilkie with Miller's valuation theorem, every eventually definable,
eventually nonvanishing function `f : ℝ → ℝ` has a unique rational exponent `q : ℚ` and unique
nonzero leading coefficient `c ≠ 0` such that `f x * x ^ (-q) → c`, `(f x - c * x ^ q) / f x → 0`,
and `x * f' x / f x → q` as `x → +∞`. -/
theorem exists_unique_power_asymptotics_quasianalytic {C : Real.FunctionFamily}
    (hC : Real.IsQuasianalyticClass C) (hdiv : Real.HasMonomialDivisionAtOrigin C)
    {f : ℝ → ℝ} (hf : (quasianalyticOMinimalStructure hC hdiv).IsEventuallyDefinableFun f)
    (hne : ∀ᶠ t in Filter.atTop, f t ≠ 0) :
    ∃ a > (0 : ℝ), ∃ f' : ℝ → ℝ,
      (quasianalyticOMinimalStructure hC hdiv).IsDefinableFun {t : Fin 1 → ℝ | a < t 0}
        (fun t ↦ f' (t 0)) ∧
      (∀ x > a, HasDerivAt f (f' x) x) ∧
      ∃! q : ℚ, ∃! c : ℝ,
        c ≠ 0 ∧
        Filter.Tendsto (fun x ↦ f x * x ^ (-(q : ℝ))) Filter.atTop (nhds c) ∧
        Filter.Tendsto (fun x ↦ (f x - c * x ^ (q : ℝ)) / f x) Filter.atTop (nhds 0) ∧
        Filter.Tendsto (fun x ↦ x * f' x / f x) Filter.atTop (nhds (q : ℝ)) := by
  obtain ⟨a, ha, f', hf'_def, hf'_deriv, e, ⟨c, ⟨he, hc, h1, h2, h3⟩, hc_uniq⟩, he_uniq⟩ :=
    Real.OMinimalStructure.exists_unique_power_asymptotics_of_isPolynomiallyBounded
      (isPolynomiallyBounded_quasianalyticOMinimalStructure hC hdiv) hf hne
  have hexp := definableExponents_quasianalyticOMinimalStructure hC hdiv
  have he_rat : e ∈ Set.range (Rat.cast : ℚ → ℝ) := hexp ▸ he
  rcases he_rat with ⟨q, rfl⟩
  refine ⟨a, ha, f', hf'_def, hf'_deriv, q,
    ⟨c, ⟨hc, h1, h2, h3⟩, fun c' ⟨hc', h1', h2', h3'⟩ ↦
      hc_uniq c' ⟨he, hc', h1', h2', h3'⟩⟩, ?_⟩
  rintro q' ⟨c', ⟨hc', h1', h2', h3'⟩, hc'_uniq⟩
  have hq'_mem : (q' : ℝ) ∈ (quasianalyticOMinimalStructure hC hdiv).definableExponents := by
    rw [hexp]; exact ⟨q', rfl⟩
  have hcast : (q' : ℝ) = (q : ℝ) := he_uniq (q' : ℝ)
    ⟨c', ⟨hq'_mem, hc', h1', h2', h3'⟩, fun c'' ⟨_, hc'', h1'', h2'', h3''⟩ ↦
      hc'_uniq c'' ⟨hc'', h1'', h2'', h3''⟩⟩
  exact Rat.cast_injective hcast

/-- Every quasianalytic o-minimal structure `Real.quasianalyticOMinimalStructure hC hdiv` is
distinct from its Pfaffian closure. -/
theorem quasianalyticOMinimalStructure_ne_pfaffianClosure {C : Real.FunctionFamily}
    (hC : Real.IsQuasianalyticClass C) (hdiv : Real.HasMonomialDivisionAtOrigin C) :
    quasianalyticOMinimalStructure hC hdiv ≠
      pfaffianClosure (quasianalyticOMinimalStructure hC hdiv) :=
  ne_pfaffianClosure_of_isPolynomiallyBounded
    (isPolynomiallyBounded_quasianalyticOMinimalStructure hC hdiv)

/-- Speissegger's Pfaffian closure strictly expands `Real.quasianalyticOMinimalStructure hC hdiv`.
-/
theorem quasianalyticOMinimalStructure_lt_pfaffianClosure {C : Real.FunctionFamily}
    (hC : Real.IsQuasianalyticClass C) (hdiv : Real.HasMonomialDivisionAtOrigin C) :
    quasianalyticOMinimalStructure hC hdiv <
      pfaffianClosure (quasianalyticOMinimalStructure hC hdiv) :=
  lt_pfaffianClosure_of_isPolynomiallyBounded
    (isPolynomiallyBounded_quasianalyticOMinimalStructure hC hdiv)

end RolinSpeisseggerWilkieCorollaries

/-! ### 4. Unmarked Base-Case (under standard Lean axioms), Non-Vacuity, and Hypothesis-Sharpness
Witnesses -/

section StandardAxiomsWitnesses

/-- **Base case (under standard Lean axioms) for Speissegger's theorem**: every Pfaffian-closed
o-minimal structure `D`
on `ℝ` admits a unique Pfaffian closure (namely `D` itself), proved without any megatheorem. -/
theorem speissegger_baseCase_isPfaffianClosed {D : Real.OMinimalStructure}
    (hP : D.IsPfaffianClosed) : ∃! P : Real.OMinimalStructure, D.IsPfaffianClosureOf P :=
  ⟨D, Real.OMinimalStructure.isPfaffianClosureOf_self_of_isPfaffianClosed hP,
    fun _ h ↦ h.unique (Real.OMinimalStructure.isPfaffianClosureOf_self_of_isPfaffianClosed hP)⟩

/-- **Under standard Lean axioms, non-triviality witness for Pfaffian closure**:
`Real.semialgebraicOMinimalStructure`
is not Pfaffian closed, so Pfaffian closure is genuinely nontrivial over the semialgebraic base. -/
theorem not_isPfaffianClosed_semialgebraicOMinimalStructure :
    ¬ Real.semialgebraicOMinimalStructure.IsPfaffianClosed :=
  Real.OMinimalStructure.not_isPfaffianClosed_of_isPolynomiallyBounded
    Real.isPolynomiallyBounded_semialgebraicOMinimalStructure

/-- **Under standard Lean axioms, non-integrable Rolle-leaf witness for Speissegger's theorem**:
the coordinate plane
`{x : Fin 3 → ℝ | x 2 = 0}` is a Rolle leaf of the non-integrable 1-form
`dz + z * (y * dx - x * dy)` on `ℝ³`, witnessing that `Real.IsRolleLeaf` is non-vacuous beyond
Frobenius-integrable distributions. -/
theorem speissegger_nonIntegrable_rolleLeaf_witness :
    Real.IsRolleLeaf (Set.univ : Set (Fin 3 → ℝ)) (fun x ↦ ![x 2 * x 1, -(x 2 * x 0), 1])
      {x : Fin 3 → ℝ | x 2 = 0} :=
  Real.isRolleLeaf_nonIntegrable_plane

/-- **Under standard Lean axioms, positive non-vacuity witness for Rolin–Speissegger–Wilkie**: the
unit-cube analytic
family `Real.unitCubeAnalyticFamily` satisfies both `Real.IsQuasianalyticClass` and
`Real.HasMonomialDivisionAtOrigin`, witnessing that the hypotheses of
`Real.rolinSpeisseggerWilkie_quasianalytic_oMinimal` are jointly satisfiable. -/
theorem rsw_nonVacuity_unitCubeAnalytic :
    Real.IsQuasianalyticClass Real.unitCubeAnalyticFamily ∧
      Real.HasMonomialDivisionAtOrigin Real.unitCubeAnalyticFamily :=
  ⟨Real.isQuasianalyticClass_unitCubeAnalyticFamily,
    Real.hasMonomialDivisionAtOrigin_unitCubeAnalyticFamily⟩

/-- **Under standard Lean axioms, polynomial base case for Rolin–Speissegger–Wilkie**: the
unit-cube restricted
polynomial family `restrictedQuasianalyticFamily Real.mvPolynomialFamily` is first-order o-minimal
on `ℝ`, and its induced geometric o-minimal structure coincides with
`Real.semialgebraicOMinimalStructure`, hence is polynomially bounded with rational exponent field
`ℚ`. -/
theorem rsw_baseCase_mvPolynomial :
    ∃ hOmin : (realExpansion (restrictedQuasianalyticFamily Real.mvPolynomialFamily)).IsOMinimal ℝ,
      toOMinimalStructureOfRealExpansion hOmin = Real.semialgebraicOMinimalStructure ∧
      (toOMinimalStructureOfRealExpansion hOmin).IsPolynomiallyBounded ∧
      (toOMinimalStructureOfRealExpansion hOmin).definableExponents =
        Set.range (Rat.cast : ℚ → ℝ) := by
  have hExp : Real.semialgebraicOMinimalStructure.IsExpansion
      (restrictedQuasianalyticFamily Real.mvPolynomialFamily) := by
    refine Real.OMinimalStructure.isExpansion_iff.mpr fun {n} f hf ↦ ?_
    rcases mem_restrictedQuasianalyticFamily_iff.mp hf with ⟨g, hg, rfl⟩
    rcases mem_mvPolynomialFamily_iff.mp hg with ⟨P, rfl⟩
    have hCube : Real.semialgebraicOMinimalStructure.IsDefinable (Real.unitCube n) := by
      rw [Real.unitCube_def]
      exact Real.OMinimalStructure.isDefinable_pi_Icc _ _ _
    have huniv : Real.unitCube n ∪ Set.univ = Set.univ := Set.union_univ _
    rw [← huniv]
    exact (Real.OMinimalStructure.IsDefinableFun.of_mvPolynomial
      Real.semialgebraicOMinimalStructure hCube P).glue
      (Real.OMinimalStructure.IsDefinableFun.const
        (Real.OMinimalStructure.IsDefinable.univ Real.semialgebraicOMinimalStructure n) 0)
      (fun x hx ↦ Set.indicator_of_mem hx _)
      (fun x hx ↦ Set.indicator_of_notMem hx.2 _)
  have hOmin :
      (realExpansion (restrictedQuasianalyticFamily Real.mvPolynomialFamily)).IsOMinimal ℝ :=
    Real.isOMinimal_realExpansion_of_isQFDefinableIn
      (Real.semialgebraicOMinimalStructure.isDefinable_of_isQFDefinableIn hExp)
  have heq :
      toOMinimalStructureOfRealExpansion hOmin = Real.semialgebraicOMinimalStructure := by
    ext n S
    rw [toOMinimalStructureOfRealExpansion_isDefinable_iff]
    constructor
    · exact Real.isDefinable_of_definable_realExpansion
        (Real.semialgebraicOMinimalStructure.isDefinable_of_isQFDefinableIn hExp)
    · intro hS
      rw [← toOMinimalStructureOfRealExpansion_empty_eq_semialgebraic,
        toOMinimalStructureOfRealExpansion_isDefinable_iff] at hS
      exact realExpansion_definable_mono
        (fun k ↦ by rw [Real.emptyFunctionFamily_apply]; exact Set.empty_subset _) hS
  exact ⟨hOmin, heq,
    heq ▸ Real.isPolynomiallyBounded_semialgebraicOMinimalStructure,
    heq ▸ Real.definableExponents_semialgebraicOMinimalStructure⟩

/-- **Sharpness (under standard Lean axioms) counterexample (quasianalyticity)**: dropping
quasianalyticity breaks the
Rolin–Speissegger–Wilkie conclusion even for unit-cube restricted smooth functions — restricting
`Real.flatOscillatingFun` to `[-1, 1]` destroys o-minimality, and any function family containing
Cauchy's flat smooth function `Real.cauchyFlatExp` fails `Real.IsQuasianalyticClass`. -/
theorem rsw_sharpness_smooth_non_quasianalytic :
    (¬ (realExpansion (restrictedQuasianalyticFamily
      (fun | 1 => {fun x ↦ Real.flatOscillatingFun (x 0)} | _ => ∅))).IsOMinimal ℝ) ∧
    (∀ C : Real.FunctionFamily,
      (fun x : Fin 1 → ℝ ↦ Real.cauchyFlatExp (x 0)) ∈ C 1 → ¬ Real.IsQuasianalyticClass C) :=
  ⟨Real.not_isOMinimal_restricted_flatOscillating,
    fun _ hmem ↦ Real.not_isQuasianalyticClass_of_cauchyFlatExp_mem hmem⟩

/-- **Sharpness (under standard Lean axioms) counterexample (monomial division)**: the singleton
coordinate family
`{fun x : Fin 1 → ℝ ↦ x 0}` fails `Real.HasMonomialDivisionAtOrigin`. -/
theorem rsw_sharpness_monomial_division_failure :
    ¬ Real.HasMonomialDivisionAtOrigin (fun | 1 => {fun x ↦ x 0} | _ => ∅) :=
  Real.not_hasMonomialDivisionAtOrigin_singleton_coord

end StandardAxiomsWitnesses

end Real
