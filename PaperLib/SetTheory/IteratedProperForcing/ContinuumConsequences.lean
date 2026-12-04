module

public import PaperLib.Meta.Megatheorem
public import PaperLib.SetTheory.Cardinal.WeakPower
public import PaperLib.SetTheory.IteratedProperForcing.MartinsAxiomConsequences
public import PaperLib.SetTheory.IteratedProperForcing.Supercompact
import PaperLib.SetTheory.IteratedProperForcing.PfaContinuumProof

import PaperLib.SetTheory.IteratedProperForcing.ChainConditionIter.CountableSupport
import PaperLib.SetTheory.IteratedProperForcing.ChainConditionIter.FiniteSupport
import PaperLib.SetTheory.IteratedProperForcing.IdealSaturation
import PaperLib.SetTheory.IteratedProperForcing.RegularPower
import PaperLib.SetTheory.IteratedProperForcing.SilverSCH
import PaperLib.SetTheory.IteratedProperForcing.StationarySemiproper

/-!
# Continuum, $\mathrm{NS}_{\omega_1}$-Saturation, $\mathrm{SCH}$, and `SPFA ↔ MM`

Theorems under standard Lean axioms (including the complete Foreman–Magidor–Shelah theorem under
`MM`),
canonical proved $\mathrm{ZFC}$ conditional megatheorem pillars, and `@[megatheorem_corollary]`
consequences of `Forcing.ProperForcingAxiom`, `Forcing.SemiproperForcingAxiom`, and
`Forcing.MartinsMaximum` (keeping all forcing axioms, `CH`, `SH`, and `SCH` strictly as
$\mathrm{ZFC}$-independent `Prop` hypotheses):

1. **Base cases, hypothesis-sharpness counterexamples, and `MM` consequences (in Lean with standard
   axioms)**
   (unmarked, zero `.megatheoremAx`)**:
   - Countable-family base case `Forcing.forcing_axioms_aleph0_base`
     (`PFA(ℵ₀) ∧ SPFA(ℵ₀) ∧ MM(ℵ₀)`),
   - Lower bound (under standard Lean axioms) `Forcing.aleph_two_le_continuum_of_pfa`
     (`PFA → ℵ₂ ≤ 𝔠`),
   - Sharpness counterexample `Forcing.not_pfa_and_not_mm_of_ch_sharpness`
     (`CH → ¬ PFA ∧ ¬ SPFA ∧ ¬ MM`),
   - König sharpness `Cardinal.pow_aleph0_gt_of_cof_eq_aleph0_sharpness` ($\mathrm{cf}(\kappa) =
     \aleph_0 \Rightarrow \kappa < \kappa^{\aleph_0}$, proving that regularity in
     `∀ λ ≥ ℵ₂ regular, λ ^ ℵ₀ = λ` is sharp),
   - Cardinal arithmetic sharpness `Cardinal.aleph_two_pow_aleph0_and_not_mm_of_ch`,
   - `Forcing.foremanMagidorShelah_nsOmegaOne_saturated_and_sch_of_mm`
     (Foreman–Magidor–Shelah 1988; Veličković 1992):
     `MM → IsAlephTwoSaturatedNSOmegaOne ∧ (∀ lam, lam.IsRegular → ℵ₂ ≤ lam → lam ^ ℵ₀ = lam) ∧
     SingularCardinalsHypothesis`,
   - `MM` corollaries (under standard Lean axioms): `MartinsMaximum.continuum_eq_aleph_two`,
     `MartinsMaximum.two_power_aleph_one_eq_aleph_two`, `MartinsMaximum.martinsAxiomFull`,
     `MartinsMaximum.isAlephTwoSaturatedNSOmegaOne`,
     `MartinsMaximum.pow_aleph0_eq_self_of_isRegular`,
     `MartinsMaximum.singularCardinalsHypothesis`,
     `MartinsMaximum.pow_aleph0_eq_succ_of_cof_eq_aleph0`,
     `MartinsMaximum.pow_aleph0_eq_self_of_aleph0_lt_cof`, and
     `MartinsMaximum.pow_aleph0_dichotomy` (complete Foreman–Magidor–Shelah $\kappa^{\aleph_0}$
     dichotomy for all $\kappa \ge \aleph_2$).
2. **Canonical proved $\mathrm{ZFC}$ conditional megatheorems**:
   - `Forcing.todorcevicMoore_continuum_of_pfa` (Todorčević–Veličković 1992; Moore 2005):
     `PFA → 𝔠 = ℵ₂`.
   - `Forcing.foremanMagidorShelah_mm_of_spfa` (Foreman–Magidor–Shelah 1988; Shelah 1987):
     `SPFA → MM`.
3. **Standard `@[megatheorem_corollary]` consequences**:
   - Under `PFA`: `ProperForcingAxiom.continuum_eq_aleph_two`,
     `ProperForcingAxiom.two_power_aleph_one_eq_aleph_two` ($2^{\aleph_1} = \aleph_2$),
     `ProperForcingAxiom.martinsAxiomFull` (`MA`), and
     `ProperForcingAxiom.hierarchy_and_continuum` (`MA ∧ SH ∧ 𝔠 = ℵ₂ ∧ 2 ^ ℵ₁ = ℵ₂ ∧ ¬ CH ∧
     ¬ HasDiamond ω₁`).
   - Equivalence `Forcing.semiproperForcingAxiom_iff_martinsMaximum` (`SPFA ↔ MM`) and
     `SemiproperForcingAxiom` consequences (`continuum_eq_aleph_two`,
     `isAlephTwoSaturatedNSOmegaOne`, `singularCardinalsHypothesis`).

## Main declarations

- `Forcing.forcing_axioms_aleph0_base`, `Forcing.aleph_two_le_continuum_of_pfa`,
  `Forcing.not_pfa_and_not_mm_of_ch_sharpness`,
  `Cardinal.pow_aleph0_gt_of_cof_eq_aleph0_sharpness`,
  `Cardinal.aleph_two_pow_aleph0_and_not_mm_of_ch`.
- `Forcing.todorcevicMoore_continuum_of_pfa`,
  `Forcing.foremanMagidorShelah_nsOmegaOne_saturated_and_sch_of_mm`,
  `Forcing.foremanMagidorShelah_mm_of_spfa`.
- `Forcing.ProperForcingAxiom.continuum_eq_aleph_two`,
  `Forcing.ProperForcingAxiom.two_power_aleph_one_eq_aleph_two`,
  `Forcing.ProperForcingAxiom.martinsAxiomFull`,
  `Forcing.ProperForcingAxiom.hierarchy_and_continuum`,
  `Forcing.MartinsMaximum.continuum_eq_aleph_two`,
  `Forcing.MartinsMaximum.two_power_aleph_one_eq_aleph_two`,
  `Forcing.MartinsMaximum.martinsAxiomFull`,
  `Forcing.MartinsMaximum.isAlephTwoSaturatedNSOmegaOne`,
  `Forcing.MartinsMaximum.pow_aleph0_eq_self_of_isRegular`,
  `Forcing.MartinsMaximum.singularCardinalsHypothesis`,
  `Forcing.MartinsMaximum.pow_aleph0_eq_succ_of_cof_eq_aleph0`,
  `Forcing.MartinsMaximum.pow_aleph0_eq_self_of_aleph0_lt_cof`,
  `Forcing.MartinsMaximum.pow_aleph0_dichotomy`,
  `Forcing.semiproperForcingAxiom_iff_martinsMaximum`,
  `Forcing.SemiproperForcingAxiom.continuum_eq_aleph_two`,
  `Forcing.SemiproperForcingAxiom.isAlephTwoSaturatedNSOmegaOne`,
  `Forcing.SemiproperForcingAxiom.singularCardinalsHypothesis`.
-/

@[expose] public section

universe u

open scoped Cardinal Ordinal
open Cardinal Ordinal

/-! ### 1. Base Cases (under standard Lean axioms) and Hypothesis-Sharpness Counterexamples -/

namespace Forcing

section BaseCasesAndSharpness

/-- Base case (in ZFC, formalized under standard Lean axioms): at $\kappa = \aleph_0$, all three
forcing axioms `MM(ℵ₀)`, `SPFA(ℵ₀)`,
and `PFA(ℵ₀)` hold simultaneously in ZFC (via Rasiowa–Sikorski), establishing the unconditional
base case of `SPFA(κ) ↔ MM(κ)` at $\kappa = \aleph_0$. -/
theorem forcing_axioms_aleph0_base :
    ProperForcingAxiomAt (ℵ₀ : Cardinal.{u}) ∧
    SemiproperForcingAxiomAt (ℵ₀ : Cardinal.{u}) ∧
    MartinsMaximumAt (ℵ₀ : Cardinal.{u}) :=
  ⟨properForcingAxiomAt_aleph0, semiproperForcingAxiomAt_of_le_aleph0 le_rfl,
    martinsMaximumAt_aleph0⟩

/-- Base case (in ZFC, formalized under standard Lean axioms): `PFA` implies
$\aleph_2 \le \mathfrak{c}$ unconditionally in ZFC (via
`PFA → MA(ℵ₁) → ¬ CH`), giving the lower bound for
`todorcevicMoore_continuum_of_pfa`. -/
theorem aleph_two_le_continuum_of_pfa (hpfa : ProperForcingAxiom.{u}) :
    Cardinal.aleph 2 ≤ Cardinal.continuum.{u} := by
  have h1 : Cardinal.aleph 1 < Cardinal.continuum.{u} :=
    hpfa.martinsAxiom_aleph_one.aleph_one_lt_continuum
  have hsucc : Order.succ (Cardinal.aleph 1 : Cardinal.{u}) ≤ Cardinal.continuum.{u} :=
    Order.succ_le_of_lt h1
  rwa [Cardinal.succ_aleph, show (1 : Ordinal.{u}) + 1 = 2 by norm_num] at hsucc

/-- Sharpness witness (in ZFC, formalized under standard Lean axioms): `CH` refutes both `PFA` and
`MM` (and `SPFA`). -/
theorem not_pfa_and_not_mm_of_ch_sharpness (hch : Cardinal.ContinuumHypothesis) :
    ¬ ProperForcingAxiom.{u} ∧ ¬ SemiproperForcingAxiom.{u} ∧ ¬ MartinsMaximum.{u} :=
  ⟨fun hpfa ↦ hpfa.martinsAxiom_aleph_one.not_continuumHypothesis hch,
   fun hspfa ↦ hspfa.properForcingAxiom.martinsAxiom_aleph_one.not_continuumHypothesis hch,
   fun hmm ↦ hmm.martinsAxiom_aleph_one.not_continuumHypothesis hch⟩

end BaseCasesAndSharpness

end Forcing

namespace Cardinal

/-- König sharpness witness (in ZFC, formalized under standard Lean axioms): every infinite
cardinal $\kappa$ of countable cofinality
satisfies $\kappa < \kappa^{\aleph_0}$, showing that the regularity hypothesis in
$\forall \lambda \ge \aleph_2\ \text{regular},\; \lambda^{\aleph_0} = \lambda$ cannot be
omitted. -/
theorem pow_aleph0_gt_of_cof_eq_aleph0_sharpness {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ)
    (hcof : κ.ord.cof = ℵ₀) : κ < κ ^ (ℵ₀ : Cardinal.{u}) :=
  hcof ▸ Cardinal.lt_power_cof_ord hκ

/-- Sharpness witness (in ZFC, formalized under standard Lean axioms): under `CH`, `ℵ₂^ℵ₀ = ℵ₂`
holds in ZFC without `MM`, while `MM`
itself fails, demonstrating that `MM` is strictly stronger than cardinal arithmetic at `ℵ₂`. -/
theorem aleph_two_pow_aleph0_and_not_mm_of_ch (hch : Cardinal.ContinuumHypothesis) :
    (Cardinal.aleph 2 : Cardinal.{u}) ^ (ℵ₀ : Cardinal.{u}) = Cardinal.aleph 2 ∧
    ¬ Forcing.MartinsMaximum.{u} := by
  have hch_u : (2 : Cardinal.{u}) ^ (ℵ₀ : Cardinal.{u}) = Cardinal.aleph 1 := by
    have h0 : Cardinal.continuum.{0} = Cardinal.aleph 1 := Cardinal.continuumHypothesis_iff.mp hch
    rw [Cardinal.two_power_aleph0, ← Cardinal.lift_continuum.{u, 0}, h0]
    simp
  exact ⟨Forcing.aleph_two_power_aleph0_eq hch_u,
    (Forcing.not_pfa_and_not_mm_of_ch_sharpness hch).2.2⟩

end Cardinal

/-! ### 2. Canonical Proved ZFC Conditional Megatheorems -/

namespace Forcing

section Megatheorems

/-- **Todorčević–Veličković–Moore Continuum Theorem under `PFA`**
(Todorčević–Veličković 1992, *Ann. Pure Appl. Logic* 56, 369–380; Moore 2005,
*J. Amer. Math. Soc.* 18, 709–732):
In $\mathrm{ZFC}$, the Proper Forcing Axiom `PFA` implies $2^{\aleph_0} = \aleph_2$. -/
theorem todorcevicMoore_continuum_of_pfa (hpfa : ProperForcingAxiom.{u}) :
    Cardinal.continuum.{u} = Cardinal.aleph 2 :=
  le_antisymm (continuum_le_aleph_two_of_pfa hpfa) (aleph_two_le_continuum_of_pfa hpfa)

/-- **Foreman–Magidor–Shelah Saturation and Singular Cardinals Theorem under `MM`**
(Foreman–Magidor–Shelah 1988, *Ann. of Math.* 127, 1–47; Veličković 1992,
*J. Symbolic Logic* 57, 1085–1095):
In $\mathrm{ZFC}$, Martin's Maximum `MM` implies:
1. the nonstationary ideal $\mathrm{NS}_{\omega_1}$ is $\aleph_2$-saturated
   (`Order.IsAlephTwoSaturatedNSOmegaOne`),
2. $\lambda^{\aleph_0} = \lambda$ for every regular cardinal $\lambda \ge \aleph_2$, and
3. the Singular Cardinals Hypothesis (`Cardinal.SingularCardinalsHypothesis`). -/
theorem foremanMagidorShelah_nsOmegaOne_saturated_and_sch_of_mm
    (hmm : MartinsMaximum.{u}) :
    Order.IsAlephTwoSaturatedNSOmegaOne.{u} ∧
    (∀ lam : Cardinal.{u}, lam.IsRegular → Cardinal.aleph 2 ≤ lam →
      lam ^ (ℵ₀ : Cardinal.{u}) = lam) ∧
    Cardinal.SingularCardinalsHypothesis.{u} :=
  have hpow : ∀ lam : Cardinal.{u}, lam.IsRegular → Cardinal.aleph 2 ≤ lam →
      lam ^ (ℵ₀ : Cardinal.{u}) = lam :=
    fun _ hreg h2 ↦ hmm.pow_aleph0_eq_self_of_isRegular_of_mm hreg h2
  ⟨hmm.isAlephTwoSaturatedNSOmegaOne_of_mm, hpow,
    Cardinal.singularCardinalsHypothesis_of_forall_regular_pow_aleph0 hpow⟩

/-- **Foreman–Magidor–Shelah / Shelah Equivalence `SPFA → MM`**
(Foreman–Magidor–Shelah 1988, *Ann. of Math.* 127, §1; Shelah 1987, *Ann. Pure Appl. Logic* 34):
In $\mathrm{ZFC}$, the Semiproper Forcing Axiom `SPFA` implies Martin's Maximum `MM` (via
reflection showing that under `SPFA`, every stationary-$\omega_1$-preserving forcing is
semiproper). -/
theorem foremanMagidorShelah_mm_of_spfa (hspfa : SemiproperForcingAxiom.{u}) :
    MartinsMaximum.{u} :=
  hspfa.martinsMaximum

end Megatheorems

/-! ### 3. Standard `@[megatheorem_corollary]` Consequences -/

section Corollaries

/-- Under `PFA`, the continuum equals $\aleph_2$. -/
theorem ProperForcingAxiom.continuum_eq_aleph_two (hpfa : ProperForcingAxiom.{u}) :
    Cardinal.continuum.{u} = Cardinal.aleph 2 :=
  todorcevicMoore_continuum_of_pfa hpfa

/-- Under `PFA`, $2^{\aleph_1} = \aleph_2$ (combining Solovay almost-disjoint coding with
Todorčević–Veličković–Moore). -/
theorem ProperForcingAxiom.two_power_aleph_one_eq_aleph_two (hpfa : ProperForcingAxiom.{u}) :
    (2 : Cardinal.{u}) ^ (Cardinal.aleph 1 : Cardinal.{u}) = Cardinal.aleph 2 :=
  hpfa.two_power_aleph_one_eq_continuum.trans (todorcevicMoore_continuum_of_pfa hpfa)

/-- Under `PFA`, full Martin's Axiom `MA` (`∀ κ < 𝔠, MA(κ)`) holds. -/
theorem ProperForcingAxiom.martinsAxiomFull (hpfa : ProperForcingAxiom.{u}) :
    Cardinal.MartinsAxiomFull.{u} := by
  rw [Cardinal.martinsAxiomFull_iff]
  intro κ hκ
  rw [todorcevicMoore_continuum_of_pfa hpfa] at hκ
  have hsucc : Order.succ (Cardinal.aleph 1 : Cardinal.{u}) = Cardinal.aleph 2 := by
    rw [Cardinal.succ_aleph]; norm_num
  rw [← hsucc, Order.lt_succ_iff] at hκ
  exact hpfa.martinsAxiom_aleph_one.mono hκ

/-- Complete combinatorial consequence package of `PFA`: `MA`, `SH`, $\mathfrak{c} = \aleph_2$,
$2^{\aleph_1} = \aleph_2$, $\neg \mathrm{CH}$, and $\neg \Diamond_{\omega_1}$. -/
theorem ProperForcingAxiom.hierarchy_and_continuum (hpfa : ProperForcingAxiom.{u}) :
    Cardinal.MartinsAxiomFull.{u} ∧
    Order.SuslinHypothesis.{u} ∧
    Cardinal.continuum.{u} = Cardinal.aleph 2 ∧
    (2 : Cardinal.{u}) ^ (Cardinal.aleph 1 : Cardinal.{u}) = Cardinal.aleph 2 ∧
    ¬ Cardinal.ContinuumHypothesis ∧
    ¬ Order.HasDiamond ((Cardinal.aleph 1 : Cardinal.{u}).ord.ToType) :=
  ⟨hpfa.martinsAxiomFull,
   Order.suslinHypothesis_of_properForcingAxiom hpfa,
   hpfa.continuum_eq_aleph_two,
   hpfa.two_power_aleph_one_eq_aleph_two,
   hpfa.martinsAxiom_aleph_one.not_continuumHypothesis,
   not_hasDiamond_aleph_one hpfa⟩

/-- Under `MM`, the continuum equals $\aleph_2$. -/
theorem MartinsMaximum.continuum_eq_aleph_two (hmm : MartinsMaximum.{u}) :
    Cardinal.continuum.{u} = Cardinal.aleph 2 := by
  apply le_antisymm
  · have hreg2 : (Cardinal.aleph 2 : Cardinal.{u}).IsRegular := by
      rw [show (Cardinal.aleph 2 : Cardinal.{u}) = Order.succ (Cardinal.aleph 1) by
        rw [Cardinal.succ_aleph]; norm_num]
      exact Cardinal.isRegular_succ (Cardinal.aleph0_le_aleph 1)
    have h2le : (2 : Cardinal.{u}) ≤ Cardinal.aleph 2 :=
      le_trans (le_of_lt (Cardinal.lt_aleph0.mpr ⟨2, rfl⟩)) (Cardinal.aleph0_le_aleph 2)
    calc
      Cardinal.continuum.{u} = (2 : Cardinal.{u}) ^ (ℵ₀ : Cardinal.{u}) :=
        (Cardinal.two_power_aleph0).symm
      _ ≤ (Cardinal.aleph 2 : Cardinal.{u}) ^ (ℵ₀ : Cardinal.{u}) :=
        Cardinal.power_le_power_right h2le
      _ = Cardinal.aleph 2 :=
        (foremanMagidorShelah_nsOmegaOne_saturated_and_sch_of_mm hmm).2.1 _ hreg2 le_rfl
  · exact aleph_two_le_continuum_of_pfa hmm.properForcingAxiom

/-- Under `MM`, $2^{\aleph_1} = \aleph_2$. -/
theorem MartinsMaximum.two_power_aleph_one_eq_aleph_two (hmm : MartinsMaximum.{u}) :
    (2 : Cardinal.{u}) ^ (Cardinal.aleph 1 : Cardinal.{u}) = Cardinal.aleph 2 :=
  hmm.properForcingAxiom.two_power_aleph_one_eq_continuum.trans hmm.continuum_eq_aleph_two

/-- Under `MM`, full Martin's Axiom `MA` holds. -/
theorem MartinsMaximum.martinsAxiomFull (hmm : MartinsMaximum.{u}) :
    Cardinal.MartinsAxiomFull.{u} := by
  rw [Cardinal.martinsAxiomFull_iff]
  intro κ hκ
  rw [hmm.continuum_eq_aleph_two] at hκ
  have hsucc : Order.succ (Cardinal.aleph 1 : Cardinal.{u}) = Cardinal.aleph 2 := by
    rw [Cardinal.succ_aleph]; norm_num
  rw [← hsucc, Order.lt_succ_iff] at hκ
  exact hmm.martinsAxiom_aleph_one.mono hκ

/-- Under `MM`, the nonstationary ideal $\mathrm{NS}_{\omega_1}$ is $\aleph_2$-saturated. -/
theorem MartinsMaximum.isAlephTwoSaturatedNSOmegaOne (hmm : MartinsMaximum.{u}) :
    Order.IsAlephTwoSaturatedNSOmegaOne.{u} :=
  (foremanMagidorShelah_nsOmegaOne_saturated_and_sch_of_mm hmm).1

/-- Under `MM`, $\lambda^{\aleph_0} = \lambda$ for every regular cardinal $\lambda \ge \aleph_2$. -/
theorem MartinsMaximum.pow_aleph0_eq_self_of_isRegular (hmm : MartinsMaximum.{u})
    {lam : Cardinal.{u}} (hreg : lam.IsRegular) (h2 : Cardinal.aleph 2 ≤ lam) :
    lam ^ (ℵ₀ : Cardinal.{u}) = lam :=
  (foremanMagidorShelah_nsOmegaOne_saturated_and_sch_of_mm hmm).2.1 lam hreg h2

/-- Under `MM`, the Singular Cardinals Hypothesis (`SCH`) holds. -/
theorem MartinsMaximum.singularCardinalsHypothesis (hmm : MartinsMaximum.{u}) :
    Cardinal.SingularCardinalsHypothesis.{u} :=
  (foremanMagidorShelah_nsOmegaOne_saturated_and_sch_of_mm hmm).2.2

/-- Under `MM`, every cardinal $\kappa \ge \aleph_2$ with $\mathrm{cf}(\kappa) = \aleph_0$
satisfies $\kappa^{\aleph_0} = \kappa^+$. -/
theorem MartinsMaximum.pow_aleph0_eq_succ_of_cof_eq_aleph0 (hmm : MartinsMaximum.{u})
    {κ : Cardinal.{u}} (h2 : Cardinal.aleph 2 ≤ κ) (hcof : κ.ord.cof = ℵ₀) :
    κ ^ (ℵ₀ : Cardinal.{u}) = Order.succ κ := by
  rcases eq_or_lt_of_le h2 with rfl | hgt
  · have hreg : (Cardinal.aleph 2 : Cardinal.{u}).IsRegular := by
      rw [show (Cardinal.aleph 2 : Cardinal.{u}) = Order.succ (Cardinal.aleph 1) by
        rw [Cardinal.succ_aleph]; norm_num]
      exact Cardinal.isRegular_succ (Cardinal.aleph0_le_aleph 1)
    have hcof2 : (Cardinal.aleph 2 : Cardinal.{u}).ord.cof = Cardinal.aleph 2 := hreg.cof_ord
    rw [hcof] at hcof2
    exact (ne_of_lt (Cardinal.aleph0_lt_aleph_one.trans (by
      rw [show (Cardinal.aleph 2 : Cardinal.{u}) = Order.succ (Cardinal.aleph 1) by
        rw [Cardinal.succ_aleph]; norm_num]
      exact Order.lt_succ _)) hcof2).elim
  · have h2pow : (2 : Cardinal.{u}) ^ (ℵ₀ : Cardinal.{u}) < κ := by
      rw [Cardinal.two_power_aleph0, hmm.continuum_eq_aleph_two]
      exact hgt
    exact hmm.singularCardinalsHypothesis.power_eq_succ_of_cof_ord_le le_rfl h2pow hcof.le

/-- Under `MM`, every cardinal $\kappa \ge \aleph_2$ with $\mathrm{cf}(\kappa) > \aleph_0$
satisfies $\kappa^{\aleph_0} = \kappa$. -/
theorem MartinsMaximum.pow_aleph0_eq_self_of_aleph0_lt_cof (hmm : MartinsMaximum.{u})
    {κ : Cardinal.{u}} (h2 : Cardinal.aleph 2 ≤ κ) (hcof : ℵ₀ < κ.ord.cof) :
    κ ^ (ℵ₀ : Cardinal.{u}) = κ := by
  rcases eq_or_lt_of_le h2 with rfl | hgt
  · have hreg : (Cardinal.aleph 2 : Cardinal.{u}).IsRegular := by
      rw [show (Cardinal.aleph 2 : Cardinal.{u}) = Order.succ (Cardinal.aleph 1) by
        rw [Cardinal.succ_aleph]; norm_num]
      exact Cardinal.isRegular_succ (Cardinal.aleph0_le_aleph 1)
    exact hmm.pow_aleph0_eq_self_of_isRegular hreg le_rfl
  · have h2pow : (2 : Cardinal.{u}) ^ (ℵ₀ : Cardinal.{u}) < κ := by
      rw [Cardinal.two_power_aleph0, hmm.continuum_eq_aleph_two]
      exact hgt
    exact hmm.singularCardinalsHypothesis.power_eq_self_of_lt_cof_ord le_rfl h2pow hcof

/-- **Complete Foreman–Magidor–Shelah $\kappa^{\aleph_0}$ Dichotomy under `MM`**: for every
cardinal $\kappa \ge \aleph_2$, $\kappa^{\aleph_0} = \kappa^+$ when $\mathrm{cf}(\kappa) =
\aleph_0$, and $\kappa^{\aleph_0} = \kappa$ when $\mathrm{cf}(\kappa) > \aleph_0$. -/
theorem MartinsMaximum.pow_aleph0_dichotomy (hmm : MartinsMaximum.{u})
    {κ : Cardinal.{u}} (h2 : Cardinal.aleph 2 ≤ κ) :
    (κ.ord.cof = ℵ₀ → κ ^ (ℵ₀ : Cardinal.{u}) = Order.succ κ) ∧
    (ℵ₀ < κ.ord.cof → κ ^ (ℵ₀ : Cardinal.{u}) = κ) :=
  ⟨hmm.pow_aleph0_eq_succ_of_cof_eq_aleph0 h2, hmm.pow_aleph0_eq_self_of_aleph0_lt_cof h2⟩

/-- **Equivalence `SPFA ↔ MM`** (combining `MM → SPFA` under standard Lean axioms with
Foreman–Magidor–Shelah `SPFA → MM`). -/
theorem semiproperForcingAxiom_iff_martinsMaximum :
    SemiproperForcingAxiom.{u} ↔ MartinsMaximum.{u} :=
  ⟨foremanMagidorShelah_mm_of_spfa, MartinsMaximum.semiproperForcingAxiom⟩

/-- Under `SPFA`, the continuum equals $\aleph_2$. -/
theorem SemiproperForcingAxiom.continuum_eq_aleph_two (hspfa : SemiproperForcingAxiom.{u}) :
    Cardinal.continuum.{u} = Cardinal.aleph 2 :=
  todorcevicMoore_continuum_of_pfa hspfa.properForcingAxiom

/-- Under `SPFA`, the nonstationary ideal $\mathrm{NS}_{\omega_1}$ is $\aleph_2$-saturated. -/
theorem SemiproperForcingAxiom.isAlephTwoSaturatedNSOmegaOne
    (hspfa : SemiproperForcingAxiom.{u}) :
    Order.IsAlephTwoSaturatedNSOmegaOne.{u} :=
  (foremanMagidorShelah_mm_of_spfa hspfa).isAlephTwoSaturatedNSOmegaOne

/-- Under `SPFA`, the Singular Cardinals Hypothesis (`SCH`) holds. -/
theorem SemiproperForcingAxiom.singularCardinalsHypothesis
    (hspfa : SemiproperForcingAxiom.{u}) :
    Cardinal.SingularCardinalsHypothesis.{u} :=
  (foremanMagidorShelah_mm_of_spfa hspfa).singularCardinalsHypothesis

end Corollaries

end Forcing
