module

public import PaperLib.Order.Filter.HardyField
public import Mathlib.Algebra.Algebra.Rat
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.FieldTheory.Differential.Basic

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Order.Zorn

/-!
# General Rosenlicht Hardy Subfields, Smoothness Classes, and Non-Oscillation

Building on `PaperLib.Order.Filter.HardyField`, this module develops the general theory of
Rosenlicht Hardy subfields (differential subfields of `𝒞^{<∞}` that need not contain all real
constants, so that `ℚ` is the smallest Hardy subfield), the smoothness hierarchy `𝒞^r` (`r : ℕ∞ω`,
unifying finite `𝒞^n`, `𝒞^∞`, and real-analytic `𝒞^ω` germs), Zorn existence of maximal,
`𝒞^∞`-maximal, and `𝒞^ω`-maximal Hardy subfields, and non-oscillation on `[a, +∞)`:

1. **Order-indexed smoothness (`IsEventuallyContDiffOrder`, `eventuallyContDiffOrderSubring`)**:
   parametrizes `𝒞^r` germs at `+∞` uniformly over `r : ℕ∞ω` (`(n : ℕ)`, `∞`, and `ω`), establishes
   antitonicity in `r`, characterizes `𝒞^{<∞}` as `⨅ n : ℕ, 𝒞^n` and `𝒞^ω` via `AnalyticAt ℝ`,
   proves closure of `𝒞^∞` and `𝒞^ω` under `germDeriv`, and constructs the analytic identity germ
   `identGerm` (`[t ↦ t] > ↑c` for all `c ∈ ℝ`).
2. **General Rosenlicht Hardy subfields (`IsHardySubfield`)**: defines differential subfields of
   `𝒞^{<∞}` without requiring `ℝ ⊆ H`, proves `IsHardyField H ↔ IsHardySubfield H ∧
   constHardySubring ≤ H`, equips every `IsHardySubfield H` with sign persistence, total order,
   `Field`, `LinearOrder`, `IsStrictOrderedRing`, `CharZero`, and `Differential`, constructs the
   unique smallest Hardy subfield `ratHardySubring` (`ℚ`), and proves Zorn existence of maximal,
   `𝒞^∞`-maximal, and `𝒞^ω`-maximal Hardy extensions.
3. **Non-oscillating germs and disconjugacy (`IsNonOscillating`, `IsDisconjugateOn`,
   `IsEventuallyDisconjugate`)**: proves that no germ in a Hardy subfield oscillates, exhibits
   `Real.sin` as an oscillating smooth germ, and establishes basic properties of zero multiplicity
   and eventual disconjugacy of linear differential equations on `[a, +∞)`.

## Main declarations

* `Filter.Germ.IsEventuallyContDiffOrder`, `Filter.Germ.eventuallyContDiffOrderSubalgebra`,
  `Filter.Germ.eventuallyContDiffOrderSubring`, `Filter.Germ.eventuallyCInftySubring`,
  `Filter.Germ.eventuallyAnalyticSubring`, `Filter.Germ.identGerm`: smoothness hierarchy `𝒞^r`
  (`r : ℕ∞ω`) and the identity germ at `+∞`.
* `Filter.Germ.IsHardySubfield`, `Filter.Germ.IsHardySubfield.toField`,
  `Filter.Germ.IsHardySubfield.toLinearOrder`, `Filter.Germ.IsHardySubfield.isStrictOrderedRing`,
  `Filter.Germ.IsHardySubfield.toDifferential`, `Filter.Germ.ratHardySubring`: general Rosenlicht
  Hardy subfields and the smallest Hardy subfield `ℚ`.
* `Filter.Germ.IsMaximalHardySubfield`, `Filter.Germ.exists_le_isMaximalHardySubfield`,
  `Filter.Germ.IsCInftyHardySubfield`, `Filter.Germ.IsMaximalCInftyHardySubfield`,
  `Filter.Germ.exists_le_isMaximalCInftyHardySubfield`, `Filter.Germ.IsAnalyticHardySubfield`,
  `Filter.Germ.IsMaximalAnalyticHardySubfield`,
  `Filter.Germ.exists_le_isMaximalAnalyticHardySubfield`: Zorn existence of maximal Hardy subfields
  across smoothness classes.
* `Filter.Germ.IsNonOscillating`, `Filter.Germ.IsOscillating`,
  `Filter.Germ.IsHardySubfield.isNonOscillating`, `Filter.Germ.isOscillating_sin`,
  `Filter.Germ.HasZeroMultiplicityAtLeast`, `Filter.Germ.IsDisconjugateOn`,
  `Filter.Germ.IsEventuallyDisconjugate`: non-oscillation and disconjugacy on `[a, +∞)`.
-/

public section

open Filter Set Topology
open scoped ContDiff

namespace Filter.Germ

/-! ### Order-indexed smoothness classes `𝒞^r` (`r : ℕ∞ω`) and the identity germ -/

/-- Eventual `ContDiffAt ℝ r` regularity (`r : ℕ∞ω`) transfers along eventual equality at `+∞`. -/
theorem eventually_contDiffAt_order_of_eventuallyEq {f g : ℝ → ℝ} (hfg : f =ᶠ[atTop] g)
    (r : ℕ∞ω) (hf : ∀ᶠ t in atTop, ContDiffAt ℝ r f t) :
    ∀ᶠ t in atTop, ContDiffAt ℝ r g t := by
  filter_upwards [hf, eventually_eventuallyEq_nhds_of_eventuallyEq_atTop hfg] with t ht heq
  exact ht.congr_of_eventuallyEq heq.symm

/-- Predicate on germs in `Germ (atTop : Filter ℝ) ℝ` stating that a germ is eventually `C^r` at
`+∞` for `r : ℕ∞ω` (covering finite `C^n`, smooth `C^∞` at `r = ∞`, and real-analytic `C^ω` at
`r = ω`). -/
def IsEventuallyContDiffOrder (r : ℕ∞ω) (f : Germ (α := ℝ) atTop ℝ) : Prop :=
  f.liftOn (fun g ↦ ∀ᶠ t in atTop, ContDiffAt ℝ r g t) fun _ _ hfg ↦
    propext ⟨eventually_contDiffAt_order_of_eventuallyEq hfg r,
      eventually_contDiffAt_order_of_eventuallyEq hfg.symm r⟩

/-- Definitional unfolding of `IsEventuallyContDiffOrder`. -/
theorem isEventuallyContDiffOrder_def (r : ℕ∞ω) (f : Germ (α := ℝ) atTop ℝ) :
    IsEventuallyContDiffOrder r f =
      f.liftOn (fun g ↦ ∀ᶠ t in atTop, ContDiffAt ℝ r g t) fun _ _ hfg ↦
        propext ⟨eventually_contDiffAt_order_of_eventuallyEq hfg r,
          eventually_contDiffAt_order_of_eventuallyEq hfg.symm r⟩ := by
  rfl

@[simp, grind =]
theorem isEventuallyContDiffOrder_coe (r : ℕ∞ω) {f : ℝ → ℝ} :
    IsEventuallyContDiffOrder r (f : Germ (α := ℝ) atTop ℝ) ↔
      ∀ᶠ t in atTop, ContDiffAt ℝ r f t := by
  rfl

@[simp]
theorem isEventuallyContDiffOrder_const (r : ℕ∞ω) (c : ℝ) :
    IsEventuallyContDiffOrder r (↑c : Germ (α := ℝ) atTop ℝ) :=
  (isEventuallyContDiffOrder_coe r).mpr <| Eventually.of_forall fun _ ↦ contDiffAt_const

/-- The `ℝ`-subalgebra `𝒞^r` (`r : ℕ∞ω`) of germs in `Germ (atTop : Filter ℝ) ℝ` that are
eventually `C^r` at `+∞`. -/
def eventuallyContDiffOrderSubalgebra (r : ℕ∞ω) :
    Subalgebra ℝ (Germ (α := ℝ) atTop ℝ) where
  carrier := {f | IsEventuallyContDiffOrder r f}
  mul_mem' {f g} hf hg := by
    induction f, g using Germ.inductionOn₂ with
    | h f g =>
      rw [← Germ.coe_mul]
      exact (hf.and hg).mono fun _ ⟨ht₁, ht₂⟩ ↦ ht₁.mul ht₂
  one_mem' := isEventuallyContDiffOrder_const r 1
  add_mem' {f g} hf hg := by
    induction f, g using Germ.inductionOn₂ with
    | h f g =>
      rw [← Germ.coe_add]
      exact (hf.and hg).mono fun _ ⟨ht₁, ht₂⟩ ↦ ht₁.add ht₂
  zero_mem' := isEventuallyContDiffOrder_const r 0
  algebraMap_mem' c := by
    rw [algebraMap_real_apply]
    exact isEventuallyContDiffOrder_const r c

@[simp, grind =]
theorem mem_eventuallyContDiffOrderSubalgebra_iff (r : ℕ∞ω) {f : Germ (α := ℝ) atTop ℝ} :
    f ∈ eventuallyContDiffOrderSubalgebra r ↔ IsEventuallyContDiffOrder r f := by
  rfl

/-- The subring `𝒞^r` (`r : ℕ∞ω`) of germs in `Germ (atTop : Filter ℝ) ℝ` that are eventually `C^r`
at `+∞`. -/
def eventuallyContDiffOrderSubring (r : ℕ∞ω) : Subring (Germ (α := ℝ) atTop ℝ) :=
  (eventuallyContDiffOrderSubalgebra r).toSubring

/-- Definitional unfolding of `eventuallyContDiffOrderSubring`. -/
theorem eventuallyContDiffOrderSubring_def (r : ℕ∞ω) :
    eventuallyContDiffOrderSubring r = (eventuallyContDiffOrderSubalgebra r).toSubring := by
  rfl

@[simp, grind =]
theorem mem_eventuallyContDiffOrderSubring_iff (r : ℕ∞ω) {f : Germ (α := ℝ) atTop ℝ} :
    f ∈ eventuallyContDiffOrderSubring r ↔ IsEventuallyContDiffOrder r f := by
  rfl

/-- The subring `𝒞^∞` of germs at `+∞` admitting a single eventually `C^∞` representative. -/
def eventuallyCInftySubring : Subring (Germ (α := ℝ) atTop ℝ) :=
  eventuallyContDiffOrderSubring ∞

/-- Definitional unfolding of `eventuallyCInftySubring`. -/
theorem eventuallyCInftySubring_def :
    eventuallyCInftySubring = eventuallyContDiffOrderSubring ∞ := by
  rfl

@[simp, grind =]
theorem mem_eventuallyCInftySubring_iff {f : Germ (α := ℝ) atTop ℝ} :
    f ∈ eventuallyCInftySubring ↔ IsEventuallyContDiffOrder ∞ f := by
  rfl

/-- The subring `𝒞^ω` of germs at `+∞` that are eventually real-analytic. -/
def eventuallyAnalyticSubring : Subring (Germ (α := ℝ) atTop ℝ) :=
  eventuallyContDiffOrderSubring ω

/-- Definitional unfolding of `eventuallyAnalyticSubring`. -/
theorem eventuallyAnalyticSubring_def :
    eventuallyAnalyticSubring = eventuallyContDiffOrderSubring ω := by
  rfl

@[simp, grind =]
theorem mem_eventuallyAnalyticSubring_iff {f : Germ (α := ℝ) atTop ℝ} :
    f ∈ eventuallyAnalyticSubring ↔ IsEventuallyContDiffOrder ω f := by
  rfl

/-- Higher smoothness order gives a smaller germ subring: `r ≤ s → 𝒞^s ≤ 𝒞^r`. -/
theorem eventuallyContDiffOrderSubring_antitone :
    Antitone eventuallyContDiffOrderSubring := by
  intro r s hrs f hf
  induction f using Germ.inductionOn with
  | h g =>
    exact hf.mono fun _ ht ↦ ht.of_le hrs

/-- Real-analytic germs `𝒞^ω` form a subring of `𝒞^∞`. -/
theorem eventuallyAnalyticSubring_le_eventuallyCInftySubring :
    eventuallyAnalyticSubring ≤ eventuallyCInftySubring :=
  eventuallyContDiffOrderSubring_antitone le_top

/-- Smooth germs `𝒞^∞` form a subring of `𝒞^{<∞}` (`eventuallySmoothSubring`). -/
theorem eventuallyCInftySubring_le_eventuallySmoothSubring :
    eventuallyCInftySubring ≤ eventuallySmoothSubring := by
  intro f hf
  induction f using Germ.inductionOn with
  | h g =>
    intro k
    exact hf.mono fun _ ht ↦ ht.of_le (WithTop.coe_le_coe.mpr le_top)

/-- `𝒞^{<∞}` is the intersection `⨅ n : ℕ, 𝒞^n` of all finite-order smoothness subrings. -/
theorem eventuallySmoothSubring_eq_iInf :
    eventuallySmoothSubring = ⨅ n : ℕ, eventuallyContDiffOrderSubring (n : ℕ) := by
  ext f
  induction f using Germ.inductionOn with
  | h g =>
    simp [Subring.mem_iInf]

/-- A function `f : ℝ → ℝ` defines a germ in `𝒞^ω` if and only if `f` is eventually `AnalyticAt ℝ`
at `+∞`. -/
theorem coe_mem_eventuallyAnalyticSubring_iff_analyticAt {f : ℝ → ℝ} :
    (f : Germ (α := ℝ) atTop ℝ) ∈ eventuallyAnalyticSubring ↔
      ∀ᶠ t in atTop, AnalyticAt ℝ f t := by
  rw [mem_eventuallyAnalyticSubring_iff, isEventuallyContDiffOrder_coe]
  exact eventually_congr <| Eventually.of_forall fun _ ↦
    ⟨ContDiffAt.analyticAt, AnalyticAt.contDiffAt⟩

/-- The subring `𝒞^∞` is closed under `germDeriv`. -/
theorem germDeriv_mem_eventuallyCInftySubring {f : Germ (α := ℝ) atTop ℝ}
    (hf : f ∈ eventuallyCInftySubring) : germDeriv f ∈ eventuallyCInftySubring := by
  induction f using Germ.inductionOn with
  | h g =>
    rw [germDeriv_coe, mem_eventuallyCInftySubring_iff, isEventuallyContDiffOrder_coe]
    obtain ⟨a, ha⟩ := eventually_atTop.mp hf
    have hon : ContDiffOn ℝ ∞ g (Ioi a) := fun t ht ↦ (ha t ht.le).contDiffWithinAt
    have hderiv : ContDiffOn ℝ ∞ (deriv g) (Ioi a) := hon.deriv_of_isOpen isOpen_Ioi le_rfl
    exact (eventually_gt_atTop a).mono fun t ht ↦ hderiv.contDiffAt (Ioi_mem_nhds ht)

/-- The subring `𝒞^ω` is closed under `germDeriv`. -/
theorem germDeriv_mem_eventuallyAnalyticSubring {f : Germ (α := ℝ) atTop ℝ}
    (hf : f ∈ eventuallyAnalyticSubring) : germDeriv f ∈ eventuallyAnalyticSubring := by
  induction f using Germ.inductionOn with
  | h g =>
    rw [germDeriv_coe, coe_mem_eventuallyAnalyticSubring_iff_analyticAt]
    exact (coe_mem_eventuallyAnalyticSubring_iff_analyticAt.mp hf).mono fun _ ht ↦ ht.deriv

/-- The identity germ `x = [t ↦ t]` in `Germ (atTop : Filter ℝ) ℝ`. -/
def identGerm : Germ (α := ℝ) atTop ℝ :=
  ↑(id : ℝ → ℝ)

/-- Definitional unfolding of `identGerm`. -/
theorem identGerm_def : identGerm = ↑(id : ℝ → ℝ) := by
  rfl

/-- The identity germ `x` belongs to `𝒞^ω`. -/
theorem identGerm_mem_eventuallyAnalyticSubring : identGerm ∈ eventuallyAnalyticSubring := by
  rw [identGerm_def, coe_mem_eventuallyAnalyticSubring_iff_analyticAt]
  exact Eventually.of_forall fun _ ↦ analyticAt_id

/-- The identity germ `x` belongs to `𝒞^∞`. -/
theorem identGerm_mem_eventuallyCInftySubring : identGerm ∈ eventuallyCInftySubring :=
  eventuallyAnalyticSubring_le_eventuallyCInftySubring identGerm_mem_eventuallyAnalyticSubring

/-- The identity germ `x` belongs to `𝒞^{<∞}`. -/
theorem identGerm_mem_eventuallySmoothSubring : identGerm ∈ eventuallySmoothSubring :=
  eventuallyCInftySubring_le_eventuallySmoothSubring identGerm_mem_eventuallyCInftySubring

/-- The derivative of the identity germ `x` is `1`. -/
@[simp, grind =]
theorem germDeriv_identGerm : germDeriv identGerm = 1 := by
  rw [identGerm_def, germDeriv_coe, show (id : ℝ → ℝ) = fun t ↦ t from rfl, deriv_id'']
  rfl

/-- The identity germ `x` strictly dominates every real constant germ `↑c` (`x > ℝ`). -/
theorem const_lt_identGerm (c : ℝ) : (↑c : Germ (α := ℝ) atTop ℝ) < identGerm := by
  rw [identGerm_def]
  refine lt_of_le_of_ne (Germ.coe_le.mpr ((eventually_ge_atTop c).mono fun _ ht ↦ ht)) fun heq ↦ ?_
  obtain ⟨t, ht1, ht2⟩ := ((eventually_gt_atTop c).and (Germ.coe_eq.mp heq)).exists
  exact ht1.ne ht2

/-! ### General Rosenlicht Hardy subfields and Zorn existence of maximal extensions -/

/-- A *Hardy subfield* (in the general sense of Rosenlicht, without requiring `ℝ ⊆ H`) is a
subring `H ⊆ Germ (atTop : Filter ℝ) ℝ` contained in `𝒞^{<∞}`, closed under `germDeriv`, and closed
under multiplicative inversion of nonzero germs. -/
def IsHardySubfield (H : Subring (Germ (α := ℝ) atTop ℝ)) : Prop :=
  H ≤ eventuallySmoothSubring ∧
    (∀ ⦃f : Germ (α := ℝ) atTop ℝ⦄, f ∈ H → germDeriv f ∈ H) ∧
    (∀ ⦃f : Germ (α := ℝ) atTop ℝ⦄, f ∈ H → f ≠ 0 → f⁻¹ ∈ H ∧ f * f⁻¹ = 1)

/-- Definitional unfolding of `IsHardySubfield`. -/
theorem isHardySubfield_def (H : Subring (Germ (α := ℝ) atTop ℝ)) :
    IsHardySubfield H =
      (H ≤ eventuallySmoothSubring ∧
        (∀ ⦃f : Germ (α := ℝ) atTop ℝ⦄, f ∈ H → germDeriv f ∈ H) ∧
        (∀ ⦃f : Germ (α := ℝ) atTop ℝ⦄, f ∈ H → f ≠ 0 → f⁻¹ ∈ H ∧ f * f⁻¹ = 1)) := by
  rfl

@[simp, grind =]
theorem isHardySubfield_iff {H : Subring (Germ (α := ℝ) atTop ℝ)} :
    IsHardySubfield H ↔
      H ≤ eventuallySmoothSubring ∧
      (∀ ⦃f : Germ (α := ℝ) atTop ℝ⦄, f ∈ H → germDeriv f ∈ H) ∧
      (∀ ⦃f : Germ (α := ℝ) atTop ℝ⦄, f ∈ H → f ≠ 0 → f⁻¹ ∈ H ∧ f * f⁻¹ = 1) := by
  rfl

/-- Every Bourbaki `IsHardyField` (containing `ℝ`) is a Rosenlicht `IsHardySubfield`. -/
theorem IsHardyField.isHardySubfield {H : Subring (Germ (α := ℝ) atTop ℝ)} (hH : IsHardyField H) :
    IsHardySubfield H :=
  ⟨hH.1, fun _ hf ↦ hH.2.2.1 hf, fun _ hf hne ↦ hH.2.2.2 hf hne⟩

/-- A subring `H` is a Bourbaki `IsHardyField` if and only if it is a Rosenlicht `IsHardySubfield`
containing all real constant germs (`constHardySubring ≤ H`). -/
theorem isHardyField_iff_isHardySubfield_and_const_le {H : Subring (Germ (α := ℝ) atTop ℝ)} :
    IsHardyField H ↔ IsHardySubfield H ∧ constHardySubring ≤ H := by
  refine ⟨fun hH ↦ ⟨hH.isHardySubfield, ?_⟩, fun ⟨hsub, hconst⟩ ↦ ?_⟩
  · rintro _ ⟨c, rfl⟩
    rw [algebraMap_real_apply]
    exact hH.const_mem c
  · refine ⟨hsub.1, fun c ↦ hconst ⟨c, algebraMap_real_apply c⟩, fun hf ↦ hsub.2.1 hf,
      fun hf hne ↦ hsub.2.2 hf hne⟩

/-- Every germ in a Hardy subfield `H` belongs to `𝒞^{<∞}`. -/
theorem IsHardySubfield.le_eventuallySmooth {H : Subring (Germ (α := ℝ) atTop ℝ)}
    (hH : IsHardySubfield H) : H ≤ eventuallySmoothSubring :=
  hH.1

/-- A Hardy subfield `H` is closed under `germDeriv`. -/
theorem IsHardySubfield.germDeriv_mem {H : Subring (Germ (α := ℝ) atTop ℝ)}
    (hH : IsHardySubfield H) {f : Germ (α := ℝ) atTop ℝ} (hf : f ∈ H) : germDeriv f ∈ H :=
  hH.2.1 hf

/-- Every nonzero germ in a Hardy subfield `H` satisfies `f * f⁻¹ = 1`. -/
theorem IsHardySubfield.mul_inv_cancel {H : Subring (Germ (α := ℝ) atTop ℝ)}
    (hH : IsHardySubfield H) {f : Germ (α := ℝ) atTop ℝ} (hf : f ∈ H) (hne : f ≠ 0) :
    f * f⁻¹ = 1 :=
  (hH.2.2 hf hne).2

/-- A Hardy subfield `H` is closed under totalized multiplicative inversion `f ↦ f⁻¹`. -/
theorem IsHardySubfield.inv_mem {H : Subring (Germ (α := ℝ) atTop ℝ)} (hH : IsHardySubfield H)
    {f : Germ (α := ℝ) atTop ℝ} (hf : f ∈ H) : f⁻¹ ∈ H := by
  by_cases h0 : f = 0
  · subst h0
    have h0_eq : (0 : Germ (α := ℝ) atTop ℝ) = ↑(0 : ℝ) := rfl
    rw [h0_eq, ← Germ.const_inv, inv_zero]
    exact H.zero_mem
  · exact (hH.2.2 hf h0).1

/-- Sign persistence for general Rosenlicht Hardy subfields: every nonzero `[f] ∈ H` is either
eventually strictly positive or eventually strictly negative at `+∞`. -/
theorem IsHardySubfield.eventually_pos_or_eventually_neg_of_ne_zero
    {H : Subring (Germ (α := ℝ) atTop ℝ)} (hH : IsHardySubfield H) {f : ℝ → ℝ}
    (hf : (↑f : Germ (α := ℝ) atTop ℝ) ∈ H) (hne : (↑f : Germ (α := ℝ) atTop ℝ) ≠ 0) :
    (∀ᶠ t in atTop, 0 < f t) ∨ (∀ᶠ t in atTop, f t < 0) := by
  have hmul : (↑f : Germ (α := ℝ) atTop ℝ) * (↑f)⁻¹ = 1 := hH.mul_inv_cancel hf hne
  have hne_ev : ∀ᶠ t in atTop, f t ≠ 0 := by
    filter_upwards [Germ.coe_eq.mp hmul] with t (ht : f t * (f t)⁻¹ = 1) hft
    rw [hft, zero_mul] at ht
    exact zero_ne_one ht
  have hcont_ev : ∀ᶠ t in atTop, ContinuousAt f t :=
    (hH.le_eventuallySmooth hf 0).mono fun _ ht ↦ ht.continuousAt
  obtain ⟨a, ha⟩ := eventually_atTop.mp (hcont_ev.and hne_ev)
  have hcont : ContinuousOn f (Ici a) := fun t ht ↦ (ha t ht).1.continuousWithinAt
  have hne_on : ∀ t ∈ Ici a, f t ≠ 0 := fun t ht ↦ (ha t ht).2
  exact (isPreconnected_Ici.mapsTo_Ioi_or_Iio hcont hne_on).imp
    (fun hpos ↦ eventually_atTop.mpr ⟨a, hpos⟩) (fun hneg ↦ eventually_atTop.mpr ⟨a, hneg⟩)

/-- In a Hardy subfield `H`, `↑f < ↑g` holds if and only if `∀ᶠ t in atTop, f t < g t`. -/
theorem IsHardySubfield.coe_lt_coe_iff {H : Subring (Germ (α := ℝ) atTop ℝ)}
    (hH : IsHardySubfield H) {f g : ℝ → ℝ} (hf : (↑f : Germ (α := ℝ) atTop ℝ) ∈ H)
    (hg : (↑g : Germ (α := ℝ) atTop ℝ) ∈ H) :
    (↑f : Germ (α := ℝ) atTop ℝ) < ↑g ↔ ∀ᶠ t in atTop, f t < g t := by
  constructor
  · intro hlt
    have hsub_mem : (↑(g - f) : Germ (α := ℝ) atTop ℝ) ∈ H := by
      rw [Germ.coe_sub]
      exact H.sub_mem hg hf
    have hsub_ne : (↑(g - f) : Germ (α := ℝ) atTop ℝ) ≠ 0 := by
      rw [Germ.coe_sub, sub_ne_zero]
      exact hlt.ne'
    rcases hH.eventually_pos_or_eventually_neg_of_ne_zero hsub_mem hsub_ne with hpos | hneg
    · exact hpos.mono fun _ ↦ sub_pos.mp
    · obtain ⟨_, h1, h2⟩ := ((Germ.coe_le.mp hlt.le).and hneg).exists
      exact False.elim ((sub_neg.mp h2).not_ge h1)
  · intro hlt
    refine lt_of_le_of_ne (Germ.coe_le.mpr (hlt.mono fun _ ht ↦ ht.le)) fun heq ↦ ?_
    obtain ⟨_, h1, h2⟩ := (hlt.and (Germ.coe_eq.mp heq)).exists
    exact h1.ne h2

/-- Total order property for general Rosenlicht Hardy subfields. -/
theorem IsHardySubfield.le_total {H : Subring (Germ (α := ℝ) atTop ℝ)} (hH : IsHardySubfield H)
    (x y : H) : x ≤ y ∨ y ≤ x := by
  by_cases hxy : x = y
  · exact Or.inl hxy.le
  · rcases x with ⟨x, hx⟩
    rcases y with ⟨y, hy⟩
    induction x, y using Germ.inductionOn₂ with
    | h f g =>
      have hsub_mem : (↑(g - f) : Germ (α := ℝ) atTop ℝ) ∈ H := by
        rw [Germ.coe_sub]
        exact H.sub_mem hy hx
      have hsub_ne : (↑(g - f) : Germ (α := ℝ) atTop ℝ) ≠ 0 := by
        rw [Germ.coe_sub, sub_ne_zero]
        exact fun heq ↦ hxy (Subtype.ext heq.symm)
      exact (hH.eventually_pos_or_eventually_neg_of_ne_zero hsub_mem hsub_ne).imp
        (fun hpos ↦ Subtype.mk_le_mk.mpr <|
          Germ.coe_le.mpr (hpos.mono fun _ ht ↦ (sub_pos.mp ht).le))
        (fun hneg ↦ Subtype.mk_le_mk.mpr <|
          Germ.coe_le.mpr (hneg.mono fun _ ht ↦ (sub_neg.mp ht).le))

/-- Canonical `Field` structure on a Rosenlicht Hardy subfield `H`. -/
@[expose, instance_reducible]
noncomputable def IsHardySubfield.toField {H : Subring (Germ (α := ℝ) atTop ℝ)}
    (hH : IsHardySubfield H) : Field H where
  __ := (inferInstance : CommRing H)
  inv x := ⟨(x : Germ (α := ℝ) atTop ℝ)⁻¹, hH.inv_mem x.2⟩
  exists_pair_ne := ⟨0, 1, zero_ne_one⟩
  mul_inv_cancel x hx := by
    ext
    exact hH.mul_inv_cancel x.2 (by rwa [ne_eq, Subtype.ext_iff] at hx)
  inv_zero := by
    ext
    exact (Germ.const_inv (0 : ℝ)).symm.trans (by simp; rfl)
  nnqsmul := _
  nnqsmul_def := fun _ _ ↦ rfl
  qsmul := _
  qsmul_def := fun _ _ ↦ rfl

/-- Canonical `LinearOrder` structure on a Rosenlicht Hardy subfield `H`. -/
@[expose, instance_reducible]
noncomputable def IsHardySubfield.toLinearOrder {H : Subring (Germ (α := ℝ) atTop ℝ)}
    (hH : IsHardySubfield H) : LinearOrder H where
  __ := (inferInstance : PartialOrder H)
  le_total := hH.le_total
  toDecidableLE := Classical.decRel _

/-- Any Rosenlicht Hardy subfield `H` is a strictly ordered commutative ring. -/
theorem IsHardySubfield.isStrictOrderedRing {H : Subring (Germ (α := ℝ) atTop ℝ)}
    (hH : IsHardySubfield H) :
    let _ := hH.toLinearOrder
    IsStrictOrderedRing H := by
  let _ := hH.toLinearOrder
  refine IsStrictOrderedRing.of_mul_pos fun ⟨x, hx_mem⟩ ⟨y, hy_mem⟩ hx hy ↦ ?_
  induction x, y using Germ.inductionOn₂ with
  | h f g =>
    have hf_pos : ∀ᶠ t in atTop, 0 < f t := (hH.coe_lt_coe_iff H.zero_mem hx_mem).mp hx
    have hg_pos : ∀ᶠ t in atTop, 0 < g t := (hH.coe_lt_coe_iff H.zero_mem hy_mem).mp hy
    exact Subtype.mk_lt_mk.mpr <|
      (hH.coe_lt_coe_iff H.zero_mem (H.mul_mem hx_mem hy_mem)).mpr
        (hf_pos.mp (hg_pos.mono fun _ hgt hft ↦ mul_pos hft hgt))

/-- Any Rosenlicht Hardy subfield `H` has characteristic zero. -/
theorem IsHardySubfield.charZero {H : Subring (Germ (α := ℝ) atTop ℝ)} (_hH : IsHardySubfield H) :
    CharZero H :=
  ⟨fun m n hmn ↦ by
    have hval : ((m : ℝ) : Germ (α := ℝ) atTop ℝ) = ((n : ℝ) : Germ (α := ℝ) atTop ℝ) := by
      simpa using congr_arg Subtype.val hmn
    exact Nat.cast_injective (R := ℝ) (Germ.const_inj.mp hval)⟩

/-- Canonical `Differential H` structure on a Rosenlicht Hardy subfield `H`, induced by
`germDeriv`. -/
@[expose, instance_reducible]
noncomputable def IsHardySubfield.toDifferential {H : Subring (Germ (α := ℝ) atTop ℝ)}
    (hH : IsHardySubfield H) : Differential H where
  deriv :=
    { toFun := fun x ↦ ⟨germDeriv x.1, hH.germDeriv_mem x.2⟩
      map_add' := fun x y ↦ Subtype.ext (germDeriv_add (hH.le_eventuallySmooth x.2)
        (hH.le_eventuallySmooth y.2))
      map_smul' := fun n x ↦ Subtype.ext (germDeriv_zsmul n (hH.le_eventuallySmooth x.2))
      map_one_eq_zero' := Subtype.ext germDeriv_one
      leibniz' := fun x y ↦ Subtype.ext (germDeriv_mul (hH.le_eventuallySmooth x.2)
        (hH.le_eventuallySmooth y.2)) }

@[simp, grind =]
theorem IsHardySubfield.coe_deriv_apply {H : Subring (Germ (α := ℝ) atTop ℝ)}
    (hH : IsHardySubfield H) (x : H) :
    ((@Differential.deriv H _ hH.toDifferential x : H) : Germ (α := ℝ) atTop ℝ) =
      germDeriv x.1 := by
  rfl

/-- The rational constant Hardy subring `ℚ ⊆ Germ (atTop : Filter ℝ) ℝ`, defined as the range of
`algebraMap ℚ (Germ (atTop : Filter ℝ) ℝ)`. -/
noncomputable def ratHardySubring : Subring (Germ (α := ℝ) atTop ℝ) :=
  (algebraMap ℚ (Germ (α := ℝ) atTop ℝ)).range

/-- Definitional unfolding of `ratHardySubring`. -/
theorem ratHardySubring_def :
    ratHardySubring = (algebraMap ℚ (Germ (α := ℝ) atTop ℝ)).range := by
  rfl

@[simp, grind =]
theorem mem_ratHardySubring_iff {x : Germ (α := ℝ) atTop ℝ} :
    x ∈ ratHardySubring ↔ ∃ q : ℚ, algebraMap ℚ (Germ (α := ℝ) atTop ℝ) q = x := by
  rfl

private lemma algebraMap_rat_germ_eq (q : ℚ) :
    algebraMap ℚ (Germ (α := ℝ) atTop ℝ) q = (↑(q : ℝ) : Germ (α := ℝ) atTop ℝ) := by
  have hhom : algebraMap ℚ (Germ (α := ℝ) atTop ℝ) =
      (algebraMap ℝ (Germ (α := ℝ) atTop ℝ)).comp (algebraMap ℚ ℝ) :=
    Subsingleton.elim _ _
  rw [RingHom.congr_fun hhom q, RingHom.comp_apply, algebraMap_real_apply]
  rfl

/-- The rational constant subring `ratHardySubring` (`ℚ`) is a Rosenlicht Hardy subfield. -/
theorem isHardySubfield_ratHardySubring : IsHardySubfield ratHardySubring := by
  refine ⟨?_, ?_, ?_⟩
  · rintro _ ⟨q, rfl⟩
    rw [algebraMap_rat_germ_eq]
    exact const_mem_eventuallySmoothSubring (q : ℝ)
  · rintro _ ⟨q, rfl⟩
    rw [algebraMap_rat_germ_eq, germDeriv_const]
    exact ⟨0, map_zero _⟩
  · rintro _ ⟨q, rfl⟩ hne
    have hq : q ≠ 0 := fun h0 ↦ hne (by subst h0; exact map_zero _)
    refine ⟨⟨q⁻¹, ?_⟩, ?_⟩
    · rw [algebraMap_rat_germ_eq, algebraMap_rat_germ_eq, Rat.cast_inv, Germ.const_inv]
    · rw [algebraMap_rat_germ_eq]
      have hqr : (q : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr hq
      exact (Germ.coe_mul (fun _ ↦ (q : ℝ)) (fun _ ↦ (q : ℝ)⁻¹)).symm.trans
        (Germ.coe_eq.mpr (Eventually.of_forall fun _ ↦ mul_inv_cancel₀ hqr))

/-- `ratHardySubring` (`ℚ`) is the unique smallest Rosenlicht Hardy subfield: every Hardy subfield
`H` satisfies `ratHardySubring ≤ H`. -/
theorem ratHardySubring_le {H : Subring (Germ (α := ℝ) atTop ℝ)} (hH : IsHardySubfield H) :
    ratHardySubring ≤ H := by
  rintro _ ⟨q, rfl⟩
  let _ : Field H := hH.toField
  let _ : CharZero H := hH.charZero
  let φ : ℚ →+* H := Rat.castHom H
  have hval : (φ q : Germ (α := ℝ) atTop ℝ) = algebraMap ℚ (Germ (α := ℝ) atTop ℝ) q := by
    change (H.subtype.comp φ) q = (algebraMap ℚ (Germ (α := ℝ) atTop ℝ)) q
    exact RingHom.congr_fun (Subsingleton.elim _ _) q
  exact hval ▸ (φ q).2

/-- `ratHardySubring` (`ℚ`) is *not* a Bourbaki `IsHardyField`, since `√2 ∈ ℝ` is irrational. -/
theorem not_isHardyField_ratHardySubring : ¬ IsHardyField ratHardySubring := by
  intro h
  obtain ⟨q, hq⟩ := h.const_mem (Real.sqrt 2)
  rw [algebraMap_rat_germ_eq] at hq
  have heq : (q : ℝ) = Real.sqrt 2 := Germ.const_inj.mp hq
  exact irrational_sqrt_two ⟨q, heq⟩

/-- The supremum of a nonempty directed family of Hardy subfields is a Hardy subfield. -/
theorem isHardySubfield_sSup_of_directedOn {S : Set (Subring (Germ (α := ℝ) atTop ℝ))}
    (hne : S.Nonempty) (hdir : DirectedOn (· ≤ ·) S) (hS : ∀ H ∈ S, IsHardySubfield H) :
    IsHardySubfield (sSup S) := by
  have hmem : ∀ {x}, x ∈ sSup S ↔ ∃ H ∈ S, x ∈ H :=
    fun {x} ↦ Subring.mem_sSup_of_directedOn hne hdir
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨H, hHS, hxH⟩ := hmem.mp hx
    exact (hS H hHS).le_eventuallySmooth hxH
  · intro x hx
    obtain ⟨H, hHS, hxH⟩ := hmem.mp hx
    exact hmem.mpr ⟨H, hHS, (hS H hHS).germDeriv_mem hxH⟩
  · intro x hx hne0
    obtain ⟨H, hHS, hxH⟩ := hmem.mp hx
    obtain ⟨hinv, hmul⟩ := (hS H hHS).2.2 hxH hne0
    exact ⟨hmem.mpr ⟨H, hHS, hinv⟩, hmul⟩

/-- A *maximal Hardy subfield* is a Hardy subfield with no proper Hardy subfield extension. -/
def IsMaximalHardySubfield (M : Subring (Germ (α := ℝ) atTop ℝ)) : Prop :=
  Maximal IsHardySubfield M

@[simp, grind =]
theorem isMaximalHardySubfield_iff {M : Subring (Germ (α := ℝ) atTop ℝ)} :
    IsMaximalHardySubfield M ↔
      IsHardySubfield M ∧
        ∀ ⦃E : Subring (Germ (α := ℝ) atTop ℝ)⦄, IsHardySubfield E → M ≤ E → E ≤ M := by
  rw [IsMaximalHardySubfield, maximal_iff]
  exact and_congr_right' <| forall₂_congr fun _ _ ↦
    forall_congr' fun hME ↦ ⟨fun h ↦ h.ge, fun h ↦ le_antisymm hME h⟩

/-- **Zorn's Lemma for Hardy Subfields**: every Hardy subfield extends to a maximal Hardy subfield.
-/
theorem exists_le_isMaximalHardySubfield {H : Subring (Germ (α := ℝ) atTop ℝ)}
    (hH : IsHardySubfield H) :
    ∃ M : Subring (Germ (α := ℝ) atTop ℝ), H ≤ M ∧ IsMaximalHardySubfield M := by
  refine zorn_le_nonempty₀ {E | IsHardySubfield E} (fun c hc hchain y hy ↦ ?_) H hH
  exact ⟨sSup c, isHardySubfield_sSup_of_directedOn ⟨y, hy⟩ hchain.directedOn hc,
    fun _ hE ↦ le_sSup hE⟩

/-- A `𝒞^∞`-Hardy subfield is a Hardy subfield contained in `eventuallyCInftySubring` (`𝒞^∞`). -/
def IsCInftyHardySubfield (H : Subring (Germ (α := ℝ) atTop ℝ)) : Prop :=
  IsHardySubfield H ∧ H ≤ eventuallyCInftySubring

@[simp, grind =]
theorem isCInftyHardySubfield_iff {H : Subring (Germ (α := ℝ) atTop ℝ)} :
    IsCInftyHardySubfield H ↔ IsHardySubfield H ∧ H ≤ eventuallyCInftySubring := by
  rfl

/-- A `𝒞^∞`-maximal Hardy subfield is maximal among `𝒞^∞`-Hardy subfields. -/
def IsMaximalCInftyHardySubfield (M : Subring (Germ (α := ℝ) atTop ℝ)) : Prop :=
  Maximal IsCInftyHardySubfield M

@[simp, grind =]
theorem isMaximalCInftyHardySubfield_iff {M : Subring (Germ (α := ℝ) atTop ℝ)} :
    IsMaximalCInftyHardySubfield M ↔
      IsCInftyHardySubfield M ∧
        ∀ ⦃E : Subring (Germ (α := ℝ) atTop ℝ)⦄, IsCInftyHardySubfield E → M ≤ E → E ≤ M := by
  rw [IsMaximalCInftyHardySubfield, maximal_iff]
  exact and_congr_right' <| forall₂_congr fun _ _ ↦
    forall_congr' fun hME ↦ ⟨fun h ↦ h.ge, fun h ↦ le_antisymm hME h⟩

/-- Every `𝒞^∞`-Hardy subfield extends to a `𝒞^∞`-maximal Hardy subfield. -/
theorem exists_le_isMaximalCInftyHardySubfield {H : Subring (Germ (α := ℝ) atTop ℝ)}
    (hH : IsCInftyHardySubfield H) :
    ∃ M : Subring (Germ (α := ℝ) atTop ℝ), H ≤ M ∧ IsMaximalCInftyHardySubfield M := by
  refine zorn_le_nonempty₀ {E | IsCInftyHardySubfield E} (fun c hc hchain y hy ↦ ?_) H hH
  refine ⟨sSup c, ⟨isHardySubfield_sSup_of_directedOn ⟨y, hy⟩ hchain.directedOn
    (fun E hE ↦ (hc hE).1), sSup_le fun E hE ↦ (hc hE).2⟩, fun _ hE ↦ le_sSup hE⟩

/-- A `𝒞^ω`-Hardy subfield is a Hardy subfield contained in `eventuallyAnalyticSubring` (`𝒞^ω`). -/
def IsAnalyticHardySubfield (H : Subring (Germ (α := ℝ) atTop ℝ)) : Prop :=
  IsHardySubfield H ∧ H ≤ eventuallyAnalyticSubring

@[simp, grind =]
theorem isAnalyticHardySubfield_iff {H : Subring (Germ (α := ℝ) atTop ℝ)} :
    IsAnalyticHardySubfield H ↔ IsHardySubfield H ∧ H ≤ eventuallyAnalyticSubring := by
  rfl

/-- A `𝒞^ω`-maximal Hardy subfield is maximal among `𝒞^ω`-Hardy subfields. -/
def IsMaximalAnalyticHardySubfield (M : Subring (Germ (α := ℝ) atTop ℝ)) : Prop :=
  Maximal IsAnalyticHardySubfield M

@[simp, grind =]
theorem isMaximalAnalyticHardySubfield_iff {M : Subring (Germ (α := ℝ) atTop ℝ)} :
    IsMaximalAnalyticHardySubfield M ↔
      IsAnalyticHardySubfield M ∧
        ∀ ⦃E : Subring (Germ (α := ℝ) atTop ℝ)⦄, IsAnalyticHardySubfield E → M ≤ E → E ≤ M := by
  rw [IsMaximalAnalyticHardySubfield, maximal_iff]
  exact and_congr_right' <| forall₂_congr fun _ _ ↦
    forall_congr' fun hME ↦ ⟨fun h ↦ h.ge, fun h ↦ le_antisymm hME h⟩

/-- Every `𝒞^ω`-Hardy subfield extends to a `𝒞^ω`-maximal Hardy subfield. -/
theorem exists_le_isMaximalAnalyticHardySubfield {H : Subring (Germ (α := ℝ) atTop ℝ)}
    (hH : IsAnalyticHardySubfield H) :
    ∃ M : Subring (Germ (α := ℝ) atTop ℝ), H ≤ M ∧ IsMaximalAnalyticHardySubfield M := by
  refine zorn_le_nonempty₀ {E | IsAnalyticHardySubfield E} (fun c hc hchain y hy ↦ ?_) H hH
  refine ⟨sSup c, ⟨isHardySubfield_sSup_of_directedOn ⟨y, hy⟩ hchain.directedOn
    (fun E hE ↦ (hc hE).1), sSup_le fun E hE ↦ (hc hE).2⟩, fun _ hE ↦ le_sSup hE⟩

/-! ### Non-oscillation and disconjugacy of linear differential equations on `[a, +∞)` -/

/-- Eventual constancy of sign (`= 0`, `> 0`, or `< 0`) transfers along eventual equality at `+∞`.
-/
theorem eventually_sign_cases_of_eventuallyEq {f g : ℝ → ℝ} (hfg : f =ᶠ[atTop] g)
    (hf : (∀ᶠ t in atTop, f t = 0) ∨ (∀ᶠ t in atTop, 0 < f t) ∨ (∀ᶠ t in atTop, f t < 0)) :
    (∀ᶠ t in atTop, g t = 0) ∨ (∀ᶠ t in atTop, 0 < g t) ∨ (∀ᶠ t in atTop, g t < 0) :=
  hf.imp (fun h0 ↦ (h0.and hfg).mono fun _ ⟨h1, h2⟩ ↦ h2.symm.trans h1) fun hpm ↦
    hpm.imp (fun hp ↦ (hp.and hfg).mono fun _ ⟨h1, h2⟩ ↦ h2 ▸ h1)
      (fun hn ↦ (hn.and hfg).mono fun _ ⟨h1, h2⟩ ↦ h2 ▸ h1)

/-- A germ `f ∈ Germ (atTop : Filter ℝ) ℝ` is *non-oscillating* if its sign is eventually constant
at `+∞` (eventually `0`, eventually strictly positive, or eventually strictly negative). -/
def IsNonOscillating (f : Germ (α := ℝ) atTop ℝ) : Prop :=
  f.liftOn
    (fun g ↦ (∀ᶠ t in atTop, g t = 0) ∨ (∀ᶠ t in atTop, 0 < g t) ∨ (∀ᶠ t in atTop, g t < 0))
    fun _ _ hfg ↦ propext ⟨eventually_sign_cases_of_eventuallyEq hfg,
      eventually_sign_cases_of_eventuallyEq hfg.symm⟩

/-- Definitional unfolding of `IsNonOscillating`. -/
theorem isNonOscillating_def (f : Germ (α := ℝ) atTop ℝ) :
    IsNonOscillating f =
      f.liftOn
        (fun g ↦ (∀ᶠ t in atTop, g t = 0) ∨ (∀ᶠ t in atTop, 0 < g t) ∨ (∀ᶠ t in atTop, g t < 0))
        fun _ _ hfg ↦ propext ⟨eventually_sign_cases_of_eventuallyEq hfg,
          eventually_sign_cases_of_eventuallyEq hfg.symm⟩ := by
  rfl

@[simp, grind =]
theorem isNonOscillating_coe {f : ℝ → ℝ} :
    IsNonOscillating (f : Germ (α := ℝ) atTop ℝ) ↔
      (∀ᶠ t in atTop, f t = 0) ∨ (∀ᶠ t in atTop, 0 < f t) ∨ (∀ᶠ t in atTop, f t < 0) := by
  rfl

/-- A germ `f` *oscillates* if it is not non-oscillating. -/
def IsOscillating (f : Germ (α := ℝ) atTop ℝ) : Prop :=
  ¬ IsNonOscillating f

@[simp, grind =]
theorem isOscillating_iff {f : Germ (α := ℝ) atTop ℝ} :
    IsOscillating f ↔ ¬ IsNonOscillating f := by
  rfl

/-- Every germ in a Rosenlicht Hardy subfield `H` is non-oscillating. -/
theorem IsHardySubfield.isNonOscillating {H : Subring (Germ (α := ℝ) atTop ℝ)}
    (hH : IsHardySubfield H) {f : Germ (α := ℝ) atTop ℝ} (hf : f ∈ H) : IsNonOscillating f := by
  induction f using Germ.inductionOn with
  | h g =>
    rw [isNonOscillating_coe]
    by_cases h0 : (g : Germ (α := ℝ) atTop ℝ) = 0
    · exact Or.inl (Germ.coe_eq.mp h0)
    · exact Or.inr (hH.eventually_pos_or_eventually_neg_of_ne_zero hf h0)

/-- Concrete oscillating benchmark: the sine germ `[Real.sin]` oscillates at `+∞` (and therefore
belongs to no Hardy subfield). -/
theorem isOscillating_sin : IsOscillating (Real.sin : Germ (α := ℝ) atTop ℝ) := by
  rw [isOscillating_iff, isNonOscillating_coe]
  have hpi_ge : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
  have hpi_pos : (0 : ℝ) < Real.pi := Real.pi_pos
  rintro (h0 | hpos | hneg)
  · obtain ⟨a, ha⟩ := eventually_atTop.mp h0
    obtain ⟨k, hk⟩ := exists_nat_ge (max a 0)
    have hak : a ≤ k := le_trans (le_max_left a 0) hk
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have hval := ha (Real.pi / 2 + k * (2 * Real.pi)) (by nlinarith)
    rw [Real.sin_add_nat_mul_two_pi, Real.sin_pi_div_two] at hval
    exact one_ne_zero hval
  · obtain ⟨a, ha⟩ := eventually_atTop.mp hpos
    obtain ⟨k, hk⟩ := exists_nat_ge (max a 0)
    have hak : a ≤ k := le_trans (le_max_left a 0) hk
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have hval := ha (Real.pi + k * (2 * Real.pi)) (by nlinarith)
    rw [Real.sin_add_nat_mul_two_pi, Real.sin_pi] at hval
    exact lt_irrefl 0 hval
  · obtain ⟨a, ha⟩ := eventually_atTop.mp hneg
    obtain ⟨k, hk⟩ := exists_nat_ge (max a 1)
    have hak : a ≤ k := le_trans (le_max_left a 1) hk
    have hk1 : (1 : ℝ) ≤ k := le_trans (le_max_right a 1) hk
    have hval := ha (0 + k * (2 * Real.pi)) (by nlinarith)
    rw [Real.sin_add_nat_mul_two_pi, Real.sin_zero] at hval
    exact lt_irrefl 0 hval

/-- `y : ℝ → ℝ` has a zero of multiplicity at least `m` at `t` if `iteratedDeriv j y t = 0` for all
`j < m`. -/
def HasZeroMultiplicityAtLeast (y : ℝ → ℝ) (t : ℝ) (m : ℕ) : Prop :=
  ∀ j < m, iteratedDeriv j y t = 0

@[simp, grind =]
theorem hasZeroMultiplicityAtLeast_iff {y : ℝ → ℝ} {t : ℝ} {m : ℕ} :
    HasZeroMultiplicityAtLeast y t m ↔ ∀ j < m, iteratedDeriv j y t = 0 := by
  rfl

/-- `y : ℝ → ℝ` is a `C^n` solution on `[a, +∞)` of the monic `n`-th order linear differential
equation `y^{(n)} + f_0 y^{(n-1)} + ⋯ + f_{n-1} y = 0`. -/
def IsLinearODESolutionOn (n : ℕ) (f : Fin n → ℝ → ℝ) (a : ℝ) (y : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ n y (Ici a) ∧
    ∀ t ≥ a, iteratedDeriv n y t + ∑ i : Fin n, f i t * iteratedDeriv (n - 1 - i.1) y t = 0

@[simp, grind =]
theorem isLinearODESolutionOn_iff {n : ℕ} {f : Fin n → ℝ → ℝ} {a : ℝ} {y : ℝ → ℝ} :
    IsLinearODESolutionOn n f a y ↔
      ContDiffOn ℝ n y (Ici a) ∧
        ∀ t ≥ a,
          iteratedDeriv n y t + ∑ i : Fin n, f i t * iteratedDeriv (n - 1 - i.1) y t = 0 := by
  rfl

/-- The `n`-th order linear differential equation `y^{(n)} + f_0 y^{(n-1)} + ⋯ + f_{n-1} y = 0` is
*disconjugate* on `[a, +∞)` if every `C^n` solution on `[a, +∞)` not identically zero on `[a, +∞)`
has total zero multiplicity at most `n - 1` across `[a, +∞)`. -/
def IsDisconjugateOn (n : ℕ) (f : Fin n → ℝ → ℝ) (a : ℝ) : Prop :=
  ∀ ⦃y : ℝ → ℝ⦄, IsLinearODESolutionOn n f a y → (∃ t ≥ a, y t ≠ 0) →
    ∀ (s : Finset ℝ) (m : ℝ → ℕ), (∀ t ∈ s, a ≤ t ∧ HasZeroMultiplicityAtLeast y t (m t)) →
      ∑ t ∈ s, m t ≤ n - 1

@[simp, grind =]
theorem isDisconjugateOn_iff {n : ℕ} {f : Fin n → ℝ → ℝ} {a : ℝ} :
    IsDisconjugateOn n f a ↔
      ∀ ⦃y : ℝ → ℝ⦄, IsLinearODESolutionOn n f a y → (∃ t ≥ a, y t ≠ 0) →
        ∀ (s : Finset ℝ) (m : ℝ → ℕ), (∀ t ∈ s, a ≤ t ∧ HasZeroMultiplicityAtLeast y t (m t)) →
          ∑ t ∈ s, m t ≤ n - 1 := by
  rfl

/-- The linear differential equation is *eventually disconjugate* above `a` if it is disconjugate on
`[b, +∞)` for some `b ≥ a`. -/
def IsEventuallyDisconjugate (n : ℕ) (f : Fin n → ℝ → ℝ) (a : ℝ) : Prop :=
  ∃ b ≥ a, IsDisconjugateOn n f b

@[simp, grind =]
theorem isEventuallyDisconjugate_iff {n : ℕ} {f : Fin n → ℝ → ℝ} {a : ℝ} :
    IsEventuallyDisconjugate n f a ↔ ∃ b ≥ a, IsDisconjugateOn n f b := by
  rfl

/-- Monotonicity of the basepoint lower bound in `IsEventuallyDisconjugate`. -/
theorem IsDisconjugateOn.mono {n : ℕ} {f : Fin n → ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (h : IsDisconjugateOn n f b) : IsEventuallyDisconjugate n f a :=
  ⟨b, hab, h⟩

/-- Disconjugacy on `[a, +∞)` implies eventual disconjugacy above `a`. -/
theorem IsDisconjugateOn.isEventuallyDisconjugate {n : ℕ} {f : Fin n → ℝ → ℝ} {a : ℝ}
    (h : IsDisconjugateOn n f a) : IsEventuallyDisconjugate n f a :=
  ⟨a, le_rfl, h⟩

private lemma exists_finset_zeros_of_oscillating {y : ℝ → ℝ} {b : ℝ}
    (hcont : ContinuousOn y (Ici b))
    (hosc : ¬ ((∀ᶠ t in atTop, y t = 0) ∨ (∀ᶠ t in atTop, 0 < y t) ∨ (∀ᶠ t in atTop, y t < 0))) :
    ∀ k : ℕ, ∃ s : Finset ℝ, s.card = k ∧ ∀ t ∈ s, b ≤ t ∧ y t = 0 := by
  push Not at hosc
  rcases hosc with ⟨_, hnotpos, hnotneg⟩
  intro k
  induction k with
  | zero => exact ⟨∅, Finset.card_empty, fun _ ht ↦ False.elim (Finset.notMem_empty _ ht)⟩
  | succ k ih =>
    obtain ⟨s, hcard, hs⟩ := ih
    let sb : Finset ℝ := insert b s
    let M : ℝ := sb.sup' ⟨b, Finset.mem_insert_self b s⟩ id
    have hM_ge_b : b ≤ M := Finset.le_sup' (f := id) (Finset.mem_insert_self b s)
    have hM_gt_s : ∀ t ∈ s, t < M + 1 := by
      intro t ht
      have hle : t ≤ M := Finset.le_sup' (f := id) (Finset.mem_insert_of_mem ht)
      linarith
    obtain ⟨t₁, ht₁, hy₁⟩ := Filter.frequently_atTop.mp hnotpos (M + 1)
    obtain ⟨t₂, ht₂, hy₂⟩ := Filter.frequently_atTop.mp hnotneg t₁
    have hIcc_sub : Icc t₁ t₂ ⊆ Ici b := fun x hx ↦ le_trans (by linarith) hx.1
    have hivt : (0 : ℝ) ∈ Icc (y t₁) (y t₂) := ⟨hy₁, hy₂⟩
    obtain ⟨z, hz_mem, hyz⟩ := intermediate_value_Icc ht₂ (hcont.mono hIcc_sub) hivt
    have hzb : b ≤ z := hIcc_sub hz_mem
    have hz_notMem : z ∉ s := by
      intro hzs
      have hlt : z < M + 1 := hM_gt_s z hzs
      linarith [hz_mem.1]
    refine ⟨insert z s, by rw [Finset.card_insert_of_notMem hz_notMem, hcard], ?_⟩
    intro t ht
    rcases Finset.mem_insert.mp ht with rfl | hts
    · exact ⟨hzb, hyz⟩
    · exact hs t hts

/-- Every `C^n` solution of an eventually disconjugate linear differential equation on `[a, +∞)` is
non-oscillating at `+∞`. -/
theorem IsEventuallyDisconjugate.isNonOscillating_of_solution {n : ℕ} {f : Fin n → ℝ → ℝ} {a : ℝ}
    (hdisj : IsEventuallyDisconjugate n f a) {y : ℝ → ℝ} (hy : IsLinearODESolutionOn n f a y) :
    IsNonOscillating (y : Germ (α := ℝ) atTop ℝ) := by
  obtain ⟨b, hab, hb⟩ := hdisj
  have hyb : IsLinearODESolutionOn n f b y :=
    ⟨hy.1.mono (Ici_subset_Ici.mpr hab), fun t ht ↦ hy.2 t (le_trans hab ht)⟩
  by_contra hosc
  rw [isNonOscillating_coe] at hosc
  have hnot0 : ∃ t ≥ b, y t ≠ 0 := by
    by_contra! hall0
    exact hosc (Or.inl (eventually_atTop.mpr ⟨b, hall0⟩))
  have hcont : ContinuousOn y (Ici b) := hyb.1.continuousOn
  obtain ⟨s, hcard, hs⟩ := exists_finset_zeros_of_oscillating hcont hosc n
  have hsum : ∑ t ∈ s, (1 : ℕ) ≤ n - 1 := by
    refine hb hyb hnot0 s (fun _ ↦ 1) fun t ht ↦ ⟨(hs t ht).1, fun j hj ↦ ?_⟩
    obtain rfl : j = 0 := Nat.lt_one_iff.mp hj
    simpa using (hs t ht).2
  rw [Finset.sum_const, smul_eq_mul, mul_one, hcard] at hsum
  by_cases hn0 : n = 0
  · subst hn0
    obtain ⟨t, htb, hyt⟩ := hnot0
    have h0eq : y t = 0 := by
      simpa only [Finset.univ_eq_empty, Finset.sum_empty, add_zero, iteratedDeriv_zero] using
        hyb.2 t htb
    exact hyt h0eq
  · omega

end Filter.Germ
